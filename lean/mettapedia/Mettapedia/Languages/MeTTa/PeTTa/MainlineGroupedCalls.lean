module

public import Mettapedia.Languages.MeTTa.PeTTa.CallGuardNativeKernel
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineGroupedVariants
public import Mettapedia.Logic.ConstraintTypes.Execution
public import Mathlib.Data.Multiset.Filter

/-!
# Grouped PeTTa calls on resolved values

A declaration fibre is carried along with one argument occurrence. It is
not a collection of body invocations. A guarded result keeps one occurrence
when any surviving declaration admits it. The input and result queries use
the world reached by their producer, whereas the declaration family and
argument delivery modes belong to the call entry.

This is the resolved, closed-declaration instance of grouped calls. It does
not implement the instantiation of open argument or result variants. Its
trace laws are relative to the earlier closed type-query decisions it uses;
source adequacy for a call separately requires those decisions to agree
with the reached queries. In particular, fresh metatype classification
cannot decide a bound `Symbol` request for a registered symbol.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineGroupedCalls

open MainlineTypeQueryGSLT
open CallGuardNativeKernel (OutputGuard)
open Mettapedia.Logic.ConstraintTypes

/-- The snapshot has already resolved repeated declaration keys. At a
saturated entry, other heads and arities cannot contribute a chain. -/
def declarationsAt (snapshot : Snapshot) (head : String) (arity : Nat) : List ArrowDeclaration :=
  snapshot.declarations.filter fun row => row.function == head && row.inputTypes.length == arity

theorem declarations_at_iff (snapshot : Snapshot) (head : String) (arity : Nat)
    (row : ArrowDeclaration) :
    row ∈ declarationsAt snapshot head arity ↔
      row ∈ snapshot.declarations ∧ row.function = head ∧ row.inputTypes.length = arity := by
  simp [declarationsAt, Bool.and_eq_true]

/-- Delivery depends on every entry chain at this position, not the
survivors of a previous argument. An undeclared call evaluates normally. -/
def heldAt (entry : List ArrowDeclaration) (position : Nat) : Bool :=
  !entry.isEmpty && entry.all fun row => row.inputTypes[position]? == some atomType

theorem held_at_iff (entry : List ArrowDeclaration) (position : Nat) :
    heldAt entry position = true ↔
      entry ≠ [] ∧ ∀ row ∈ entry, row.inputTypes[position]? = some atomType := by
  simp [heldAt, Bool.and_eq_true, List.all_eq_true]

/-- Input membership uses the same query as result membership; the raw
decision above belongs to the entire entry family. In particular, an
`Atom` chain is still unchecked if a sibling requested evaluation. -/
def passesAt (snapshot : Snapshot) (position : Nat) (value : Term) (row : ArrowDeclaration) : Bool :=
  match row.inputTypes[position]? with
  | none => false
  | some expected => decide (OutputGuard snapshot value expected)

theorem passes_at_iff (snapshot : Snapshot) (position : Nat) (value : Term) (row : ArrowDeclaration) :
    passesAt snapshot position value row = true ↔
      ∃ expected, row.inputTypes[position]? = some expected ∧ OutputGuard snapshot value expected := by
  cases h : row.inputTypes[position]? with
  | none => simp [passesAt, h]
  | some expected => simp [passesAt, h]

def advance (snapshot : Snapshot) (position : Nat) (value : Term)
    (chains : List ArrowDeclaration) : List ArrowDeclaration :=
  chains.filter (passesAt snapshot position value)

variable {World Fault Effect : Type}

abbrev Reached (World : Type) := Term × World

/-- A declaration survives a prefix exactly if each reached argument
passed that same declaration, using that argument's own world. -/
def ChecksPrefix (view : World → Snapshot) (row : ArrowDeclaration) : Nat → List (Reached World) → Prop
  | _, [] => True
  | position, (value, world) :: rest =>
      (∃ expected, row.inputTypes[position]? = some expected ∧ OutputGuard (view world) value expected) ∧
        ChecksPrefix view row (position + 1) rest

def survive (view : World → Snapshot) :
    Nat → List (Reached World) → List ArrowDeclaration → List ArrowDeclaration
  | _, [], chains => chains
  | position, (value, world) :: rest, chains =>
      survive view (position + 1) rest (advance (view world) position value chains)

def prefixTest (view : World → Snapshot) (row : ArrowDeclaration) : Nat → List (Reached World) → Bool
  | _, [] => true
  | position, (value,world) :: rest =>
      passesAt (view world) position value row && prefixTest view row (position + 1) rest

theorem prefix_test_iff (view : World → Snapshot) (row : ArrowDeclaration)
    (position : Nat) (history : List (Reached World)) :
    prefixTest view row position history = true ↔ ChecksPrefix view row position history := by
  induction history generalizing position with
  | nil => simp [prefixTest, ChecksPrefix]
  | cons pair rest ih =>
      rcases pair with ⟨value,world⟩
      simp [prefixTest, ChecksPrefix, Bool.and_eq_true, passes_at_iff, ih]

theorem survive_eq_filter (view : World → Snapshot) (history : List (Reached World))
    (position : Nat) (rows : List ArrowDeclaration) :
    survive view position history rows = rows.filter (fun row => prefixTest view row position history) := by
  induction history generalizing position rows with
  | nil => simp [survive, prefixTest]
  | cons pair rest ih =>
      rcases pair with ⟨value,world⟩
      simp [survive, prefixTest, advance, ih, List.filter_filter, Bool.and_comm]

theorem survive_append (view : World → Snapshot) (before after : List (Reached World))
    (position : Nat) (rows : List ArrowDeclaration) :
    survive view position (before ++ after) rows =
      survive view (position + before.length) after (survive view position before rows) := by
  induction before generalizing position rows with
  | nil => simp [survive]
  | cons pair rest ih =>
      rcases pair with ⟨value,world⟩
      simp only [List.cons_append, survive, ih, List.length_cons]
      congr 1
      omega

theorem survives_prefix_iff (view : World → Snapshot) (position : Nat) (history : List (Reached World))
    (rows : List ArrowDeclaration) (row : ArrowDeclaration) :
    row ∈ survive view position history rows ↔ row ∈ rows ∧ ChecksPrefix view row position history := by
  induction history generalizing position rows with
  | nil => simp [survive, ChecksPrefix]
  | cons first rest ih =>
      rcases first with ⟨value,world⟩
      simp only [survive, ih, advance, List.mem_filter, ChecksPrefix, passes_at_iff]
      exact and_assoc

theorem survive_sublist (view : World → Snapshot) (position : Nat) (history : List (Reached World))
    (rows : List ArrowDeclaration) : (survive view position history rows).Sublist rows := by
  induction history generalizing position rows with
  | nil => exact List.Sublist.refl _
  | cons first rest ih =>
      rcases first with ⟨value,world⟩
      exact (ih (position + 1) (advance (view world) position value rows)).trans List.filter_sublist

structure Operations (World Fault Effect : Type) where
  view : World → Snapshot
  evaluate : World → Term → Trace (Reached World) Fault Effect
  invoke : World → String → List Term → Trace (Reached World) Fault Effect

structure Prepared (World : Type) where
  world : World
  arguments : List Term
  surviving : List ArrowDeclaration

def deliver (ops : Operations World Fault Effect) (entry : List ArrowDeclaration) (position : Nat)
    (world : World) (argument : Term) : Trace (Reached World) Fault Effect :=
  if heldAt entry position then .answer (argument,world) .done else ops.evaluate world argument

/-- Bind is per producer occurrence. In particular a failure in this
continuation cannot run a later argument or the invocation. The original
producer's other occurrences and effects are retained by Trace.bind. -/
def prepare (ops : Operations World Fault Effect) (entry : List ArrowDeclaration) :
    Nat → List Term → World → List Term → List ArrowDeclaration → Trace (Prepared World) Fault Effect
  | _, [], world, ready, chains => .answer ⟨world,ready,chains⟩ .done
  | position, first :: rest, world, ready, chains =>
      (deliver ops entry position world first).bind fun (value, reached) =>
        let next := advance (ops.view reached) position value chains
        if !entry.isEmpty && next.isEmpty then .done
        else prepare ops entry (position + 1) rest reached (ready ++ [value]) next

def returnAccepted (snapshot : Snapshot) (chains : List ArrowDeclaration) (value : Term) : Bool :=
  chains.any fun row => decide (OutputGuard snapshot value row.outputType)

theorem return_accepted_iff (snapshot : Snapshot) (chains : List ArrowDeclaration) (value : Term) :
    returnAccepted snapshot chains value = true ↔
      ∃ row ∈ chains, OutputGuard snapshot value row.outputType := by
  simp [returnAccepted, List.any_eq_true]

/-- There is one body trace for an admitted tuple, not one for each row.
The filter applies to every result occurrence, in its own reached world. -/
def body (ops : Operations World Fault Effect) (head : String) (typed : Bool)
    (prepared : Prepared World) : Trace (Reached World) Fault Effect :=
  if typed then
    Boundary.call
      ⟨fun _ _ => !prepared.surviving.isEmpty,
        fun world _ value => returnAccepted (ops.view world) prepared.surviving value⟩
      (fun world args => ops.invoke world head args) prepared.world prepared.arguments
  else ops.invoke prepared.world head prepared.arguments

def run (ops : Operations World Fault Effect) (world : World) (head : String) (arguments : List Term) :
    Trace (Reached World) Fault Effect :=
  let entry := declarationsAt (ops.view world) head arguments.length
  (prepare ops entry 0 arguments world [] entry).bind (body ops head (!entry.isEmpty))

/-- Source-side recomputation checks each declaration by the whole reached
prefix. It uses the same producer for arguments and the same body; it does
not assume the stored survivor fibre is correct. -/
def sourcePrepare (ops : Operations World Fault Effect) (entry : List ArrowDeclaration) :
    List Term → World → List (Reached World) → Trace (Prepared World) Fault Effect
  | [], world, history =>
      .answer ⟨world, history.map Prod.fst, entry.filter (fun row => prefixTest ops.view row 0 history)⟩ .done
  | first :: rest, world, history =>
      (deliver ops entry history.length world first).bind fun observed =>
        let next := history ++ [observed]
        let admitted := entry.filter (fun row => prefixTest ops.view row 0 next)
        if !entry.isEmpty && admitted.isEmpty then .done
        else sourcePrepare ops entry rest observed.2 next

theorem source_prepare_exact (ops : Operations World Fault Effect) (entry : List ArrowDeclaration)
    (remaining : List Term) (world : World) (history : List (Reached World)) :
    sourcePrepare ops entry remaining world history =
      prepare ops entry history.length remaining world (history.map Prod.fst) (survive ops.view 0 history entry) := by
  induction remaining generalizing world history with
  | nil => simp [sourcePrepare, prepare, survive_eq_filter]
  | cons first rest ih =>
      simp only [sourcePrepare, prepare]
      congr 1
      funext observed
      rcases observed with ⟨value,reached⟩
      have next : survive ops.view 0 (history ++ [(value,reached)]) entry =
          advance (ops.view reached) history.length value (survive ops.view 0 history entry) := by
        rw [survive_append]
        simp only [Nat.zero_add, survive]
      rw [← survive_eq_filter, next]
      split
      · rfl
      · rw [ih, next]
        simp

theorem typed_body_exact (ops : Operations World Fault Effect) (head : String) (ready : Prepared World)
    (live : ready.surviving ≠ []) :
    body ops head true ready =
      (ops.invoke ready.world head ready.arguments).filter
        (fun result => returnAccepted (ops.view result.2) ready.surviving result.1) := by
  simp [body, Boundary.call, live]

theorem type_body_no_chain (ops : Operations World Fault Effect) (head : String) (ready : Prepared World)
    (empty : ready.surviving = []) : body ops head true ready = .done := by
  simp [body, Boundary.call, empty]

/-- Exact completed result multiset, not equality of sets. The only
quantification over declarations is inside the predicate for a result. -/
theorem typed_body_bag (ops : Operations World Fault Effect) (head : String) (ready : Prepared World)
    (live : ready.surviving ≠ []) :
    ((body ops head true ready).answers : Multiset (Reached World)) =
      ((ops.invoke ready.world head ready.arguments).answers : Multiset (Reached World)).filter
        (fun result => ∃ row ∈ ready.surviving, OutputGuard (ops.view result.2) result.1 row.outputType) := by
  let answers := (ops.invoke ready.world head ready.arguments).answers
  let accepted := fun result : Reached World => returnAccepted (ops.view result.2) ready.surviving result.1
  calc
    _ = (↑(answers.filter accepted) : Multiset (Reached World)) := by
      simp only [typed_body_exact ops head ready live, Trace.answers_filter, answers, accepted]
    _ = (answers : Multiset (Reached World)).filter (fun result => accepted result = true) := by
      rw [Multiset.filter_coe]
      congr 1
    _ = _ := Multiset.filter_congr fun _ _ => return_accepted_iff _ _ _

theorem typed_body_keeps_effects_and_fault (ops : Operations World Fault Effect)
    (head : String) (ready : Prepared World) (live : ready.surviving ≠ []) :
    (body ops head true ready).effects = (ops.invoke ready.world head ready.arguments).effects ∧
      (body ops head true ready).terminalFault = (ops.invoke ready.world head ready.arguments).terminalFault := by
  rw [typed_body_exact ops head ready live]
  exact ⟨Trace.effects_filter _ _, Trace.fault_filter _ _⟩

def outputVariants (ops : Operations World Fault Effect) (ready : Prepared World) (result : Reached World) :
    List (Reached World) :=
  (MainlineGroupedVariants.groups (fun _ : Reached World => ())
    ((ready.surviving.filter fun row =>
      decide (OutputGuard (ops.view result.2) result.1 row.outputType)).map (result, ·))).map
    MainlineGroupedVariants.Fibre.first

/-- Closed checking is the single-variant case of the same grouping law.
All compatible declarations are witnesses for the emitted occurrence. -/
theorem typed_body_groups_results (ops : Operations World Fault Effect)
    (head : String) (ready : Prepared World) (live : ready.surviving ≠ []) :
    body ops head true ready = MainlineGroupedVariants.perOccurrence
      (ops.invoke ready.world head ready.arguments) (outputVariants ops ready) := by
  rw [typed_body_exact ops head ready live, MainlineGroupedVariants.filter_is_single_variant]
  congr 1
  funext result
  rw [outputVariants, MainlineGroupedVariants.closed_fibre]
  let pass := fun row : ArrowDeclaration => decide (OutputGuard (ops.view result.2) result.1 row.outputType)
  have sign : (ready.surviving.filter pass).isEmpty = !ready.surviving.any pass := by
    induction ready.surviving with
    | nil => rfl
    | cons row later ih =>
        cases yes : pass row <;> simp [List.any_cons, yes, ih]
  change (if ready.surviving.any pass then [result] else []) =
    (if (ready.surviving.filter pass).isEmpty then [] else [result])
  rw [sign]
  cases ready.surviving.any pass <;> rfl

/-- The declarative input prefix and the independent result occurrence
fibres are two views of the same closed execution. -/
def sourceBody (ops : Operations World Fault Effect) (head : String) (typed : Bool) (ready : Prepared World) :
    Trace (Reached World) Fault Effect :=
  if typed then
    if ready.surviving.isEmpty then .done
    else MainlineGroupedVariants.perOccurrence (ops.invoke ready.world head ready.arguments)
      (outputVariants ops ready)
  else ops.invoke ready.world head ready.arguments

theorem source_body_exact (ops : Operations World Fault Effect) (head : String) (typed : Bool)
    (ready : Prepared World) : sourceBody ops head typed ready = body ops head typed ready := by
  cases typed with
  | false => rfl
  | true =>
      by_cases gone : ready.surviving = []
      · simpa [sourceBody, gone] using (type_body_no_chain ops head ready gone).symm
      · simpa [sourceBody, gone] using (typed_body_groups_results ops head ready gone).symm

def sourceRun (ops : Operations World Fault Effect) (world : World) (head : String) (arguments : List Term) :
    Trace (Reached World) Fault Effect :=
  let entry := declarationsAt (ops.view world) head arguments.length
  (sourcePrepare ops entry arguments world []).bind (sourceBody ops head (!entry.isEmpty))

/-- Incremental grouped execution and independent prefix/result checking
agree on the complete trace, including multiplicity, effects and terminal
faults. The producer and body obligations are the same on both sides. -/
theorem source_run_exact (ops : Operations World Fault Effect) (world : World) (head : String)
    (arguments : List Term) : sourceRun ops world head arguments = run ops world head arguments := by
  simp only [sourceRun, source_prepare_exact, run, List.length_nil, List.map_nil, survive]
  congr 1
  funext ready
  exact source_body_exact _ _ _ ready

/-- The first rejected occurrence never evaluates the dependent suffix.
The statement is about this continuation, not unrelated producer answers. -/
theorem argument_refusal_stops_suffix (ops : Operations World Fault Effect) (entry : List ArrowDeclaration)
    (position : Nat) (first : Term) (rest ready : List Term) (world reached : World) (value : Term)
    (chains : List ArrowDeclaration) (typed : entry ≠ [])
    (one : deliver ops entry position world first = .answer (value,reached) .done)
    (refused : advance (ops.view reached) position value chains = []) :
    prepare ops entry position (first :: rest) world ready chains = .done := by
  simp [prepare, one, Trace.bind_answer, refused, List.isEmpty_iff, typed]

#print axioms survives_prefix_iff
#print axioms source_run_exact
#print axioms typed_body_bag
#print axioms typed_body_keeps_effects_and_fault
#print axioms typed_body_groups_results
#print axioms argument_refusal_stops_suffix

end Mettapedia.Languages.MeTTa.PeTTa.MainlineGroupedCalls
