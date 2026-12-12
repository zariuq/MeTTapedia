module

public import Mettapedia.Languages.MeTTa.HE.Spec.Eval
public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Local readout of raw HE bindings

A stored binding is resolved along the current path of requests. A loop
prevents delivery of that binding, not of an enclosing public expression.
Expression marks depend on actual replacements, even a representative with
the same spelling, not on comparison of the erased expressions.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingReadout

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value Status)
open Spec.Type.RuntimeRefinement (applyTypeValuation)
open Mettapedia.Machines.ReadOnlyQuery

inductive Slot where
  | representative (name : String)
  | assigned (value : Value)
  deriving Repr

abbrev Graph := List (String × Slot)

/-- Only logical names and the source-selected class contents enter a read.
An assignment retains its marks, including marks inside the stored term. -/
def graphOf (assignments : Value.Environment) (equalities : List (String × String)) : Graph :=
  let bindings : Bindings := ⟨[], equalities⟩
  let declared := bindings.eqVarsInOrder
  ((assignments.map Prod.fst ++ declared).eraseDups).map fun name =>
    let group := bindings.eqClassOrdered name
    let slot := match group.findSome? (fun member => assignments.lookup member) with
      | some value => Slot.assigned value
      | none => Slot.representative (group.headD name)
    (name, slot)

def ofRecord (bindings : Bindings) : Graph :=
  graphOf (bindings.assignments.map fun (name, term) => (name, Value.ofAtom term)) bindings.equalities

inductive Reply where
  | missing
  | cycle
  | value (value : Value)
  deriving Repr

def Reply.replaced : Reply → Bool
  | .value _ => true
  | _ => false

structure Request where
  visited : List String
  name : String
  deriving DecidableEq, Repr

/-- Inside an assignment a loop aborts that assignment. At the surface it
leaves the particular unresolved variable in place. -/
inductive Position where
  | stored
  | surface

def consume (position : Position) (name : String) : Reply → Option (Value × Bool)
  | .missing => some (.var name, false)
  | .value value => some (value, true)
  | .cycle => match position with
    | .stored => none
    | .surface => some (.var name, false)

abbrev Query := Program Request Reply

mutual
def walk (position : Position) (visited : List String) : Value → Query (Option (Value × Bool))
  | .symbol name => .pure (some (.symbol name, false))
  | .grounded value => .pure (some (.grounded value, false))
  | .var name => .read ⟨visited, name⟩ fun reply => .pure (consume position name reply)
  | .expression status children =>
    map (Option.map fun (children, replaced) =>
      (.expression (if replaced then .active else status) children, replaced))
      (walkList position visited children)

def walkList (position : Position) (visited : List String) : List Value → Query (Option (List Value × Bool))
  | [] => .pure (some ([], false))
  | first :: later =>
    bind (walk position visited first) fun
      | none => .pure none
      | some (head, changed) => map (Option.map fun (tail, more) => (head :: tail, changed || more))
          (walkList position visited later)
end

/-- A sibling does not inherit another sibling's open resolution path. -/
theorem walk_read_path (position : Position) (visited : List String) (store : Request → Reply) (value : Value) :
    ∀ read ∈ (run store (walk position visited value)).reads, read.1.visited = visited := by
  induction value using Value.rec (motive_2 := fun children =>
      ∀ read ∈ (run store (walkList position visited children)).reads, read.1.visited = visited) with
  | symbol | grounded => simp [walk, run]
  | var name => simp [walk, run]
  | expression _ _ ih => simpa only [walk, run_map] using ih
  | nil =>
    rename_i read occurs
    change read ∈ [] at occurs
    cases occurs
  | cons first later left right =>
    rename_i read occurs
    cases reply : (run store (walk position visited first)).answer with
    | none =>
      simp only [walkList, run_bind, reply, run, List.append_nil] at occurs
      exact left read occurs
    | some pair =>
      rcases pair with ⟨head, changed⟩
      simp only [walkList, run_bind, reply, run_map, List.mem_append] at occurs
      exact occurs.elim (left read) (right read)

/-- The surface never aborts. Its replacement flag observes the consulted
variables, not the equality of printed values. -/
theorem walk_surface_completes (visited : List String) (store : Request → Reply) (term : Value) :
    ∃ value replaced, (run store (walk .surface visited term)).answer = some (value, replaced) ∧
      replaced = (run store (walk .surface visited term)).reads.any (fun read => read.2.replaced) := by
  induction term using Value.rec (motive_2 := fun children =>
      ∃ values replaced, (run store (walkList .surface visited children)).answer = some (values, replaced) ∧
        replaced = (run store (walkList .surface visited children)).reads.any (fun read => read.2.replaced)) with
  | symbol name => exact ⟨.symbol name, false, rfl, rfl⟩
  | grounded value => exact ⟨.grounded value, false, rfl, rfl⟩
  | var name =>
    cases answer : store ⟨visited, name⟩ with
    | missing => exact ⟨.var name, false, by simp [walk, run, answer, consume], by simp [walk, run, answer, Reply.replaced]⟩
    | cycle => exact ⟨.var name, false, by simp [walk, run, answer, consume], by simp [walk, run, answer, Reply.replaced]⟩
    | value value => exact ⟨value, true, by simp [walk, run, answer, consume], by simp [walk, run, answer, Reply.replaced]⟩
  | expression status children ih =>
    obtain ⟨values, replaced, observed, names⟩ := ih
    exact ⟨.expression (if replaced then .active else status) values, replaced,
      by simp only [walk, run_map, observed, Option.map_some], by simpa only [walk, run_map] using names⟩
  | nil => exact ⟨[], false, rfl, rfl⟩
  | cons first later left right =>
    obtain ⟨head, changed, headRead, headFlag⟩ := left
    obtain ⟨tail, more, tailRead, tailFlag⟩ := right
    refine ⟨head :: tail, changed || more, ?_, ?_⟩
    · simp only [walkList, run_bind, headRead, run_map, tailRead, Option.map_some]
    · simp only [walkList, run_bind, headRead, run_map, List.any_append, ← headFlag, ← tailFlag]

def stored : Option (Value × Bool) → Reply
  | none => .cycle
  | some (term, _) => .value term

def body (graph : Graph) (request : Request) : Query Reply :=
  if request.name ∈ request.visited then .pure .cycle
  else match graph.lookup request.name with
    | none => .pure .missing
    | some (.representative name) => .pure (.value (.var name))
    | some (.assigned value) => map stored (walk .stored (request.name :: request.visited) value)

def depth (graph : Graph) : Nat → Request → Reply
  | 0, _ => .cycle
  | n + 1, request => (run (depth graph n) (body graph request)).answer

def remaining (graph : Graph) (visited : List String) : Finset String :=
  (graph.map Prod.fst).toFinset \ visited.toFinset

def rank (graph : Graph) (request : Request) : Nat := (remaining graph request.visited).card

private theorem remaining_decreases (graph : Graph) (visited : List String) (name : String) (slot : Slot)
    (fresh : name ∉ visited) (found : graph.lookup name = some slot) :
    (remaining graph (name :: visited)).card < (remaining graph visited).card := by
  obtain ⟨left, right, shape, _⟩ := List.lookup_eq_some_iff.mp found
  have present : name ∈ graph.map Prod.fst := by simp [shape]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro key contained
    simp only [remaining, Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, not_or] at contained ⊢
    exact ⟨contained.1, contained.2.2⟩
  · intro same
    have member : name ∈ remaining graph visited := by simpa [remaining, fresh] using present
    rw [← same] at member
    simp [remaining] at member

theorem reads_decrease (graph : Graph) (store : Request → Reply) (request : Request) :
    ∀ read ∈ (run store (body graph request)).reads, rank graph read.1 < rank graph request := by
  intro read member
  unfold body at member
  split at member
  · simp [run] at member
  · rename_i fresh
    cases found : graph.lookup request.name with
    | none => simp [found, run] at member
    | some slot =>
      cases slot with
      | representative name => simp [found, run] at member
      | assigned value =>
        simp only [found, run_map] at member
        have path := walk_read_path .stored (request.name :: request.visited) store value read member
        simpa only [rank, path] using remaining_decreases graph request.visited request.name _ fresh found

theorem covered (graph : Graph) (request : Request) (fuel : Nat) (enough : rank graph request < fuel) :
    depthCovered (body graph) (depth graph) fuel request = true :=
  depthCovered_of_rank (body graph) (depth graph) (rank graph)
    (fun n request read occurs => reads_decrease graph (depth graph n) request read occurs) fuel request enough

def resolve (graph : Graph) (request : Request) : Reply :=
  depth graph (rank graph request + 1) request

theorem resolve_eq_covered_depth (graph : Graph) (request : Request) (fuel : Nat) (enough : rank graph request < fuel) :
    depth graph fuel request = resolve graph request := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le (show rank graph request + 1 ≤ fuel from enough)
  exact depthCovered_stable (body graph) (depth graph) (fun _ _ => rfl)
    _ extra request (covered graph request _ (Nat.lt_succ_self _))

theorem resolve_unfold (graph : Graph) (request : Request) :
    resolve graph request = (run (resolve graph) (body graph request)).answer := by
  change (run (depth graph (rank graph request)) (body graph request)).answer = _
  apply congrArg Observation.answer
  symm
  apply run_eq_of_agrees
  intro read occurs
  have enough := reads_decrease graph (depth graph (rank graph request)) request read occurs
  exact (resolve_eq_covered_depth graph read.1 (rank graph request) enough).symm.trans
    (run_agrees _ _ read occurs)

/-- Unbounded read semantics. The stored-term rule licenses each actual
recursive read in the traversal, and none after the first failed child. -/
inductive Resolves (graph : Graph) : Request → Reply → Prop where
  | repeated {request} : request.name ∈ request.visited → Resolves graph request .cycle
  | missing {request} : request.name ∉ request.visited → graph.lookup request.name = none →
      Resolves graph request .missing
  | representative {request name} : request.name ∉ request.visited →
      graph.lookup request.name = some (.representative name) → Resolves graph request (.value (.var name))
  | assigned {request value} (store : Request → Reply) : request.name ∉ request.visited →
      graph.lookup request.name = some (.assigned value) →
      (∀ read ∈ (run store (walk .stored (request.name :: request.visited) value)).reads,
        Resolves graph read.1 read.2) →
      Resolves graph request (stored (run store (walk .stored (request.name :: request.visited) value)).answer)

theorem Resolves.exact {graph : Graph} {request : Request} {reply : Reply} (source : Resolves graph request reply) :
    resolve graph request = reply := by
  induction source with
  | repeated seen => rw [resolve_unfold]; simp [body, seen, run]
  | missing fresh found => rw [resolve_unfold]; simp [body, fresh, found, run]
  | representative fresh found => rw [resolve_unfold]; simp [body, fresh, found, run]
  | assigned store fresh found _ ih =>
    rw [resolve_unfold]
    simp only [body, ite_eq_right fresh, found, run_map]
    rw [run_eq_of_agrees store (resolve graph) _ ih]

theorem resolves (graph : Graph) (request : Request) : Resolves graph request (resolve graph request) := by
  induction request using (InvImage.wf (rank graph) Nat.lt_wfRel.wf).induction with
  | h request ih =>
    rw [resolve_unfold graph request]
    unfold body
    split
    · exact .repeated ‹_›
    · rename_i fresh
      cases found : graph.lookup request.name with
      | none => exact .missing fresh found
      | some slot =>
        cases slot with
        | representative _ => exact .representative fresh found
        | assigned value =>
          simp only [run_map]
          apply Resolves.assigned (resolve graph) fresh found
          intro read member
          have small := remaining_decreases graph request.visited request.name _ fresh found
          have path := walk_read_path .stored (request.name :: request.visited) (resolve graph) value read member
          have exactReply := run_agrees (resolve graph) _ read member
          apply exactReply ▸ ih read.1 ?_
          change rank graph read.1 < rank graph request
          simpa only [rank, path] using small

theorem resolves_iff (graph : Graph) (request : Request) (reply : Reply) :
    Resolves graph request reply ↔ resolve graph request = reply :=
  ⟨Resolves.exact, fun same => same ▸ resolves graph request⟩

/-- Unused changes of representation do not change a raw variable read.
The two finite presentations can use different termination bounds. -/
theorem resolve_eq_of_lookup {first second : Graph}
    (same : ∀ name, first.lookup name = second.lookup name) (request : Request) :
    resolve first request = resolve second request := by
  have sameBody : body first = body second := funext fun key => by simp only [body, same]
  have bounded : ∀ n, depth first n = depth second n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => funext key; simp only [depth, ih, sameBody]
  let fuel := max (rank first request) (rank second request) + 1
  have leftBound : rank first request < fuel := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have rightBound : rank second request < fuel := Nat.lt_succ_of_le (Nat.le_max_right _ _)
  exact (resolve_eq_covered_depth first request fuel leftBound).symm.trans
    ((congrFun (bounded fuel) request).trans (resolve_eq_covered_depth second request fuel rightBound))

/-- At a public read, replacing the root variable reopens an inserted root
expression too. Substituting an inserted value below the root does not
discard the inserted value's own marks. -/
def surface (term : Value) : Query Value :=
  map (fun
    | none => term
    | some (value, replaced) => if replaced then value.withStatus .active else value)
    (walk .surface [] term)

def materialize (graph : Graph) (term : Value) : Value :=
  (run (resolve graph) (surface term)).answer

theorem materialize_eq_of_lookup {first second : Graph}
    (same : ∀ name, first.lookup name = second.lookup name) (term : Value) :
    materialize first term = materialize second term := by
  unfold materialize
  rw [show resolve first = resolve second from funext (resolve_eq_of_lookup same)]

theorem surface_read_licenses (graph : Graph) (term : Value) :
    ∀ read ∈ (run (resolve graph) (surface term)).reads, Resolves graph read.1 read.2 := by
  intro read present
  exact (resolves_iff graph read.1 read.2).2 (run_agrees _ _ read present)

inductive Materializes (graph : Graph) : Value → Value → Prop where
  | observed (term : Value) (store : Request → Reply) :
      (∀ read ∈ (run store (surface term)).reads, Resolves graph read.1 read.2) →
      Materializes graph term (run store (surface term)).answer

/-- Every completed public read has a source derivation, and the executed
readout equals every independently licensed derivation, including marks. -/
theorem materializes_iff (graph : Graph) (term out : Value) :
    Materializes graph term out ↔ materialize graph term = out := by
  constructor
  · intro source
    cases source with
    | observed store witnesses =>
      unfold materialize
      rw [run_eq_of_agrees store (resolve graph) _ (fun read member => (witnesses read member).exact)]
  · rintro rfl
    exact .observed term (resolve graph) (surface_read_licenses graph term)

def printed (store : Request → Reply) (visited : List String) (name : String) : Atom :=
  match store ⟨visited, name⟩ with
  | .value value => value.erase
  | _ => .var name

theorem walk_surface_erases (visited : List String) (store : Request → Reply) (term : Value) :
    (run store (walk .surface visited term)).answer.map (fun v => v.1.erase) =
      some (applyTypeValuation (printed store visited) term.erase) := by
  induction term using Value.rec (motive_2 := fun children =>
      (run store (walkList .surface visited children)).answer.map (fun v => v.1.map Value.erase) =
        some ((children.map Value.erase).map (applyTypeValuation (printed store visited)))) with
  | symbol | grounded => simp only [walk, run, Option.map_some, Value.erase, applyTypeValuation]
  | var name =>
    cases reply : store ⟨visited, name⟩ <;> simp [walk, run, reply, consume, Value.erase, applyTypeValuation, printed]
  | expression status children ih =>
    cases read : (run store (walkList .surface visited children)).answer with
    | none => rw [read] at ih; cases ih
    | some report =>
      rcases report with ⟨values, used⟩
      have parts := Option.some.inj (by simpa only [read, Option.map_some] using ih)
      simp only [walk, run_map, read, Option.map_some, Value.erase, applyTypeValuation, parts]
  | nil => rfl
  | cons term later head rest =>
    cases first : (run store (walk .surface visited term)).answer with
    | none => rw [first] at head; cases head
    | some report =>
      rcases report with ⟨value, used⟩
      cases following : (run store (walkList .surface visited later)).answer with
      | none => rw [following] at rest; cases rest
      | some report =>
        rcases report with ⟨values, more⟩
        have firstSame := Option.some.inj (by simpa only [first, Option.map_some] using head)
        have tailSame := Option.some.inj (by simpa only [following, Option.map_some] using rest)
        simp only [walkList, run_bind, first, run_map, following, Option.map_some, List.map_cons, firstSame, tailSame]

/-- The unmarked view substitutes exactly the individually resolved terms.
This projection has no information about whether a resulting expression
will be delivered or interpreted. -/
theorem materialize_erases (graph : Graph) (term : Value) :
    (materialize graph term).erase = applyTypeValuation (printed (resolve graph) []) term.erase := by
  obtain ⟨observed, replaced, checked, _⟩ := walk_surface_completes [] (resolve graph) term
  have erased : observed.erase = _ := Option.some.inj (by
    have law := walk_surface_erases [] (resolve graph) term
    simpa only [checked, Option.map_some] using law)
  cases replaced <;> simp only [materialize, surface, run_map, checked, Bool.false_eq_true, ite_false,
    ite_true, Value.erase_withStatus, erased]

theorem expression_status (graph : Graph) (previous : Status) (children : List Value) :
    (materialize graph (.expression previous children)).status =
      if (run (resolve graph) (surface (.expression previous children))).reads.any
        (fun read => read.2.replaced) then .active else previous := by
  obtain ⟨values, changed, witnessed, flag⟩ := walk_surface_completes [] (resolve graph) (.expression previous children)
  simp only [materialize, surface, run_map, witnessed, ← flag]
  cases changed with
  | true => cases values <;> simp [Value.withStatus, Value.status]
  | false =>
    simp only [walk, run_map] at witnessed
    cases answer : (run (resolve graph) (walkList .surface [] children)).answer with
    | none => simp [answer] at witnessed
    | some pair =>
      rcases pair with ⟨observed, flag⟩
      simp only [answer, Option.map_some, Option.some.injEq, Prod.mk.injEq] at witnessed
      obtain ⟨rfl, rfl⟩ := witnessed
      rfl

#print axioms walk_read_path
#print axioms walk_surface_completes
#print axioms covered
#print axioms resolve_unfold
#print axioms resolves_iff
#print axioms resolve_eq_of_lookup
#print axioms materialize_eq_of_lookup
#print axioms surface_read_licenses
#print axioms materializes_iff
#print axioms materialize_erases
#print axioms expression_status

end Mettapedia.Languages.MeTTa.HE.RawBindingReadout
