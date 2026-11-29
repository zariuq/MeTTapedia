import Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry

/-!
# Grounded HE outcomes on raw bindings

The primitive returns an occurrence word, not evaluated bodies. A binding
patch is merged on the left of the reached caller record, without the
equation query's subsequent loop filter. An empty patch uses the caller
classes themselves. Coverage is required before declaring the whole
native result empty.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawGroundedInvocation

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval (NativeBindingMode NativeValueProvenance)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (WorldEnvironment)
open Mettapedia.Machines.ReadOnlyQuery
open HERawTypedPreparation (Presents)
open HERawEquationEntry (Call)

abbrev NativeOccurrence := Value × Option Bindings

def needsRecord (outcome : GroundedResult Value) : Prop :=
  ∃ word value patch, outcome = .ok word ∧ (value,patch) ∈ word ∧ patch ≠ Bindings.empty

/-- With no patch, keep the original classes, including annotated stored
values. An explicit empty patch and no patch have the same merge. -/
def prepareOne (before : Bindings) (row : Value × Bindings) : MatchDepth.Query (List NativeOccurrence) :=
  if row.2 = Bindings.empty then .pure [(row.1,none)]
  else if before = Bindings.empty then .pure [(row.1,some row.2)]
  else .read (.merge row.2 before) fun rows => .pure (rows.map fun record => (row.1,some record))

def prepare (before : Bindings) (word : List (Value × Bindings)) : MatchDepth.Query (List NativeOccurrence) :=
  flatTraverse word (prepareOne before)

inductive Outcome where
  | terminal (value : Value)
  | occurrences (word : List NativeOccurrence)

def completedWord : List NativeOccurrence → Outcome
  | [] => .terminal (.ofAtom Atom.empty)
  | first :: rest => .occurrences (first :: rest)

def capture (subject : Value) (before : Bindings) (bounds : Nat) : GroundedResult Value → Option Outcome
  | .ok word =>
    let prepared := prepare before word
    if MatchDepth.queryCovered bounds prepared then
      some (completedWord (run (evalMatch bounds) prepared).answer)
    else none
  | .runtimeError message => some (.terminal (.ofAtom (Atom.error subject.erase (.symbol message))))
  | .noReduce | .incorrectArgument => some (.terminal (.ofAtom Atom.notReducible))

theorem empty_patch_is_independent (before : Bindings) (value : Value) :
    prepareOne before (value,Bindings.empty) = .pure [(value,none)] := by simp [prepareOne]

theorem no_patch_reads_no_record (word : List (Value × Bindings))
    (empty : ∀ row ∈ word, row.2 = Bindings.empty) (before : Bindings) :
    prepare before word = .pure (word.map fun row => (row.1,none)) := by
  induction word with
  | nil => rfl
  | cons first rest ih =>
    have head := empty first List.mem_cons_self
    have tail := ih (fun row present => empty row (List.mem_cons_of_mem _ present))
    change bind (prepareOne before first) (fun one => map (one ++ ·) (prepare before rest)) = _
    rw [show prepareOne before first = .pure [(first.1,none)] by simp [prepareOne,head]]
    change map (fun tail => (first.1,none) :: tail) (prepare before rest) = _
    rw [tail]
    rfl

theorem completed_ok_exact (subject : Value) (before : Bindings) (bounds : Nat)
    (word : List (Value × Bindings)) (answer : Outcome) :
    capture subject before bounds (.ok word) = some answer ↔
      MatchDepth.queryCovered bounds (prepare before word) = true ∧
      completedWord (run (evalMatch bounds) (prepare before word)).answer = answer := by
  cases covered : MatchDepth.queryCovered bounds (prepare before word) <;> simp [capture, covered]

theorem covered_capture_stable {subject : Value} {before : Bindings} {bounds : Nat}
    {outcome : GroundedResult Value} {answer : Outcome}
    (read : capture subject before bounds outcome = some answer) (extra : Nat) :
    capture subject before (bounds + extra) outcome = some answer := by
  cases outcome with
  | ok word =>
    obtain ⟨covered,wordExact⟩ := (completed_ok_exact subject before bounds word answer).mp read
    have same := MatchDepth.queryCovered_stable bounds extra _ covered
    have later : MatchDepth.queryCovered (bounds + extra) (prepare before word) = true := by
      unfold MatchDepth.queryCovered at covered ⊢
      rw [same]
      exact List.all_eq_true.mpr fun visited present =>
        matchCovered_mono bounds extra visited.1 (List.all_eq_true.mp covered visited present)
    exact (completed_ok_exact subject before (bounds + extra) word answer).mpr
      ⟨later, congrArg (fun observed => completedWord observed.answer) same |>.trans wordExact⟩
  | runtimeError _ | noReduce | incorrectArgument => exact read

/-- Record construction is required only when a real patch consults it.
Dropping a producer occurrence is not a way to avoid constructing it. -/
def Licensed (frame : RawBindingScopeExit.Frame) (outcome : GroundedResult Value) (before : Bindings) : Prop :=
  needsRecord outcome → Presents before frame

theorem capture_ignores_unneeded_record (subject : Value) (first second : Bindings) (bounds : Nat)
    (outcome : GroundedResult Value) (unused : ¬ needsRecord outcome) :
    capture subject first bounds outcome = capture subject second bounds outcome := by
  cases outcome with
  | ok word =>
    have noPatch : ∀ row ∈ word, row.2 = Bindings.empty := by
      intro row found
      by_contra ne
      exact unused ⟨word,row.1,row.2,rfl,found,ne⟩
    simp only [capture, no_patch_reads_no_record word noPatch]
  | runtimeError _ | noReduce | incorrectArgument => rfl

inductive Reached (caller : RawBindingScopeExit.Frame) : Option Bindings → RawBindingScopeExit.Frame → Prop where
  | original : Reached caller none caller
  | merged {record frame} : Presents record frame → Reached caller (some record) frame

def readValue (mode : NativeBindingMode) (frame : RawBindingScopeExit.Frame) (value : Value) : Value :=
  match mode with
  | .raw => value
  | .materialized => RawBindingReadout.materialize (RawBindingScopeExit.graph frame) value

theorem no_patch_cannot_replace_classes {caller frame : RawBindingScopeExit.Frame}
    (reached : Reached caller none frame) : frame = caller := by cases reached; rfl

variable {Context World : Type}

/-- One execution at the already materialized call. The plain grounded
service consumes no finite valuation or return type. A configured scoped
service is not silently replaced by the plain service. -/
structure Enter (env : WorldEnvironment Context World) (label : Context) (world : World)
    (call : Call) (bounds : Nat) (mode : NativeBindingMode) (provenance : NativeValueProvenance)
    (answer : Outcome) (reached : World) : Prop where
  authorized : env.services.scopedGroundedCall = none
  primitive : ∃ grounded arguments outcome before,
    call.input.erase = .expression (.grounded grounded :: arguments) ∧
    env.dispatch.executable (.grounded grounded) ∧
    mode = env.dispatch.bindingMode (.grounded grounded) arguments ∧
    provenance = env.dispatch.valueProvenance (.grounded grounded) arguments ∧
    env.services.groundedCall label world call.input outcome reached ∧
    Licensed call.frame outcome before ∧ capture call.input before bounds outcome = some answer

theorem Enter.host {env : WorldEnvironment Context World} {label : Context} {world reached : World}
    {call : Call} {bounds : Nat} {mode : NativeBindingMode} {provenance : NativeValueProvenance} {answer : Outcome}
    (source : Enter env label world call bounds mode provenance answer reached) :
    Spec.Eval.Minimal.HostCall env.dispatch call.input.erase := by
  obtain ⟨grounded,arguments,_,_,shaped,executable,_,_,_,_,_⟩ := source.primitive
  exact ⟨.grounded grounded,arguments,shaped,executable⟩

theorem no_reduce_is_not_empty (subject : Value) (before : Bindings) (bounds : Nat) :
    capture subject before bounds .noReduce = some (.terminal (.ofAtom Atom.notReducible)) ∧
    capture subject before bounds .incorrectArgument = some (.terminal (.ofAtom Atom.notReducible)) ∧
    capture subject before bounds (.ok []) = some (.terminal (.ofAtom Atom.empty)) :=
  ⟨rfl,rfl,rfl⟩

#print axioms empty_patch_is_independent
#print axioms no_patch_reads_no_record
#print axioms completed_ok_exact
#print axioms covered_capture_stable
#print axioms capture_ignores_unneeded_record
#print axioms no_patch_cannot_replace_classes
#print axioms Enter.host
#print axioms no_reduce_is_not_empty

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawGroundedInvocation
