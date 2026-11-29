import Mettapedia.Languages.MeTTa.SpaceTheory.HERawGroundedInvocation

/-!
# Preparing the branches of raw minimal HE unify

Match the actual operands, merge each result on the left of the caller,
and filter looping merged records. This filter belongs to unify, not to
all producers. Only a complete empty result permits the else branch.
Preparation does not execute either branch.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawUnify

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value)
open Spec.Type.Presentation.BindingTheory (aliasConstraints)
open Mettapedia.Machines.ReadOnlyQuery
open HERawTypedPreparation (Presents)

def matchAndMerge (before : Bindings) (left right : Value) : MatchDepth.Query (List Bindings) :=
  .read (.atoms left.erase right.erase) fun candidates =>
    flatTraverse candidates fun matched => .read (.merge matched (aliasConstraints before)) .pure

def survivors (before : Bindings) (left right : Value) (bounds : Nat) : List Bindings :=
  (run (evalMatch bounds) (matchAndMerge before left right)).answer.filter fun record => !record.hasLoop

inductive Decision where
  | otherwise
  | consequent (first : Bindings) (later : List Bindings)

def decideWord : List Bindings → Decision
  | [] => .otherwise
  | first :: later => .consequent first later

def capture (before : Bindings) (left right : Value) (bounds : Nat) : Option Decision :=
  if MatchDepth.queryCovered bounds (matchAndMerge before left right) then
    some (decideWord (survivors before left right bounds))
  else none

theorem capture_at_zero (before : Bindings) (left right : Value) :
    capture before left right 0 = none := rfl

theorem otherwise_exact (before : Bindings) (left right : Value) (bounds : Nat) :
    capture before left right bounds = some .otherwise ↔
      MatchDepth.queryCovered bounds (matchAndMerge before left right) = true ∧
      survivors before left right bounds = [] := by
  cases complete : MatchDepth.queryCovered bounds (matchAndMerge before left right) <;>
    cases found : survivors before left right bounds <;> simp [capture,complete,found,decideWord]

theorem consequent_exact (before : Bindings) (left right : Value) (bounds : Nat)
    (first : Bindings) (later : List Bindings) :
    capture before left right bounds = some (.consequent first later) ↔
      MatchDepth.queryCovered bounds (matchAndMerge before left right) = true ∧
      survivors before left right bounds = first :: later := by
  cases complete : MatchDepth.queryCovered bounds (matchAndMerge before left right) <;>
    cases found : survivors before left right bounds <;> simp [capture,complete,found,decideWord]

theorem survivor_is_an_actual_loop_free_merge {before record : Bindings} {left right : Value} {bounds : Nat}
    (kept : record ∈ survivors before left right bounds) :
    record.hasLoop = false ∧
      ∃ matched, matched ∈ evalMatch bounds (.atoms left.erase right.erase) ∧
        record ∈ evalMatch bounds (.merge matched (aliasConstraints before)) := by
  obtain ⟨observed, noLoop⟩ := List.mem_filter.mp kept
  refine ⟨Bool.eq_false_of_not_eq_true' noLoop,?_⟩
  change record ∈ (run (evalMatch bounds) (flatTraverse (evalMatch bounds (.atoms left.erase right.erase))
    fun matched => .read (.merge matched (aliasConstraints before)) .pure)).answer at observed
  rw [run_flatTraverse] at observed
  obtain ⟨matched,first,joined⟩ := List.mem_flatMap.mp observed
  exact ⟨matched,first,by simpa [run] using joined⟩

theorem capture_stable {before : Bindings} {left right : Value} {bounds : Nat} {decision : Decision}
    (observed : capture before left right bounds = some decision) (extra : Nat) :
    capture before left right (bounds + extra) = some decision := by
  let query := matchAndMerge before left right
  cases complete : MatchDepth.queryCovered bounds query with
  | false =>
    simp [capture, show MatchDepth.queryCovered bounds (matchAndMerge before left right) = false from complete] at observed
  | true =>
    have same := MatchDepth.queryCovered_stable bounds extra query complete
    have later : MatchDepth.queryCovered (bounds + extra) query = true := by
      unfold MatchDepth.queryCovered at complete ⊢
      rw [same]
      exact List.all_eq_true.mpr fun visited present =>
        matchCovered_mono bounds extra visited.1 (List.all_eq_true.mp complete visited present)
    change (if MatchDepth.queryCovered bounds query then
      some (decideWord ((run (evalMatch bounds) query).answer.filter fun record => !record.hasLoop)) else none) =
      some decision at observed
    change (if MatchDepth.queryCovered (bounds + extra) query then
      some (decideWord ((run (evalMatch (bounds + extra)) query).answer.filter fun record => !record.hasLoop)) else none) =
      some decision
    simpa only [complete,later,if_true,same] using observed

private theorem projectSuccess (template : Atom) (records : List Bindings) :
    (records.filterMap (fun record => if record.hasLoop then none else
      some (record.applyFull template (record.resolutionFuel template),record))).map Prod.snd =
      records.filter (fun record => !record.hasLoop) := by
  induction records with
  | nil => rfl
  | cons first later ih => cases loops : first.hasLoop <;> simp [loops,ih]

/-- The record sequence of the query is the sequence of the primitive's
successful occurrences. Readout of their annotated templates is deferred
until the corresponding record reaches the receiver. -/
theorem survivors_are_the_source_records (before : Bindings) (left right : Value)
    (template : Atom) (bounds : Nat) :
    survivors before left right bounds =
      (unifySuccessResults left.erase right.erase template before bounds).map Prod.snd := by
  change ((run (evalMatch bounds) (flatTraverse (matchAtoms left.erase right.erase bounds)
    fun matched => .read (.merge matched (aliasConstraints before)) .pure)).answer.filter _) = _
  rw [run_flatTraverse,List.filter_flatMap]
  simp only [unifySuccessResults,List.map_flatMap,projectSuccess]
  rfl

/-- An unchanged reply carries the caller's frame. A consequent carries
its own merged record and an as-yet unread template. -/
inductive Reply where
  | unchanged (value : Value)
  | bound (template : Value) (record : Bindings)

def Decision.replies (yes no : Value) : Decision → List Reply
  | .otherwise => [.unchanged no]
  | .consequent first later => (first :: later).map (.bound yes)

def arityError (dispatch : Spec.Eval.GroundedDispatch) (input : Value) : Value :=
  .ofAtom (mkErrorMessage input.erase (dispatch.unifyBadArityMessage input.erase))

inductive Reads (dispatch : Spec.Eval.GroundedDispatch) (bounds : Nat) (caller : RawBindingScopeExit.Frame) :
    Value → List Reply → Prop where
  | covered {status left right yes no incoming decision} :
      Presents incoming caller → capture incoming left right bounds = some decision →
      Reads dispatch bounds caller (.expression status [.symbol "unify",left,right,yes,no])
        (decision.replies yes no)
  | badArity {status tail} :
      tail.length ≠ 4 →
      Reads dispatch bounds caller (.expression status (.symbol "unify" :: tail))
        [.unchanged (arityError dispatch (.expression status (.symbol "unify" :: tail)))]

theorem Reads.embedded {dispatch : Spec.Eval.GroundedDispatch} {bounds : Nat}
    {caller : RawBindingScopeExit.Frame} {input : Value} {word : List Reply}
    (reading : Reads dispatch bounds caller input word) :
    Spec.Eval.Minimal.embeddedInstruction input.erase = true := by
  cases reading <;> simp [Value.erase, Spec.Eval.Minimal.embeddedInstruction]

theorem well_formed_reads_exact (dispatch : Spec.Eval.GroundedDispatch) (bounds : Nat)
    (caller : RawBindingScopeExit.Frame) (status : Spec.Eval.Entry.Status)
    (left right yes no : Value) (word : List Reply) :
    Reads dispatch bounds caller (.expression status [.symbol "unify",left,right,yes,no]) word ↔
      ∃ incoming decision, Presents incoming caller ∧ capture incoming left right bounds = some decision ∧
        word = decision.replies yes no := by
  constructor
  · intro reading
    generalize input : (Value.expression status [.symbol "unify",left,right,yes,no]) = value at reading
    cases reading with
    | covered presented selected =>
      cases input
      exact ⟨_,_,presented,selected,rfl⟩
    | badArity wrong =>
      have same := (List.cons.inj (Value.expression.inj input).2).2
      exact (wrong (congrArg List.length same).symm).elim
  · rintro ⟨_,_,presented,selected,rfl⟩
    exact .covered presented selected

inductive Returns (caller : RawBindingScopeExit.Frame) : Reply → Value → RawBindingScopeExit.Frame → Prop where
  | unchanged (value : Value) : Returns caller (.unchanged value) value caller
  | bound {template record frame} : Presents record frame →
      Returns caller (.bound template record)
        (RawBindingReadout.materialize (RawBindingScopeExit.graph frame) template) frame

theorem unchanged_returns_exact (caller : RawBindingScopeExit.Frame) (otherwise result : Value)
    (frame : RawBindingScopeExit.Frame) :
    Returns caller (.unchanged otherwise) result frame ↔ result = otherwise ∧ frame = caller := by
  constructor
  · intro returned
    cases returned
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .unchanged _

theorem bound_returns_exact (caller frame : RawBindingScopeExit.Frame) (template result : Value) (record : Bindings) :
    Returns caller (.bound template record) result frame ↔
      Presents record frame ∧ RawBindingReadout.Materializes (RawBindingReadout.ofRecord record) template result := by
  constructor
  · intro returned
    cases returned with
    | bound presented =>
      exact ⟨presented, (RawBindingReadout.materializes_iff ..).mpr
        (RawBindingReadout.materialize_eq_of_lookup presented.reads template)⟩
  · rintro ⟨presented,read⟩
    rw [← (RawBindingReadout.materializes_iff ..).mp read,
      RawBindingReadout.materialize_eq_of_lookup presented.reads template]
    exact .bound presented

namespace Controls

private def unary (tag : String) (name : String) : Atom := .expression [.symbol tag,.var name]
private def caller := Bindings.empty.assign "x" (unary "F" "y")
private def patch := Bindings.empty.assign "y" (unary "G" "x")
private def cycle := patch.assign "x" (unary "F" "y")
private def lhs : Value := .var "y"
private def rhs : Value := .ofAtom (unary "G" "x")
private def answer : Value := .symbol "kept"

theorem a_looping_merge_takes_the_else_branch_of_unify :
    (run (evalMatch 10) (matchAndMerge caller lhs rhs)).answer = [cycle] ∧
      cycle.hasLoop = true ∧ capture caller lhs rhs 10 = some .otherwise := by cbv

theorem the_same_merge_can_survive_grounded_return :
    HERawGroundedInvocation.capture lhs caller 10 (.ok [(answer,patch)]) =
      some (.occurrences [(answer,some cycle)]) := by cbv

theorem cutoff_is_not_unifys_else_branch : capture caller lhs rhs 0 = none := by cbv

theorem a_genuine_match_prepares_a_consequent :
    capture Bindings.empty (.var "v") (.symbol "literal") 10 =
      some (.consequent (Bindings.empty.assign "v" (.symbol "literal")) []) := by cbv

theorem a_bare_alias_enters_as_a_class_equality :
    capture (Bindings.empty.assign "x" (.var "y")) (.symbol "a") (.symbol "a") 10 =
      some (.consequent (Bindings.empty.addEquality "x" "y") []) := by cbv

#print axioms a_looping_merge_takes_the_else_branch_of_unify
#print axioms the_same_merge_can_survive_grounded_return
#print axioms cutoff_is_not_unifys_else_branch
#print axioms a_genuine_match_prepares_a_consequent
#print axioms a_bare_alias_enters_as_a_class_equality

end Controls

#print axioms otherwise_exact
#print axioms consequent_exact
#print axioms capture_at_zero
#print axioms survivor_is_an_actual_loop_free_merge
#print axioms capture_stable
#print axioms survivors_are_the_source_records
#print axioms Reads.embedded
#print axioms well_formed_reads_exact
#print axioms unchanged_returns_exact
#print axioms bound_returns_exact

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawUnify
