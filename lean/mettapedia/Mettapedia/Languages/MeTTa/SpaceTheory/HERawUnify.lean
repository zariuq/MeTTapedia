import Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation

/-!
# Preparing the branches of raw minimal HE unify

Use the shared raw class matcher on the actual operands. The standalone
match rejects loops before any merge. Each remaining match is merged on
the left of the reached caller and tested for loops again. Only a
completed empty word permits the unread else branch.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawUnify

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Spec.Eval.Entry (Value Status)
open Mettapedia.Machines.ReadOnlyQuery
open RawBindingScopeExit (Frame graph)
open RawBindingReconciliation (Profile Query Request collectWords evaluate queryCovered looping nonLooping mem_nonLooping)

def matchAndMerge (caller : Frame) (left right : Value) : Query (Option (List Frame)) :=
  RawBindingReconciliation.matchAndMerge caller left right nonLooping

theorem prepared_word (read : Request → RawBindingReconciliation.Reply) (caller : Frame) (left right : Value) :
    (run read (matchAndMerge caller left right)).answer = (read (.atoms left right)).bind fun candidates =>
      collectWords (nonLooping candidates) fun matched => (read (.merge matched caller)).map nonLooping :=
  RawBindingReconciliation.run_matchAndMerge read caller left right nonLooping

def capture (profile : Profile) (caller : Frame) (left right : Value) (depth : Nat) : Option (List Frame) :=
  let query := matchAndMerge caller left right
  if queryCovered profile depth query then (run (evaluate profile depth) query).answer else none

theorem capture_at_zero (profile : Profile) (caller : Frame) (left right : Value) :
    capture profile caller left right 0 = none := rfl

theorem capture_exact (profile : Profile) (caller : Frame) (left right : Value) (depth : Nat) (word : List Frame) :
    capture profile caller left right depth = some word ↔
      queryCovered profile depth (matchAndMerge caller left right) = true ∧
        ∃ candidates, evaluate profile depth (.atoms left right) = some candidates ∧
          collectWords (nonLooping candidates) (fun matched =>
            (evaluate profile depth (.merge matched caller)).map nonLooping) = some word := by
  cases license : queryCovered profile depth (matchAndMerge caller left right) <;>
    simp [capture,license,prepared_word,Option.bind_eq_some_iff]

/-- Even a completed empty word requires deciding each eligible match's
caller merge. A rejected standalone match is not among these obligations. -/
theorem ready_checks_all_eligible_merges {profile : Profile} {caller : Frame} {left right : Value}
    {depth : Nat} {word : List Frame} (finished : capture profile caller left right depth = some word) :
    ∃ candidates, evaluate profile depth (.atoms left right) = some candidates ∧
      ∀ matched ∈ candidates, looping matched = false →
        ∃ merged, evaluate profile depth (.merge matched caller) = some merged := by
  obtain ⟨_,candidates,matchedWord,combined⟩ := (capture_exact ..).mp finished
  refine ⟨candidates,matchedWord,?_⟩
  intro matched present sound
  have eligible := (mem_nonLooping ..).mpr ⟨present,sound⟩
  obtain ⟨_,ran⟩ := RawBindingReconciliation.every_collected_word_completed combined matched eligible
  obtain ⟨merged,ready,_⟩ := Option.map_eq_some_iff.mp ran
  exact ⟨merged,ready⟩

theorem survivor_passes_both_loop_checks {profile : Profile} {caller frame : Frame} {left right : Value}
    {depth : Nat} {word : List Frame} (finished : capture profile caller left right depth = some word)
    (kept : frame ∈ word) : looping frame = false ∧
      ∃ candidates matched merged,
        evaluate profile depth (.atoms left right) = some candidates ∧
        matched ∈ candidates ∧ looping matched = false ∧
        evaluate profile depth (.merge matched caller) = some merged ∧ frame ∈ merged := by
  obtain ⟨_,candidates,matchedWord,combined⟩ := (capture_exact ..).mp finished
  obtain ⟨matched,eligible,emitted,source,found⟩ := RawBindingReconciliation.collected_word_occurs combined kept
  obtain ⟨merged,ran,rfl⟩ := Option.map_eq_some_iff.mp source
  obtain ⟨sees,acyclic⟩ := (mem_nonLooping ..).mp found
  obtain ⟨searched,noLoop⟩ := (mem_nonLooping ..).mp eligible
  exact ⟨acyclic,candidates,matched,merged,matchedWord,searched,noLoop,ran,sees⟩

theorem capture_stable {profile : Profile} {caller : Frame} {left right : Value} {depth : Nat} {word : List Frame}
    (observed : capture profile caller left right depth = some word) (extra : Nat) :
    capture profile caller left right (depth + extra) = some word := by
  have covered := ((capture_exact ..).mp observed).1
  have later := RawBindingReconciliation.query_covered_later profile depth extra _ covered
  have replay := RawBindingReconciliation.query_replay profile depth extra _ covered
  simpa only [capture,covered,later,ite_true,replay] using observed

/-- An unchanged reply carries the caller's frame. A consequent carries
its own reached classes and an as-yet unread template. -/
inductive Reply where
  | unchanged (value : Value)
  | bound (template : Value) (frame : Frame)

def replies (yes no : Value) : List Frame → List Reply
  | [] => [.unchanged no]
  | first :: later => (first :: later).map (.bound yes)

theorem replies_offer_else_only_for_empty (yes no : Value) (word : List Frame) :
    replies yes no word = [.unchanged no] ↔ word = [] := by
  cases word <;> simp [replies]

def arityError (dispatch : Spec.Eval.GroundedDispatch) (input : Value) : Value :=
  .expression .active [.symbol "Error",input,.symbol (dispatch.unifyBadArityMessage input.erase)]

theorem arity_error_erases (dispatch : Spec.Eval.GroundedDispatch) (input : Value) :
    (arityError dispatch input).erase = mkErrorMessage input.erase (dispatch.unifyBadArityMessage input.erase) := by
  simp [arityError,Value.erase,mkErrorMessage,Atom.error]

inductive Reads (dispatch : Spec.Eval.GroundedDispatch) (selected : Option Profile) (depth : Nat) (caller : Frame) :
    Value → List Reply → Prop where
  | covered {status left right yes no profile word} :
      selected = some profile → capture profile caller left right depth = some word →
      Reads dispatch selected depth caller (.expression status [.symbol "unify",left,right,yes,no])
        (replies yes no word)
  | badArity {status tail} :
      tail.length ≠ 4 →
      Reads dispatch selected depth caller (.expression status (.symbol "unify" :: tail))
        [.unchanged (arityError dispatch (.expression status (.symbol "unify" :: tail)))]

theorem Reads.embedded {dispatch : Spec.Eval.GroundedDispatch} {selected : Option Profile} {depth : Nat}
    {caller : Frame} {input : Value} {word : List Reply} (reading : Reads dispatch selected depth caller input word) :
    Spec.Eval.Minimal.embeddedInstruction input.erase = true := by
  cases reading <;> simp [Value.erase,Spec.Eval.Minimal.embeddedInstruction]

theorem well_formed_reads_exact (dispatch : Spec.Eval.GroundedDispatch) (selected : Option Profile) (depth : Nat)
    (caller : Frame) (status : Status) (left right yes no : Value) (word : List Reply) :
    Reads dispatch selected depth caller (.expression status [.symbol "unify",left,right,yes,no]) word ↔
      ∃ profile frames, selected = some profile ∧ capture profile caller left right depth = some frames ∧
        word = replies yes no frames := by
  constructor
  · intro reading
    generalize input : (Value.expression status [.symbol "unify",left,right,yes,no]) = value at reading
    cases reading with
    | covered supplied compared =>
      cases input
      exact ⟨_,_,supplied,compared,rfl⟩
    | badArity wrong =>
      have same := (List.cons.inj (Value.expression.inj input).2).2
      exact (wrong (congrArg List.length same).symm).elim
  · rintro ⟨_,_,supplied,compared,rfl⟩
    exact .covered supplied compared

theorem else_requires_complete_empty {dispatch : Spec.Eval.GroundedDispatch} {selected : Option Profile} {depth : Nat}
    {caller : Frame} {status : Status} {left right yes no : Value}
    (observed : Reads dispatch selected depth caller (.expression status [.symbol "unify",left,right,yes,no])
      [.unchanged no]) : ∃ profile, selected = some profile ∧ capture profile caller left right depth = some [] := by
  obtain ⟨profile,frames,supplied,compared,offered⟩ := (well_formed_reads_exact ..).mp observed
  have empty := (replies_offer_else_only_for_empty ..).mp offered.symm
  exact ⟨profile,supplied,empty ▸ compared⟩

theorem no_profile_does_not_decide_a_match (dispatch : Spec.Eval.GroundedDispatch) (depth : Nat)
    (caller : Frame) (status : Status) (left right yes no : Value) (word : List Reply) :
    ¬Reads dispatch none depth caller (.expression status [.symbol "unify",left,right,yes,no]) word := by
  intro attempted
  obtain ⟨_,_,impossible,_⟩ := (well_formed_reads_exact ..).mp attempted
  cases impossible

inductive Returns (caller : Frame) : Reply → Value → Frame → Prop where
  | unchanged (value : Value) : Returns caller (.unchanged value) value caller
  | bound (template : Value) (frame : Frame) :
      Returns caller (.bound template frame) (RawBindingReadout.materialize (graph frame) template) frame

def finishReply (caller : Frame) : Reply → Value × Frame
  | .unchanged value => (value,caller)
  | .bound template frame => (RawBindingReadout.materialize (graph frame) template,frame)

theorem finish_reply_exact (caller : Frame) (reply : Reply) :
    Returns caller reply (finishReply caller reply).1 (finishReply caller reply).2 := by
  cases reply with
  | unchanged value => exact .unchanged value
  | bound template frame => exact .bound template frame

theorem unchanged_returns_exact (caller : Frame) (otherwise result : Value) (frame : Frame) :
    Returns caller (.unchanged otherwise) result frame ↔ result = otherwise ∧ frame = caller := by
  constructor
  · intro returned
    cases returned
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .unchanged _

theorem bound_returns_exact (caller selected frame : Frame) (template result : Value) :
    Returns caller (.bound template selected) result frame ↔
      frame = selected ∧ RawBindingReadout.Materializes (graph selected) template result := by
  constructor
  · intro returned
    cases returned
    exact ⟨rfl,(RawBindingReadout.materializes_iff ..).mpr rfl⟩
  · rintro ⟨rfl,read⟩
    rw [← (RawBindingReadout.materializes_iff ..).mp read]
    exact .bound _ _

namespace Controls

open RawBindingReconciliation (structural newlyAssigned)

private def unary (tag : String) (name : String) : Value := .expression .held [.symbol tag,.var name]
private def caller : Frame := [newlyAssigned "x" (unary "F" "y")]
private def patch : Frame := [newlyAssigned "y" (unary "G" "x")]
private def cycle : Frame := patch ++ caller
private def lhs : Value := .var "y"
private def rhs : Value := unary "G" "x"

theorem acyclic_standalone_match_can_loop_after_merge :
    evaluate structural 10 (.atoms lhs rhs) = some [patch] ∧ looping patch = false ∧
      looping caller = false ∧ evaluate structural 10 (.merge patch caller) = some [cycle] ∧
      looping cycle = true ∧ capture structural caller lhs rhs 10 = some [] := by cbv

private def hooked : GroundedValue := .custom "StandAloneMatch" "cycle"
private def forbidden : Frame := [newlyAssigned "x" (unary "F" "x")]
private def conflict : Frame := [newlyAssigned "x" (.symbol "other")]
private def missingComparison : Profile :=
  { structural with
    sameAtom := fun _ _ => none
    matchGrounded := fun token _ => if token = hooked then some [forbidden] else none }

/-- A looping standalone match must not be sent to the caller merge.
Here doing so would make a complete negative search suspend. -/
theorem standalone_loop_is_discarded_before_a_suspending_merge :
    evaluate missingComparison 10 (.atoms (.grounded hooked) (.symbol "C")) = some [forbidden] ∧
      looping forbidden = true ∧ evaluate missingComparison 10 (.merge forbidden conflict) = none ∧
      capture missingComparison conflict (.grounded hooked) (.symbol "C") 10 = some [] := by cbv

theorem cutoff_is_not_unifys_else_branch : capture structural caller lhs rhs 0 = none := by cbv

private def aliased : Frame := [⟨["x","y"],"x",none⟩]

theorem an_unvalued_alias_remains_a_class :
    capture structural [] (.var "x") (.var "y") 10 = some [aliased] ∧
      RawBindingReadout.resolve (graph aliased) ⟨[],"y"⟩ = .value (.var "x") := by cbv

#print axioms acyclic_standalone_match_can_loop_after_merge
#print axioms standalone_loop_is_discarded_before_a_suspending_merge
#print axioms cutoff_is_not_unifys_else_branch
#print axioms an_unvalued_alias_remains_a_class

end Controls

#print axioms prepared_word
#print axioms capture_exact
#print axioms capture_at_zero
#print axioms capture_stable
#print axioms ready_checks_all_eligible_merges
#print axioms survivor_passes_both_loop_checks
#print axioms replies_offer_else_only_for_empty
#print axioms arity_error_erases
#print axioms Reads.embedded
#print axioms well_formed_reads_exact
#print axioms else_requires_complete_empty
#print axioms no_profile_does_not_decide_a_match
#print axioms finish_reply_exact
#print axioms unchanged_returns_exact
#print axioms bound_returns_exact

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawUnify
