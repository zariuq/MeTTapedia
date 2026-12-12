module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.DeclaredBranchGap
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.SyntacticMerge

/-!
# The same circular record at `unify`: a logical constraint, and no candidate of HE's merge

`DeclaredBranchGap` shows a circular record that is a logical merge of a row's match into the call's
record, at which the cast of a declared branch fails. Primitive `unify` merges at a second place:
its candidate (`UnifyCandidateRel`) gives the bindings of its result frame. HE's candidate is HE's
merge (`Steps.HEMergeRel`), which refuses the circular record; the logical constraint form
(`Steps.UnifyConstraintRel`), which certificates and typed renewals use, admits it. HE's interpreter
answers `(if True (let $x 1 $x) 2)` with `[1]`.

* `pattern_match`: `(P 1 2)` matches `(P $then1 $else1)` by `{then1 := 1, else1 := 2}`.
* `unify_cycle_constraint`, `unify_cycle_refused`: at the record `{t = t1}`, the circular record
  `{t := $t1, t1 := $t, then1 := 1, else1 := 2}` satisfies the logical constraint of that `unify`,
  and it is no candidate of it.
* `unify_cycle_cast_error`: at the circular record the cast of the declared `1` against `$t`
  publishes a `BadType` error, under either matching policy.
* `unify_syntactic_admitted`, `unify_syntactic_cast` (positive controls): the two records written one
  after the other are a candidate, and there the cast keeps `1`.
* `candidate_syntactic`, `unify_step_syntactic`: beside every candidate stands the candidate that
  writes the same match before HE's reading of the frame's record (`aliasConstraints`), and HE's rule
  for `unify` steps to a result frame with that record.

## Controls

* `Controls.cycle_is_not_syntactic` (negative): the circular record is not the two records written
  one after the other.
* `Controls.no_candidate_on_clash` (negative): `(P 1 2)` against `(Q $then1 $else1)` has no match, so
  no candidate of either kind.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
namespace UnifyCandidateGap

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE (Bindings)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Policy)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps (UnifyCandidateRel UnifyConstraintRel HEMergeRel)
open Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation.BindingTheory (aliasConstraints)
open Mettapedia.Languages.MeTTa.HE.Spec.Type.RuntimeRefinement (TypeBindingSatisfied)
open Mettapedia.Languages.MeTTa.HE.Spec.Match.Merge (AtomOccurs MatchRel MatchListAccRel MergeRel
  MergeConstraintsRel AddVarBindingRel equalityGroundedSemantic SemanticLoopFree ClassDepends
  semanticLoopFree_empty semanticLoopFree_single_assignment)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.MergeControls (rowMatch callFrame cycleFrame
  syntacticFrame)
open AnswerBags.Controls (sym app)

/-- `1` and `2`. -/
abbrev one : Atom := .grounded (.int 1)
abbrev two : Atom := .grounded (.int 2)

/-- `(P 1 2)` and `(P $then1 $else1)`. -/
abbrev target : Atom := app "P" [one, two]
abbrev pattern : Atom := app "P" [.var "then1", .var "else1"]

theorem rowMatch_eq : (Bindings.empty.assign "then1" one).assign "else1" two = rowMatch := by
  decide

/-- The row's match has no dependency between names: both values are numbers. -/
theorem rowMatch_loopFree : SemanticLoopFree rowMatch := by
  have noStep : ∀ source goal, ¬ ClassDepends rowMatch source goal := by
    rintro source goal ⟨key, value, dependency, member, _, occurs, _⟩
    simp only [rowMatch, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases occurs
  have noPath : ∀ source goal, ¬ Relation.TransGen (ClassDepends rowMatch) source goal := by
    intro source goal reach
    induction reach with
    | single step => exact noStep _ _ step
    | tail _ step _ => exact noStep _ _ step
  intro name
  exact noPath name name

/-- Two symbols match only when they are the same symbol. -/
theorem symbols_equal {a b : String} {m : Bindings}
    (matched : MatchRel equalityGroundedSemantic (.symbol a) (.symbol b) m) : a = b := by
  cases matched with
  | symSym => rfl

theorem pattern_match_raw : MatchRel equalityGroundedSemantic target pattern
    ((Bindings.empty.assign "then1" one).assign "else1" two) :=
  .expression
    (.cons (.symSym "P" semanticLoopFree_empty)
      (MergeRel.mk (order := []) (List.Perm.refl _) .nil)
      (.cons (.nonVarVar rfl (semanticLoopFree_single_assignment (by intro occurs; cases occurs)))
        (MergeRel.mk (order := [.value "then1" one]) (List.Perm.refl _)
          (.value (.fresh (by decide)) .nil))
        (.cons (.nonVarVar rfl (semanticLoopFree_single_assignment (by intro occurs; cases occurs)))
          (MergeRel.mk (order := [.value "else1" two]) (List.Perm.refl _)
            (.value (.fresh (by decide)) .nil))
          .nil)))
    (by rw [rowMatch_eq]; exact rowMatch_loopFree)

/-- **`(P 1 2)` matches `(P $then1 $else1)` by `{then1 := 1, else1 := 2}`.** -/
theorem pattern_match : MatchRel equalityGroundedSemantic target pattern rowMatch := by
  rw [← rowMatch_eq]
  exact pattern_match_raw

/-- **The logical constraint of `unify` admits the cycle**: at the record `{t = t1}`, the circular
record satisfies the constraint of the `unify` of `(P 1 2)` with `(P $then1 $else1)`. -/
theorem unify_cycle_constraint : UnifyConstraintRel target pattern callFrame cycleFrame :=
  ⟨rowMatch, pattern_match, DeclaredBranchGap.cycle_admitted⟩

/-- **HE's candidate refuses the cycle**: its values are bare variables. -/
theorem unify_cycle_refused : ¬ UnifyCandidateRel target pattern callFrame cycleFrame := by
  rintro ⟨_, _, merged⟩
  exact merged.nonVariable "t" "t1" (by simp [cycleFrame])

/-- **At that candidate the cast of the declared `1` against `$t` publishes a `BadType` error**,
under either matching policy (`DeclaredBranchGap.cycle_cast_error`). -/
theorem unify_cycle_cast_error (policy : Policy) :
    Mettapedia.Languages.MeTTa.HE.Spec.Type.TypeCastBatchRel
      (Mettapedia.Languages.MeTTa.HE.Space.ofList IfEveryRun.ifProgram) one (.var "t") cycleFrame
      [(Mettapedia.Languages.MeTTa.HE.mkError one (.badType (.var "t") (sym "Number")), cycleFrame)]
      (lookup := Mettapedia.Languages.MeTTa.HE.Spec.Type.rawTypeLookupRel
        (Mettapedia.Languages.MeTTa.HE.Space.ofList IfEveryRun.ifProgram))
      (matching := policy.matching.Rel) :=
  DeclaredBranchGap.cycle_cast_error policy

/-- **Positive control**: the match and `{t = t1}` written one after the other are a candidate. -/
theorem unify_syntactic_admitted :
    UnifyCandidateRel target pattern callFrame (SyntacticMerge.merge rowMatch callFrame) :=
  ⟨rowMatch, pattern_match, Mettapedia.Languages.MeTTa.HE.Spec.Eval.Steps.MergeControls.syntactic_admitted⟩

/-- **Positive control**: at the syntactic candidate the cast of `1` against `$t` keeps `1`. -/
theorem unify_syntactic_cast : ∃ out,
    Mettapedia.Languages.MeTTa.HE.Spec.Type.TypeCastBatchRel
      (Mettapedia.Languages.MeTTa.HE.Space.ofList IfEveryRun.ifProgram) one (.var "t")
      (SyntacticMerge.merge rowMatch callFrame) [(one, out)]
      (lookup := Mettapedia.Languages.MeTTa.HE.Spec.Type.rawTypeLookupRel
        (Mettapedia.Languages.MeTTa.HE.Space.ofList IfEveryRun.ifProgram)) :=
  DeclaredBranchGap.syntactic_cast_succeeds

/-! ## The rule for `unify` with the syntactic record -/

section Rule

open Mettapedia.Languages.MeTTa.HE (Space)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Result CastLookup Frame)
open Mettapedia.Languages.MeTTa.HE.RecursiveMachine.Contextual (LocalStepWith)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Control Continuation)
open ServiceFootprints EntryToQuery AnswerBags EveryRun

/-- **Beside every candidate of `unify` stands the candidate that writes the same match before HE's
reading of the incoming record.** -/
theorem candidate_syntactic {left right : Atom} {incoming output : Bindings}
    (candidate : UnifyCandidateRel left right incoming output) :
    ∃ matched, MatchRel equalityGroundedSemantic left right matched ∧
      UnifyCandidateRel left right incoming (SyntacticMerge.merge matched (aliasConstraints incoming)) := by
  obtain ⟨matched, matching, merged⟩ := candidate
  obtain ⟨v, matchedModel, incomingModel⟩ := merged.common_model
  have readModel : TypeBindingSatisfied v (aliasConstraints incoming) :=
    (Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation.BindingTheory.aliasConstraints_models
      incoming v).mpr incomingModel
  have appended := HEMergeRel.append_of_common_model
    (Mettapedia.Languages.MeTTa.HE.Spec.Match.ModelTheory.specMatch_assignmentsNonVariable matching)
    (HEMergeRel.alias_nonVariable incoming) ⟨v, matchedModel, readModel⟩
  exact ⟨matched, matching, matched, matching,
    (HEMergeRel.congr_inputs (Mettapedia.Languages.MeTTa.HE.BindingSourceAgreement.refl matched)
      (HEMergeRel.alias_agreement incoming)).mp appended⟩

/-- **HE's rule for `unify` steps to the record that writes the match before HE's reading of the
frame's record**, wherever it has a candidate. -/
theorem unify_step_syntactic {dispatch : GroundedDispatch} {lookup : CastLookup} {policy : Policy}
    {space : Space} {live : List Atom} {scope : List String} {caller : Option Atom}
    {readiness : Entry.Status} {left right yes no : Entry.Value} {activation : Frame}
    {stack : List Continuation} {emitted : List Result} {output : Bindings}
    (candidate : UnifyCandidateRel left.erase right.erase activation.bindings output) :
    ∃ (matched : Bindings) (frame : Frame),
      MatchRel equalityGroundedSemantic left.erase right.erase matched ∧
      frame.bindings = SyntacticMerge.merge matched (aliasConstraints activation.bindings) ∧
      HEStep dispatch lookup policy
        ⟨space, .work (.minimal live scope caller
          (.expression readiness [.symbol "unify", left, right, yes, no]) activation), stack,
          emitted⟩
        ⟨space, .returning [(frame.read policy yes, frame)], stack, emitted⟩ := by
  obtain ⟨matched, matching, syntactic⟩ := candidate_syntactic candidate
  obtain ⟨after, unified, certificate⟩ := Entry.Value.UnifyRel.of_source_candidate
    (policy := policy.rebuilding) activation.certified syntactic
  exact ⟨matched, ⟨_, after, certificate⟩, matching, rfl,
    .internal (.minimalUnifyYes (output := ⟨_, after, certificate⟩) syntactic unified)⟩

end Rule

namespace Controls

/-- **Negative control**: the circular record is not the two records written one after the other. -/
theorem cycle_is_not_syntactic : cycleFrame ≠ SyntacticMerge.merge rowMatch callFrame := by
  decide

/-- **Negative control**: against a pattern with another head there is no match, so no candidate of
either kind. -/
theorem no_candidate_on_clash (incoming output : Bindings) :
    ¬ UnifyCandidateRel target (app "Q" [.var "then1", .var "else1"]) incoming output := by
  rintro ⟨matched, matching, _⟩
  cases matching with
  | expression items _ =>
      cases items with
      | cons head _ _ => exact absurd (symbols_equal head) (by decide)

end Controls

#print axioms pattern_match
#print axioms unify_cycle_constraint
#print axioms unify_cycle_refused
#print axioms unify_cycle_cast_error
#print axioms unify_syntactic_admitted
#print axioms unify_syntactic_cast
#print axioms candidate_syntactic
#print axioms unify_step_syntactic
#print axioms Controls.cycle_is_not_syntactic
#print axioms Controls.no_candidate_on_clash

end UnifyCandidateGap

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep