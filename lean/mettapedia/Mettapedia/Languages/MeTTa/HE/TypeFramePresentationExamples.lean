import Mettapedia.Languages.MeTTa.HE.TypeFramePresentation
import Mettapedia.Languages.MeTTa.HE.RecursiveMachine
import Mettapedia.Languages.MeTTa.HE.CheckedTypeChoices
import Mettapedia.Languages.MeTTa.HE.CheckedCastChoices
import Mettapedia.Languages.MeTTa.HE.CheckedTypeReplay

/-! A raw type comparison can distinguish certified presentations of the
same logical activation. The self-assignment repeats the conflict instead
of deriving the new assignment; the equality edge admits it immediately. -/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.TypeFramePresentation.Examples

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Completed Spec.Type
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied applyTypeValuation)
open Spec.Type.Presentation.BindingTheory (ReadoutCertificate)
open Spec.Type.Presentation.Theory (TypeSubstSatisfied)
open Spec.Match.Merge
open Spec.Bindings.ScopeObservation (specBindingVars)
open Spec.Eval.Steps (UnifyCandidateRel)
open RecursiveMachine.Contextual (LocalStepWith)
open RecursiveTasks.Contextual (Task)
open FramePresentation (Agrees)

private def selfAssignment : Bindings := ⟨[("x", .var "x")], []⟩
private def selfEquality : Bindings := ⟨[], [("x", "x")]⟩
private def request : Bindings := Bindings.empty.assign "x" (.symbol "Wanted")

def assignmentFrame : Frame := ⟨selfAssignment, [], ReadoutCertificate.of_normal_theory Frame.empty.certified.normal
  (fun _ => by simp [TypeSubstSatisfied, TypeBindingSatisfied, selfAssignment, applyTypeValuation,
    Spec.Eval.Entry.Value.eraseEnvironment])⟩

private theorem canonicalAlias : BindingSourceAgreement selfAssignment selfEquality := by
  constructor
  · intro valuation; simp [selfAssignment, selfEquality, TypeBindingSatisfied, applyTypeValuation]
  · intro name; simp [selfAssignment, selfEquality, specBindingVars, Spec.Type.Presentation.TypeSubst.typeVars]

def equalityFrame : Frame := assignmentFrame.represent selfEquality canonicalAlias

theorem presentations_agree : Agrees assignmentFrame equalityFrame := ⟨rfl, canonicalAlias⟩

private theorem valueFound : selfAssignment.classValues "x" = [.var "x"] := by decide +kernel
private theorem requestConstraints : constraints request = [.value "x" (.symbol "Wanted")] := by decide +kernel

theorem raw_assignment_has_no_comparison (output : Bindings) :
    ¬TypeMatchRel (.var "x") (.symbol "Wanted") assignmentFrame.bindings output :=
  CheckedTypeComparison.self_value_mismatch (by decide) rfl valueFound output

theorem raw_equality_has_a_comparison :
    ∃ output, TypeMatchingPolicy.Rel .finite (.var "x") (.symbol "Wanted") equalityFrame.bindings output := by
  have empty : selfEquality.classValues "x" = [] := by decide +kernel
  refine ⟨selfEquality.assign "x" (.symbol "Wanted"), ⟨?_, ?_⟩⟩
  · apply TypeMatchRel.structural (by decide) (by decide) (by decide) (by decide)
      (MatchRel.varNonVar (varName := "x") (value := .symbol "Wanted") rfl
        (semanticLoopFree_single_assignment (by intro appears; cases appears)))
    refine .mk (order := [.value "x" (.symbol "Wanted")]) ?_ (.value (.fresh empty) .nil)
    change [.value "x" (.symbol "Wanted")].Perm (constraints request)
    rw [requestConstraints]
  · exact ⟨fun _ => .symbol "Wanted", by simp [selfEquality, Bindings.assign, Bindings.isBound,
      Bindings.lookup, TypeBindingSatisfied, applyTypeValuation]⟩

theorem raw_type_comparison_is_not_a_frame_quotient :
    Agrees assignmentFrame equalityFrame ∧
    (∀ out, ¬TypeMatchingPolicy.Rel .raw (.var "x") (.symbol "Wanted") assignmentFrame.bindings out) ∧
    (∃ out, TypeMatchingPolicy.Rel .raw (.var "x") (.symbol "Wanted") equalityFrame.bindings out) := by
  obtain ⟨out, modelled⟩ := raw_equality_has_a_comparison
  exact ⟨presentations_agree, raw_assignment_has_no_comparison, out, modelled.1⟩

theorem type_check_distinguishes_presentations :
    TypeCheckRel .unmarked (.var "x") assignmentFrame (.symbol "Wanted") (.inl (.symbol "Wanted")) ∧
      ∃ reached, TypeCheckRel .unmarked (.var "x") equalityFrame (.symbol "Wanted") (.inr reached) := by
  obtain ⟨_, raw, model⟩ := raw_equality_has_a_comparison
  obtain ⟨frame, _, accepted⟩ := Frame.TypeRenewRel.of_modelled_match (policy := .unmarked) equalityFrame raw model
  exact ⟨.rejected raw_assignment_has_no_comparison, frame, .accepted accepted⟩

private def repeatedMerge : RawMatchingSearch.Request := .merge assignmentFrame.bindings request

#guard (RawMatchingSearch.check 16 repeatedMerge).isNone
#guard (RawMatchingSearch.checkClosure 0 repeatedMerge).isNone
#guard (RawMatchingSearch.checkClosure 16 repeatedMerge).map (fun reply => reply.values.length) == some 0

private def checkedRecords (frame : Frame) : Option (List (Sum Atom Bindings)) :=
  (CheckedTypeChoices.check .unmarked frame (.var "x") (.symbol "Wanted") 16 32).map fun checks =>
    checks.values.map (Sum.map id Frame.bindings)

#guard checkedRecords assignmentFrame == some [.inl (.symbol "Wanted")]
#guard checkedRecords equalityFrame == some [.inr (selfEquality.assign "x" (.symbol "Wanted"))]

-- Reconciling these class values asks to add the same edge again. The raw
-- record grows; the matching key keeps the ordered values and revisits its seat.
private def growingRecord : Bindings := ⟨[("x", .var "x"), ("y", .var "y")], []⟩
private def equalityCycle : RawMatchingSearch.Request := .equate growingRecord "x" "y"

#guard (RawMatchingSearch.complete 16 equalityCycle).isNone
#guard (RawMatchingKeySearch.check 0 equalityCycle).isNone
#guard (RawMatchingKeySearch.check 16 equalityCycle).map (fun found => found.values.length) == some 0

private def growingFrame : Frame := ⟨growingRecord, [], ReadoutCertificate.of_normal_theory Frame.empty.certified.normal
  (fun _ => by
    simp [growingRecord, TypeSubstSatisfied, TypeBindingSatisfied, Spec.Eval.Entry.Value.eraseEnvironment]
    intro _ _ member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [applyTypeValuation])⟩

private def beforeAType : Option (List (Sum Atom Bindings)) :=
  (CheckedTypeChoices.check .unmarked growingFrame (.var "x") (.var "y") 16 32).map (fun checked =>
    checked.values.map (Sum.map id Frame.bindings))

#guard beforeAType == some [.inl (.var "y")]

private def cyclePrefix (depth : Nat) (types : List Atom) : Bool :=
  (CheckedCastChoices.rejectPrefix .unmarked growingFrame (.var "x") depth types).isSome

#guard !cyclePrefix 0 [.var "y"]
#guard cyclePrefix 16 [.var "y"]
#guard !cyclePrefix 16 [.var "y", Atom.undefinedType]

private def inferredBatch (choices : List (Option Bindings)) : Option (List (Sum Atom Bindings)) :=
  (CheckedTypeReplay.inferred .unmarked growingFrame (.var "x") [.var "y", Atom.undefinedType] 16 32 choices).map
    (fun checked => checked.val.map (Sum.map id Frame.bindings))

#guard inferredBatch [none, some growingRecord] == some [.inl (.var "y"), .inr growingRecord]
#guard (inferredBatch [none, none]).isNone
#guard (inferredBatch [none]).isNone

-- The same viable-search representation is not a legal exact positive.
private def exactRepeatedChoice : Option Bool := do
  let one := Bindings.empty.addEquality "x" "y"
  let entered ← CheckedTypeChoices.select .unmarked Frame.empty (.var "x") (.var "y") 24 32 one
  let duplicate := one.addEquality "x" "y"
  let kept ← CheckedTypeChoices.select .unmarked entered.val (.var "x") (.var "y") 24 32 duplicate
  return kept.val.bindings == duplicate && RawBindingKey.key kept.val.bindings == one &&
    (CheckedTypeChoices.select .unmarked entered.val (.var "x") (.var "y") 24 32 one).isNone

#guard exactRepeatedChoice == some true

private def repeatedReturnBatch : Option Bool := do
  let one := Bindings.empty.addEquality "x" "y"
  let entered ← CheckedTypeChoices.select .unmarked Frame.empty (.var "x") (.var "y") 16 32 one
  let exactRecord := one.addEquality "x" "y"
  let picked ← CheckedTypeReplay.returned .unmarked (.var "x") (.var "y") [entered.val, entered.val] 16 32
    [some exactRecord, some exactRecord]
  return (picked.val.map (Sum.map id Frame.bindings)) == [.inr exactRecord, .inr exactRecord]

#guard repeatedReturnBatch == some true

private def reflexive : Task := .minimal [] [] none (.expression .active
  [.symbol "unify", .var "x", .var "x", .var "x", .symbol "should-not-run"]) Frame.empty

private theorem reflexive_outputs (admission : ArgumentService) (space : Space) (dispatch : Spec.Eval.GroundedDispatch)
    (lookup : CastLookup) (policy : Policy) (frame : Frame) (bindings : BindingSourceAgreement frame.bindings selfEquality)
    (neutral : frame.environment = []) : LocalStepWith admission space dispatch lookup policy (.work reflexive, [])
      (.returning [(.var "x", frame)], []) := by
  have matched : MatchRel equalityGroundedSemantic (.var "x") (.var "x") selfEquality :=
    .varVar "x" "x" (semanticLoopFree_of_assignments_nil rfl)
  have candidate : UnifyCandidateRel (Spec.Eval.Entry.Value.var "x").erase (Spec.Eval.Entry.Value.var "x").erase
      Frame.empty.bindings frame.bindings := by
    refine ⟨selfEquality, ?_, ⟨?_, frame.certified.satisfiable⟩⟩
    · simpa only [Spec.Eval.Entry.Value.erase] using matched
    · simpa only [Frame.empty, Bindings.empty, List.append_nil] using bindings
  have annotation : Spec.Eval.Entry.Value.UnifyRel policy.rebuilding Frame.empty.environment (.var "x") (.var "x")
      frame.environment := by
    rw [neutral]
    exact .ordinary (.identical rfl)
  have ordinary := LocalStepWith.minimalUnifyYes (admission := admission) (space := space) (dispatch := dispatch)
    (lookup := lookup) (policy := policy) (live := []) (scope := []) (caller := none) (readiness := .active)
    (yes := .var "x") (no := .symbol "should-not-run") (stack := []) candidate annotation
  have unchanged : frame.read policy (.var "x") = .var "x" := by
    simp only [Frame.read, neutral, Spec.Eval.Entry.Value.substitute, Spec.Eval.Entry.Value.resolve,
      List.lookup_nil, Option.getD_none]
  rw [unchanged] at ordinary
  exact ordinary

/-- This distinction is not confined to arbitrary fabricated inputs. The
same source instruction from the empty activation can return either
presentation. A whole-language proof must account for both. -/
theorem both_presentations_follow_reflexive_unify (admission : ArgumentService) (space : Space)
    (dispatch : Spec.Eval.GroundedDispatch) (lookup : CastLookup) (policy : Policy) :
    LocalStepWith admission space dispatch lookup policy (.work reflexive, []) (.returning [(.var "x", assignmentFrame)], []) ∧
    LocalStepWith admission space dispatch lookup policy (.work reflexive, []) (.returning [(.var "x", equalityFrame)], []) :=
  ⟨reflexive_outputs admission space dispatch lookup policy assignmentFrame canonicalAlias rfl,
    reflexive_outputs admission space dispatch lookup policy equalityFrame (.refl _) rfl⟩

private def repeated (n : Nat) : Bindings := ⟨[], List.replicate (n + 1) ("x", "x")⟩

private theorem repeated_agrees (n : Nat) : BindingSourceAgreement selfEquality (repeated n) := by
  constructor
  · intro valuation
    have base : TypeBindingSatisfied valuation selfEquality := by simp [selfEquality, TypeBindingSatisfied]
    have many : TypeBindingSatisfied valuation (repeated n) := by
      constructor
      · simp [repeated]
      · intro left right found
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.eq_of_mem_replicate found)
        rfl
    exact ⟨fun _ => many, fun _ => base⟩
  · intro name
    simp [selfEquality, repeated, specBindingVars, List.mem_flatMap, List.mem_replicate]

def repeatedFrame (n : Nat) : Frame := equalityFrame.represent (repeated n) (repeated_agrees n)

theorem repeated_presentations_are_reached (admission : ArgumentService) (space : Space)
    (dispatch : Spec.Eval.GroundedDispatch) (lookup : CastLookup) (policy : Policy) (n : Nat) :
    LocalStepWith admission space dispatch lookup policy (.work reflexive, [])
      (.returning [(.var "x", repeatedFrame n)], []) :=
  reflexive_outputs admission space dispatch lookup policy (repeatedFrame n) (repeated_agrees n).symm rfl

/-- A fixed finite list cannot cover all *exact records*, even allowing
renaming. This is not a lower bound on the number of observable answers:
it is a reason to check a requested finite record on demand. -/
theorem fixed_exact_catalogue_misses (allowed : List Frame) :
    ∃ n, ∀ names : Equiv.Perm String, (repeatedFrame n).rename names ∉ allowed := by
  have caps : ∃ cap : Nat, ∀ frame ∈ allowed, frame.bindings.equalities.length ≤ cap := by
    induction allowed with
    | nil => exact ⟨0, by simp⟩
    | cons first rest ih =>
      obtain ⟨upper, bound⟩ := ih
      refine ⟨max first.bindings.equalities.length upper, ?_⟩
      intro frame located
      rcases List.mem_cons.mp located with rfl | later
      · exact Nat.le_max_left _ _
      · exact (bound frame later).trans (Nat.le_max_right _ _)
  obtain ⟨cap, bound⟩ := caps
  refine ⟨cap, fun names impossible => ?_⟩
  have count := bound _ impossible
  have length : ((repeatedFrame cap).rename names).bindings.equalities.length = cap + 1 := by
    simp [Frame.rename, Spec.Bindings.ScopeObservation.renameBindings, repeatedFrame, repeated]
  rw [length] at count
  exact Nat.not_succ_le_self cap count

end Mettapedia.Languages.MeTTa.HE.TypeFramePresentation.Examples
