module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEReachedRawTypeCycle

/-!
# Separating controls for corresponding raw casts

The grounded caster really opens a type family; it is not a
stipulated comparison word. A cycle created by merging is not a
failed cast. A returned diagnostic finally undergoes both scope exits.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1800

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastRenamingControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Spec.Eval.Entry (Value)
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied renameTypeVars)
open Spec.Bindings.ScopeObservation (renameBindings)
open HEPullRawCast
open TypeReadSupply (Supply)

protected def p : Equiv.Perm String := Equiv.swap "requested" "requested#19"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastRenamingControls (p)
protected def number : Atom := .symbol "Number"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastRenamingControls (number)
protected def request : Request := ⟨["kept"],[],.grounded (.int 7),.var "requested",Bindings.empty⟩
protected def store := (HEImportedPullControls.snapshot Atom.atomType 0 []).read
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastRenamingControls (store)
protected def source := HEImportedPullControls.source
protected def limits : Limits := ⟨12,12⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastRenamingControls (limits)
protected def earlier : Supply := ⟨["kept","seen"],4⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastRenamingControls (earlier)
protected def later : Supply := ⟨["kept","seen"],19⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastRenamingControls (later)
def opened (request : Request) (before : Supply) :=
  (run store ((ports HELiveRangeCastRenamingControls.source limits request).beginTypes before request.before request.original.erase request.expected)).answer
private def resultRecord := Bindings.empty.assign "requested" number

private theorem reads_original :
    Read store HELiveRangeCastRenamingControls.source limits HELiveRangeCastRenamingControls.request earlier (opened HELiveRangeCastRenamingControls.request earlier).2 [(HELiveRangeCastRenamingControls.request.original,resultRecord)] := by
  apply (read_exact ..).mpr
  exact ⟨20,.selected (.matched number resultRecord []),by cbv,rfl⟩

theorem the_real_grounded_cast_replays_with_a_different_supply :
    ∃ needed final, ∀ sourceDepth, needed ≤ sourceDepth →
      Read store HELiveRangeCastRenamingControls.source ⟨limits.orderedDepth,sourceDepth⟩ (HELiveRangeCastRenamingControls.request.rename p) later final
        [(HELiveRangeCastRenamingControls.request.original,Bindings.empty.assign "requested#19" number)] := by
  let family := [HEOrderedApplicability.Inferred.type number]
  have starts : (opened HELiveRangeCastRenamingControls.request earlier).1 = some (.family family) := by cbv
  have startsOther : (opened (HELiveRangeCastRenamingControls.request.rename p) later).1 = some (.family (family.map (renameInferred p))) := by cbv
  have result : [(HELiveRangeCastRenamingControls.request.original,resultRecord)].map (renameResult p) =
      [(HELiveRangeCastRenamingControls.request.original,Bindings.empty.assign "requested#19" number)] := by cbv
  rw [← result]
  apply read_replay_at_enough_depth (familyPairs p store store HELiveRangeCastRenamingControls.source HELiveRangeCastRenamingControls.source) _ reads_original
  intro cursor reached found
  change opened HELiveRangeCastRenamingControls.request earlier = (some cursor,reached) at found
  have shape : cursor = .family family := Option.some.inj ((congrArg Prod.fst found).symm.trans starts)
  subst cursor
  exact ⟨.family (family.map (renameInferred p)),(opened (HELiveRangeCastRenamingControls.request.rename p) later).2,
    Prod.ext startsOther rfl,family,rfl,rfl⟩

theorem the_actual_opening_protects_the_requested_coordinate_without_fixing_the_counter :
    "requested" ∈ (opened HELiveRangeCastRenamingControls.request earlier).2.used ∧
      "requested#19" ∈ (opened (HELiveRangeCastRenamingControls.request.rename p) later).2.used ∧
      (opened HELiveRangeCastRenamingControls.request earlier).2.next ≠ (opened (HELiveRangeCastRenamingControls.request.rename p) later).2.next := by
  cbv
  exact ⟨.tail _ (.head _),.tail _ (.head _),trivial⟩

theorem a_covered_candidate_can_still_wait_for_raw_validation :
    matchTypesCovered HELiveRangeCastRenamingControls.request.expected number HELiveRangeCastRenamingControls.request.before limits.orderedDepth = true ∧
      HEPullRawComparison.compare HELiveRangeCastRenamingControls.request.before HELiveRangeCastRenamingControls.request.expected number limits.orderedDepth 0 = none := by
  exact ⟨by cbv,by cbv⟩

open HEReachedRawTypeCycle (firstRecord secondDomain secondType cyclic)

protected def moveCycle : Equiv.Perm String := Equiv.swap "x" "later-x"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastRenamingControls (moveCycle)

theorem a_merged_cycle_keeps_its_exact_record_without_a_finite_model :
    (∃ needed, ∀ validation, needed ≤ validation →
      (HEPullRawComparison.compare (renameBindings moveCycle firstRecord) (renameTypeVars moveCycle secondDomain)
        (renameTypeVars moveCycle secondType) 12 validation).map (·.records) = some [renameBindings moveCycle cyclic]) ∧
    ¬ ∃ model : String → Atom, TypeBindingSatisfied model (renameBindings moveCycle cyclic) := by
  refine ⟨?_,(HEReachedRawTypeCycle.consistent_freshening_preserves_the_reached_cycle moveCycle).2⟩
  obtain ⟨bound,reaches⟩ := HEReachedRawTypeCycle.ordered_raw_checker_keeps_the_cycle
  obtain ⟨word,ran,output⟩ := Option.map_eq_some_iff.mp (reaches bound le_rfl)
  obtain ⟨needed,there⟩ := HEPullRawComparison.compared_renamed_at_enough_depth moveCycle ran
  refine ⟨needed,fun depth enough => ?_⟩
  obtain ⟨other,compared,records⟩ := there depth enough
  simp only [compared,Option.map_some,records,output,List.map_singleton]

theorem validation_depth_cannot_turn_a_truncated_match_into_a_mismatch (depth : Nat) :
    HEPullRawComparison.compare (renameBindings moveCycle firstRecord) (renameTypeVars moveCycle secondDomain)
      (renameTypeVars moveCycle secondType) 0 depth = none :=
  HEPullRawComparison.renamed_truncation moveCycle (by cbv) depth

#print axioms the_real_grounded_cast_replays_with_a_different_supply
#print axioms the_actual_opening_protects_the_requested_coordinate_without_fixing_the_counter
#print axioms a_covered_candidate_can_still_wait_for_raw_validation
#print axioms a_merged_cycle_keeps_its_exact_record_without_a_finite_model
#print axioms validation_depth_cannot_turn_a_truncated_match_into_a_mismatch

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastRenamingControls

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastRenamingControls.Live

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawBodies
open HELiveRawPublicReports (RenamedAnswer)
open ScheduledAlternatives (EvalWork)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquationControls (machine entered armed frame checked rawError finalError key record presents)

protected def moveKey : Equiv.Perm String := Equiv.swap key "later-type"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastRenamingControls.Live (moveKey)

private theorem reaches_the_caller :
    EvalWork machine checked
      (.ordinary (.castReturn (entered.site.withSavedScope armed.1.scope) (rawError,record) (.range entered.site armed.1.readback)))
      [.raw (finalError,[])] checked := by
  apply (completed_range_cast_reply_iff (range := armed.1) (site := entered.site)).mpr
  refine ⟨frame,⟨[key],[]⟩,rawError,frame,presents,(RawBindingScopeExit.exit_exact ..).mpr (by cbv),?_⟩
  exact (completed_range_publication_iff (source := (rawError,frame))).mpr
    ⟨(rawError,frame),[],⟨[key],[⟨key,[]⟩]⟩,finalError,[],HERawRangeContinuation.readback_of_fixed_word (by cbv),
      rfl,(RawBindingScopeExit.exit_exact ..).mpr (by cbv),rfl,rfl⟩

theorem a_renamed_cast_occurrence_reaches_the_actual_caller :
    ∃ replies, EvalWork machine checked
      (.ordinary (.castReturn (entered.site.withSavedScope (armed.1.scope.map moveKey))
        (HEPullRawCast.renameResult moveKey (rawError,record))
        (.range entered.site (armed.1.readback.map (HERawRangeContinuation.ReturnAction.rename moveKey)))))
      replies checked ∧ List.Forall₂ (RenamedAnswer moveKey) [.raw (finalError,[])] replies :=
  (completed_range_cast_reply_related (range := armed.1) (right := entered.site) moveKey (by cbv)
    reaches_the_caller).2

#print axioms a_renamed_cast_occurrence_reaches_the_actual_caller

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastRenamingControls.Live
