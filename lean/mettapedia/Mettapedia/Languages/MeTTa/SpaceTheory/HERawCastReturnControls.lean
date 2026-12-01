import Mettapedia.Languages.MeTTa.SpaceTheory.HERawTypedPreparation
import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedRawTypeReturnOnTransform
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# Raw cast returns in the imported type view

An operand can succeed before a later subtype limit, reach that limit, or
exhaust with repeated diagnostics. The framed return carries each of those
occurrences with its actual scope exit. A cutoff cannot enter that return.
-/

set_option autoImplicit false
set_option maxRecDepth 1800
set_option maxHeartbeats 1500000

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawCastReturnControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HEImportedPullControls (a b c f x upper signature snapshot source thread addLocal subtypeVisits)
open HEReachedRawTypeCycle (unary pair secondType secondDomain decl cyclic reached_cycle_is_not_a_type_rejection)
open HEPullApplicability (Ports pullList)
open Spec.Eval (IsEmptyOrErrorRel IsErrorRel)
open Spec.Eval.Entry (Rel Value)
open Spec.Eval.Completed (Policy scopedLookup Frame Result)
open Spec.Type (TypeMatchRel)
open Spec.Type.Presentation (TypeSubst)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Bindings.ScopeObservation (renameBindings)
open RecursiveTasks.Contextual (Continuation Control)
open HERawTypedPreparation

private def request (expected : Atom) : ReturnTo :=
  let site : Site := ⟨[], ["outside"], .active, .ofAtom f, [.ofAtom x], Atom.undefinedType⟩
  .operand ⟨site, signature expected⟩ (.ofAtom f) [] ⟨.ofAtom x, .ofAtom expected⟩ []

private def bounds : HEPullRawCast.Limits := ⟨16, 20⟩
private def limited := snapshot c 1 [upper a b, upper b c]
private def stable := snapshot c 1 [upper a b]
private def doubled := addLocal (snapshot c 1 []) (decl "x" a)

private def observation (visible : HEImportedSymbolTypes.Snapshot) (expected : Atom) (fuel : Nat)
    (budget : HEPullRawCast.Limits := bounds) :=
  run visible.read (HEPullRawCast.plan source budget ((request expected).request Bindings.empty) fuel thread)

theorem early_compatibility_does_not_read_the_later_limit :
    let seen := observation limited b 40
    seen.answer.1 = .decided (.selected (.matched b Bindings.empty [])) ∧ subtypeVisits seen = 1 := by cbv

theorem a_reached_limit_replaces_the_raw_mismatch_prefix :
    let seen := observation limited c 40
    seen.answer.1 = .decided (.selected (.limit (HESubtypeDemands.depthError x 1))) ∧ subtypeVisits seen = 2 := by cbv

theorem a_stable_frontier_keeps_mismatch_order :
    (observation stable c 40).answer.1 = .decided (.exhausted [a,b]) := by cbv

theorem a_cutoff_is_not_a_raw_mismatch :
    (observation stable c 40 ⟨0,20⟩).answer.1 = .unavailable ∧
      (observation stable c 1).answer.1 = .paused := by cbv

private def cyclicSeed : Bindings :=
  (Bindings.empty.assign "x" (unary "F" (.var "u"))).addEquality "y" "u"
private def cyclicWorld := addLocal (snapshot c 1 []) (decl "datum" secondType)
private def cyclicRequest : HEPullRawCast.Request := ⟨["outside"], [], .symbol "datum", secondDomain, cyclicSeed⟩
private def freshType := pair (unary "G" (.var "v#4")) (.var "v#4")
private def freshCycle := (cyclicSeed.assign "y" (unary "G" (.var "v#4"))).addEquality "x" "v#4"

private theorem raw_renewal_with_the_fresh_name : TypeMatchRel secondDomain freshType cyclicSeed freshCycle := by
  obtain ⟨before, _, original, legal, _⟩ := reached_cycle_is_not_a_type_rejection
  rw [original] at legal
  let names := Equiv.swap "v" "v#4"
  have left : renameTypeVars names secondDomain = secondDomain := by
    simp [names, secondDomain, pair, Equiv.swap_apply_def]
  have right : renameTypeVars names secondType = freshType := by
    simp [names, secondType, freshType, pair, unary]
  have old : renameBindings names cyclicSeed = cyclicSeed := by
    let shape : Bindings := ⟨[("x", unary "F" (.var "u"))], [("y", "u")]⟩
    change renameBindings names shape = shape
    simp [names, renameBindings, shape, unary, Equiv.swap_apply_def]
  have new : renameBindings names cyclic = freshCycle := by
    change renameBindings names ⟨[("x", unary "F" (.var "u")), ("y", unary "G" (.var "v"))],
      [("y", "u"), ("x", "v")]⟩ = ⟨[("x", unary "F" (.var "u")), ("y", unary "G" (.var "v#4"))],
      [("y", "u"), ("x", "v#4")]⟩
    simp [names, renameBindings, unary, Equiv.swap_apply_def]
  have same := TypeMatchRel.rename names (show TypeMatchRel secondDomain secondType cyclicSeed cyclic from legal)
  rwa [left, right, old, new] at same

private def acceptsCycle : HEPullCast.PlanResult Bindings → Bool
  | .decided (.selected (.matched _ record [])) => record.hasLoop
  | _ => false

/-- The declaration read freshens the schematic type. The checked raw
merge still admits the cyclic occurrence. -/
theorem the_imported_cast_can_return_a_raw_cycle :
    ∃ lower, ∀ depth, lower ≤ depth → ∃ fuel,
      acceptsCycle (run cyclicWorld.read (HEPullRawCast.plan source ⟨12,depth⟩ cyclicRequest fuel thread)).answer.1 = true := by
  have ordered : matchTypes secondDomain freshType cyclicSeed 12 = [freshCycle] := by decide +kernel
  have verified : matchTypesCovered secondDomain freshType cyclicSeed 12 = true := by decide +kernel
  have evidence : HEPullRawComparison.Evidence cyclicSeed secondDomain freshType [freshCycle] :=
    ⟨fun _ present => (List.mem_singleton.mp present).symm ▸ raw_renewal_with_the_fresh_name,
      fun empty => by cases empty⟩
  obtain ⟨lower, enough⟩ := HEPullRawComparison.eventually verified (ordered.symm ▸ evidence)
  refine ⟨lower, fun depth ready => ?_⟩
  obtain ⟨checked, compared, word⟩ := enough depth ready
  let ports := HEPullRawCast.ports source ⟨12,depth⟩ cyclicRequest
  have firstRead : ∃ opened resumed later reached,
      (run cyclicWorld.read (ports.beginTypes thread cyclicSeed cyclicRequest.original.erase secondDomain)).answer = (some opened, resumed) ∧
      (run cyclicWorld.read (ports.pullType resumed opened)).answer = (.item (.type freshType) later, reached) := by
    refine ⟨?opened, ?resumed, ?later, ?reached, ?began, ?item⟩
    case began =>
      cbv
      rfl
    case item =>
      cbv
      rfl
  obtain ⟨opened,resumed,later,reached,began,item⟩ := firstRead
  have comparison := (HEPullRawCast.comparison_exact cyclicWorld.read source ⟨12,depth⟩ cyclicRequest
    freshType reached reached [freshCycle]).mpr ⟨rfl, checked, compared, word.trans ordered⟩
  have traced : HEPullCast.CastTrace cyclicWorld.read ports cyclicSeed cyclicRequest.original.erase secondDomain thread
      (.selected (.matched freshType freshCycle [])) reached :=
    ⟨opened,resumed,began,.selects item comparison⟩
  obtain ⟨fuel, ran⟩ := (HEPullCast.plan_exact cyclicWorld.read ports cyclicSeed cyclicRequest.original.erase
    secondDomain thread reached _).mpr traced.selection
  refine ⟨fuel, ?_⟩
  unfold HEPullRawCast.plan
  change acceptsCycle (run cyclicWorld.read (HEPullCast.plan ports cyclicSeed cyclicRequest.original.erase
    secondDomain fuel thread)).answer.1 = true
  rw [ran]
  change freshCycle.hasLoop = true
  decide +kernel

private def repeatedMatches : Ports (List HEOrderedApplicability.Inferred) (List Bindings) Unit Unit Bindings where
  operators := fun names _ _ => .pure (none, names)
  beginTypes := fun names _ _ _ => .pure (some [.type a, .type b], names)
  pullType := pullList
  beginMatches := fun names before _ actual => .pure (some (if actual = a then [before,before] else [before]), names)
  pullMatch := pullList

/-- The carrier interface can distinguish equal matching occurrences. The
present structural comparator's singleton theorem does not constrain it. -/
theorem the_scheduler_keeps_the_whole_chosen_match_word :
    (run (fun _ => ()) (HEPullCast.plan repeatedMatches Bindings.empty x b 40 thread)).answer.1 =
      .decided (.selected (.matched a Bindings.empty [Bindings.empty])) := by cbv

private def service : CastReads Unit := ⟨TypeSubst, source, bounds, fun _ => doubled.read,none⟩
private def target := request c
private def diagnostic : Value := .ofAtom (mkError x (.badType c a))
private def returned : Returned := target.deliver diagnostic []
private def reached := (observation doubled c 40).answer.2

private theorem duplicate_read : service.Read () target Bindings.empty thread reached
    [(diagnostic, Bindings.empty), (diagnostic, Bindings.empty)] := by
  apply (HEPullRawCast.read_exact _ _ _ _ _ _ _).mpr
  refine ⟨40, .exhausted [a,a], ?_, ?_⟩ <;> cbv

private theorem entered : Rel Policy.ready.reentry (target.request Bindings.empty).original.status
    (target.request Bindings.empty).original.erase (target.request Bindings.empty).expected .cast := by
  simp only [target, request, ReturnTo.request, x, c, Value.ofAtom, Value.status, Value.erase, Policy.ready]
  refine .cast (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) (.symbol "x") (by decide)
    (.inl ⟨"x",rfl⟩) ?_
  intro impossible
  cases impossible

private theorem live_exit : target.Exits (diagnostic, Bindings.empty) returned := by
  refine ⟨[], ⟨[], []⟩, diagnostic, [], ⟨by decide, ?_, fun _ => rfl⟩, ?_, rfl⟩
  · intro _ absent
    cases absent
  · apply (RawBindingScopeExit.exit_exact ..).mpr
    cbv

private def localSpace := doubled.visible.node.toSpace doubled.visible.source
private def env := HEReachedRawTypeReturnOnTransform.environment
private def ordinary := heWorldMachine env.view env.services env.dispatch env.lookup Policy.ready localSpace env.arguments
private def machine := FramedPreparation.machine ordinary (Move (fun _ => localSpace) scopedLookup .ready (some service))
private def stack : List Continuation := [.publish (Atom.expression [f,x])]
private def history : List Result := [(.symbol "earlier", Frame.empty)]
private def atWork (work : Work) : Config Unit (Work ⊕ Control Space) Continuation Result := configuration () stack history work
private def initial := atWork (.readCast target Bindings.empty thread)
private def finish := atWork (.afterReturns target reached [returned,returned])

theorem the_framed_return_preserves_both_occurrences :
    Relation.ReflTransGen machine.Step initial finish ∧ returned.stopped = true :=
  ⟨ordered_cast_returns stack history entered duplicate_read (.cons live_exit (.cons live_exit .nil)), by cbv⟩

theorem dropping_an_equal_diagnostic_cannot_reach_the_caller :
    ¬Relation.ReflTransGen machine.Step initial (atWork (.afterReturns target reached [returned])) := by
  intro path
  obtain ⟨word, read, exits⟩ := source_of_ordered_cast_returns (ordinary := ordinary)
    (view := fun _ => localSpace) (provider := scopedLookup) (policy := .ready) (service := service) path
  have same := (HEPullRawCast.read_unique duplicate_read read).1
  have length := same ▸ exits.length_eq
  simp at length

theorem the_framed_return_fires_without_an_answer_tick :
    ∃ (first last : Fired machine) (path : Quiver.Path first last),
      Represents first initial ∧ Represents last finish ∧ observePath (publication machine) path = [] := by
  have localOrdinary : ordinary.Local := he_world_local localSpace env.arguments
  obtain ⟨first, initialRep⟩ := exists_represents initial
  obtain ⟨_, word, traced⟩ := machine.path_has_answerTrace the_framed_return_preserves_both_occurrences.1
  obtain ⟨last, path, finalRep, _, emitted⟩ := answerTrace_fires (FramedPreparation.local_of_local ordinary _ localOrdinary)
    initialRep traced
  have unaltered : history = history ++ word := FramedMachine.answerTrace_emitted traced
  have empty : word = [] := by simpa using congrArg List.length unaltered
  exact ⟨first,last,path,initialRep,finalRep,emitted.trans empty⟩

#print axioms early_compatibility_does_not_read_the_later_limit
#print axioms a_reached_limit_replaces_the_raw_mismatch_prefix
#print axioms a_stable_frontier_keeps_mismatch_order
#print axioms a_cutoff_is_not_a_raw_mismatch
#print axioms the_imported_cast_can_return_a_raw_cycle
#print axioms the_scheduler_keeps_the_whole_chosen_match_word
#print axioms the_framed_return_preserves_both_occurrences
#print axioms dropping_an_equal_diagnostic_cannot_reach_the_caller
#print axioms the_framed_return_fires_without_an_answer_tick

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawCastReturnControls
