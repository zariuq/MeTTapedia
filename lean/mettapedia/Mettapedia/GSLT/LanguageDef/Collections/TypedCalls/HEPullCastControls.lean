module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullWorld
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCastChecked
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCastFinite
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullClassComparison

@[expose] public section

/-!
# Casts at reached imported type frontiers

The same call to the real imported type cursor can succeed at an earlier
round, hit a semantic limit, or exhaust with separate mismatch occurrences.
The controls distinguish those outcomes from a missing read or a comparison
that has not finished producing the chosen type's matches.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCastControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.VersionedValidation
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Spec.Eval Spec.Eval.Completed Spec.Type
open HEImportedSymbolTypes (Key Value)
open HEImportedSymbolTypes.Examples (afterOneEdit editVersion edit_is_versioning)
open HEImportedPullControls (x a b c upper source thread snapshot subtypeVisits addLocal)
open HEOrderedApplicability (Inferred)
open HEPullApplicability (Ports pullList)
open TypeReadSupply (Supply)

def site (expected : Atom) : CastSite := ⟨[], ["reserved"], .symbol "x", expected, Frame.empty⟩

def ports (request : CastSite) : Ports HEImportedPullApplicability.Cursor (List Frame) Key Value :=
  HEPullCastChecked.ports source Policy.ready request.typeScope

def castProgram (expected : Atom) (fuel : Nat) : Program Key Value (HEPullCast.PlanResult × Supply) :=
  let request := site expected
  HEPullCast.plan (ports request) request.caller request.value.erase request.expected fuel thread

def observation (visible : HEImportedSymbolTypes.Snapshot) (expected : Atom) (fuel : Nat) :=
  run visible.read (castProgram expected fuel)

def limited := snapshot b 1 [upper a b, upper b c]
def stable := snapshot b 1 [upper a b]

theorem cast_at_b_does_not_query_the_later_limit :
    let seen := observation limited b 30
    seen.answer.1 = .decided (.selected (.matched b Frame.empty [])) ∧ subtypeVisits seen = 1 := by cbv

theorem a_reached_limit_supersedes_the_prefix_mismatches :
    let seen := observation limited c 30
    seen.answer.1 = .decided (.selected (.limit (HESubtypeDemands.depthError x 1))) ∧ subtypeVisits seen = 2 := by cbv

theorem a_stable_frontier_finishes_with_ordered_mismatches :
    let seen := observation stable c 30
    seen.answer.1 = .decided (.exhausted [a, b]) ∧ subtypeVisits seen = 2 := by cbv

theorem fuel_exhaustion_does_not_publish_mismatches :
    (observation limited c 3).answer.1 = .paused := by cbv

theorem zero_semantic_limit_allows_later_subtype_rounds :
    let seen := observation (snapshot b 0 [upper a b, upper b c]) c 30
    seen.answer.1 = .decided (.selected (.matched c Frame.empty [])) ∧ subtypeVisits seen = 2 := by cbv

def firstBinding : HEPullCast.PlanResult → Option (Atom × Bindings)
  | .decided (.selected (.matched actual frame _)) => some (actual, frame.bindings)
  | _ => none

theorem casting_at_an_open_type_keeps_the_reached_binding :
    firstBinding (observation limited (.var "demand") 30).answer.1 = some (a, Bindings.empty.assign "demand" a) := by cbv

theorem a_grounded_cast_uses_completed_intrinsic_inference :
    let numeral : Entry.Value := .grounded (.int 7)
    let demand := Atom.symbol "Number"
    let request : CastSite := ⟨[], [], numeral, demand, Frame.empty⟩
    let seen := run limited.read (HEPullCast.plan (ports request) Frame.empty numeral.erase demand 20 thread)
    seen.answer.1 = .decided (.selected (.matched demand Frame.empty [])) ∧ subtypeVisits seen = 0 := by cbv

def buffer (types : List Inferred) (compare : Atom → Option (List Frame)) : Ports (List Inferred) (List Frame) Unit Unit where
  operators := fun names _ _ => .pure (none, names)
  beginTypes := fun names _ _ _ => .pure (some types, names)
  pullType := pullList
  beginMatches := fun names _ _ actual => .pure (compare actual, names)
  pullMatch := pullList

def buffered (types : List Inferred) (compare : Atom → Option (List Frame)) :=
  (run (fun _ => ()) (HEPullCast.plan (buffer types compare) Frame.empty x b 30 thread)).answer.1

theorem every_frame_at_the_first_compatible_type_is_returned :
    buffered [.type b, .type a, .type c]
      (fun actual => if actual = b then some [Frame.empty, Frame.empty] else none) =
        .decided (.selected (.matched b Frame.empty [Frame.empty])) := by cbv

theorem duplicate_bad_type_occurrences_are_not_deduplicated :
    buffered [.type a, .type a] (fun _ => some []) = .decided (.exhausted [a, a]) := by cbv

def declaredTypes : List Atom := [a, b, c]
def declaresTypes : Space := Space.ofList (declaredTypes.map fun type => .expression [.symbol ":", x, type])

def finiteProvider := buffer (declaredTypes.map .type) (HEPullClassComparison.family Policy.ready Frame.empty b)

private theorem finiteProviderLicensed : HEPullCast.Licensed (fun _ => ()) finiteProvider Policy.ready Frame.empty b := by
  apply HEPullCast.licensed_of_singleton_source Policy.ready Frame.empty b rfl
  intro actual names cursor reached checkout
  have checked := congrArg Prod.fst checkout
  change HEPullClassComparison.family Policy.ready Frame.empty b actual = some cursor at checked
  exact HEPullClassComparison.checked_family Policy.ready Frame.empty b actual cursor checked

theorem first_singleton_in_a_complete_family_is_a_source_batch :
    TypeCastBatchRel declaresTypes x b Bindings.empty [(x, Bindings.empty)]
      (matching := Policy.ready.matching.Rel) := by
  have actual : (run (fun _ => ()) (HEPullCast.plan finiteProvider Frame.empty x b 30 thread)).answer =
      (.decided (.selected (.matched b Frame.empty [])), thread) := by cbv
  have selection := (HEPullCast.plan_exact _ _ _ _ _ _ _ _).mp ⟨30, actual⟩
  obtain ⟨_, _, began, trace⟩ := HEPullCast.selection_iff_trace.mp selection
  have encoded := congrArg Prod.fst began.symm
  have declared : StorageTypesRel declaresTypes x declaredTypes := .symbolKnown (.hit (.hit (.hit .nil))) (by simp [declaredTypes])
  have placed := trace.source_batch_match rfl finiteProviderLicensed (.symbol "x") declaredTypes
    (Option.some.inj encoded) (space := declaresTypes) (lookup := rawTypeLookupRel declaresTypes) (by
      simpa only [rawTypeLookupRel, Entry.Value.erase, x] using declared)
  simpa only [HEPullCast.reports, List.map_cons, List.map_nil, rawResult, Entry.Value.erase, Frame.empty, x] using placed

theorem invalid_inference_is_skipped_but_an_unavailable_comparison_is_not :
    let invalid := Inferred.failure a (mkError x (.badType b a))
    buffered [invalid, .type b] (fun _ => some [Frame.empty]) =
      .decided (.selected (.matched b Frame.empty [])) ∧
    buffered [.type a, .type b] (fun actual => if actual = a then none else some [Frame.empty]) = .unavailable := by
  cbv

def interruptedComparison : Ports (List Inferred) Nat Unit Unit where
  operators := fun names _ _ => .pure (none, names)
  beginTypes := fun names _ _ _ => .pure (some [.type a, .type b], names)
  pullType := pullList
  beginMatches := fun names _ _ _ => .pure (some 0, names)
  pullMatch := fun names cursor =>
    if cursor = 0 then .pure (.item Frame.empty 1, names) else .pure (.unavailable, names)

theorem one_frame_without_the_end_of_its_batch_is_not_a_cast :
    (run (fun _ => ()) (HEPullCast.plan interruptedComparison Frame.empty x b 30 thread)).answer.1 =
      .unavailable := by cbv

def readsAt (visible : HEImportedSymbolTypes.Snapshot) :
    HEPullWorld.Reads Unit Supply HEImportedPullApplicability.Cursor (List Frame) Key Value where
  store := fun _ _ => visible.read
  ports := fun policy call => HEImportedPullApplicability.ports source call (HEPullClassComparison.comparison policy)
  castPorts := fun policy site => HEPullCastChecked.ports source policy site.typeScope
  cast_license := fun _ _ policy site => HEPullCastChecked.licensed source policy site.typeScope _ site.caller site.expected
  supply := id
  putSupply := fun _ names => names
  reads_supply := fun _ _ => rfl
  keeps_same_supply := fun _ => rfl
  replaces_supply := fun _ _ _ => rfl
  preserves_store := fun _ _ _ => rfl

def reads := readsAt limited

def worldAt (visible : HEImportedSymbolTypes.Snapshot) : WorldEnvironment Unit Supply where
  view := fun _ _ => Space.ofList (visible.visible.node.view visible.visible.source)
  services := ⟨fun _ => .int 0, fun _ _ _ _ _ _ _ _ => False, none, fun _ _ _ _ _ => False, none⟩
  dispatch := Controls.typedDispatch
  lookup := rawLookup

def environment := worldAt limited

private theorem cast_entry_b : HEWorldCallModes.Enters Policy.ready Frame.empty (.symbol "x") b .cast := by
  have entry : Entry.Rel .reuse .active x b .cast :=
    .cast (by simp [x, IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) (.symbol "x") (by decide) (Or.inl ⟨"x", rfl⟩)
      (by intro same; cases same)
  simpa [HEWorldCallModes.Enters, Frame.read_empty, Policy.ready, Entry.Value.erase, Entry.Value.status, x] using entry

theorem recursive_cast_carries_the_reached_supply_and_the_original_value :
    Stateful.AtomRel environment () thread [] ["reserved"] (.symbol "x") b Frame.empty
      [(.symbol "x", Frame.empty)] (observation limited b 30).answer.2
      (policy := Policy.ready) (planning := some (HEPullWorld.planner reads)) := by
  apply (HEPullWorld.recursive_cast_iff environment reads (fun _ _ _ => rfl) () Policy.ready
    [] ["reserved"] (.symbol "x") b Frame.empty thread _ _ cast_entry_b).mpr
  simp only [Frame.read_empty]
  refine ⟨.selected (.matched b Frame.empty []), _, ?_, rfl, rfl⟩
  exact (HEPullCast.plan_exact _ _ _ _ _ _ _ _).mp ⟨30, Prod.ext cast_at_b_does_not_query_the_later_limit.1 rfl⟩

def unrelatedEdit := addLocal limited (.expression [.symbol ":", .symbol "other", a])

theorem an_unrelated_declaration_edit_keeps_the_same_cast :
    let observed := observation limited b 30
    let stamp := takeStamp id (editVersion limited unrelatedEdit) (0 : Cut 1) observed.reads
    limited.read (.annotation (.localAssignment (.symbol "other"))) ≠
        unrelatedEdit.read (.annotation (.localAssignment (.symbol "other"))) ∧
    StampAgrees (editVersion limited unrelatedEdit) 1 stamp ∧
    Stateful.AtomRel (worldAt unrelatedEdit) () thread [] ["reserved"] (.symbol "x") b Frame.empty
      [(.symbol "x", Frame.empty)] observed.answer.2
      (policy := Policy.ready) (planning := some (HEPullWorld.planner (readsAt unrelatedEdit))) := by
  dsimp only
  have valid : StampAgrees (editVersion limited unrelatedEdit) 1
      (takeStamp id (editVersion limited unrelatedEdit) 0 (observation limited b 30).reads) :=
    (checkStamp_iff _ _ _).mp (by cbv)
  refine ⟨by cbv; decide, valid, ?_⟩
  exact HEPullWorld.validated_recursive_cast
    (fun time => (afterOneEdit limited unrelatedEdit time).read) id (editVersion limited unrelatedEdit)
    (edit_is_versioning limited unrelatedEdit) (by decide : (0 : Cut 1) ≤ 1)
    (worldAt unrelatedEdit) (readsAt unrelatedEdit) (fun _ _ _ => rfl) () Policy.ready (site b) (.symbol "x")
    thread 30 (.selected (.matched b Frame.empty [])) (observation limited b 30).answer.2 rfl
    (Frame.read_empty _ _) cast_entry_b (Prod.ext cast_at_b_does_not_query_the_later_limit.1 rfl) valid

theorem editing_a_consulted_subtype_invalidates_the_cast_stamp :
    let old := observation limited c 30
    checkStamp (editVersion limited stable) 1
        (takeStamp id (editVersion limited stable) (0 : Cut 1) old.reads) = false ∧
      (observation stable c 30).answer.1 = .decided (.exhausted [a, b]) := by cbv

#print axioms cast_at_b_does_not_query_the_later_limit
#print axioms a_reached_limit_supersedes_the_prefix_mismatches
#print axioms a_stable_frontier_finishes_with_ordered_mismatches
#print axioms fuel_exhaustion_does_not_publish_mismatches
#print axioms zero_semantic_limit_allows_later_subtype_rounds
#print axioms casting_at_an_open_type_keeps_the_reached_binding
#print axioms a_grounded_cast_uses_completed_intrinsic_inference
#print axioms every_frame_at_the_first_compatible_type_is_returned
#print axioms duplicate_bad_type_occurrences_are_not_deduplicated
#print axioms first_singleton_in_a_complete_family_is_a_source_batch
#print axioms invalid_inference_is_skipped_but_an_unavailable_comparison_is_not
#print axioms one_frame_without_the_end_of_its_batch_is_not_a_cast
#print axioms recursive_cast_carries_the_reached_supply_and_the_original_value
#print axioms an_unrelated_declaration_edit_keeps_the_same_cast
#print axioms editing_a_consulted_subtype_invalidates_the_cast_stamp

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullCastControls

end
