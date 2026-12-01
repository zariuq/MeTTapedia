import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HERawInferenceFamilies
import Mettapedia.Languages.MeTTa.HE.RawTypeQueryRenaming
import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReadReuse

/-!
# The ordered grounding-space query serves live HE types

An open declaration types a compound operator. A blocked subtype inquiry
does not invalidate an earlier witness, but prevents a completed type
family or a cast that would have to reach it.
-/

set_option autoImplicit false
set_option maxRecDepth 2600
set_option maxHeartbeats 3600000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawIndexedTypeControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Machines.ReadOnlyQuery (Program run run_eq_of_agrees)
open Mettapedia.Machines.VersionedValidation (IsVersioning RetainedDecision resolve use record use_recomputed_iff)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (SelectedTypePolicy)
open Spec.Eval.Completed (scopedLookup)
open Spec.Eval.Entry (Value)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawTypedPreparation (CastReads Presents)
open TypeReadSupply (Supply)

private def keys : IndexedSpaceEdits.Capabilities :=
  ⟨fun _ => .localEquality,fun left right => some (left.erase == right.erase),fun left right => left.erase == right.erase⟩

private def space (atoms : List Atom) : OrderedSpaceReads.Reader :=
  let index := IndexedSpaceEdits.replay keys (atoms.map (IndexedSpaceEdits.Edit.add ∘ Value.ofAtom)) .empty
  fun profile depth demand => index.bind fun reached =>
    OrderedSpaceReads.editedReader keys reached RawBindingNarrowing.supportOrder profile depth demand

private def profile := RawBindingReconciliation.structural
private def names : Supply := ⟨[],0⟩
private def fresh : String := "annotation"
private def source := HERawInferenceFamilies.indexedSource ⟨"type-match"⟩ profile 20
  (fun kind key => .grounded (.custom kind key)) fresh (· == ·) 6

private def arrow (range : Atom) : Atom := .expression [.symbol "->",range]
private def assignment (subject type_ : Atom) : Atom := .expression [.symbol ":",subject,type_]
private def green : Atom := .symbol "Green"
private def exactType : Atom := .symbol "Exact"
private def maker (label : Atom) : Atom := .expression [.symbol "maker",label]
private def compound := maker green
private def generic := assignment (maker (.var "label")) (arrow (.var "label"))
private def literal := assignment compound exactType

private def snapshot (own : List Atom) (origins : List ModId := []) (imports : ModId → List Atom := fun _ => [])
    (depth : Nat := 20) : HEImportedRawTypes.Snapshot :=
  ⟨space own,space ∘ imports,origins,2,profile,depth⟩

private def see (view : HEImportedRawTypes.Snapshot) (kind : RawTypeQueries.Kind) (subject : Atom) :=
  run view.read (HEImportedRawTypes.lookup fresh kind names subject)

private def thirdTypeCount (entries : List (HEPullRawCast.Key × HEPullRawCast.Reply)) : Nat :=
  match entries[2]? with
  | some (_, HEImportedSymbolTypes.Value.typeMatches (some (types,_))) => types.length
  | _ => 0

theorem an_indexed_open_assignment_types_the_actual_subject :
    (see (snapshot [generic]) .assignment compound).answer.1 = some [arrow green] ∧
    getAnnotatedTypes (Space.ofList [generic]) compound = [] := by cbv

theorem literal_lookup_precedes_open_lookup_and_does_not_drop_duplicates :
    (see (snapshot [generic,literal,literal]) .assignment compound).answer.1 =
      some [exactType,exactType,arrow green] := by cbv

theorem the_import_word_includes_a_previously_empty_space :
    let entries := fun origin => if origin = 9 then [generic] else []
    let initial := see (snapshot [] [7,9] entries) .assignment compound
    let later := see (snapshot [] [7,9] (fun origin => if origin = 7 then [literal] else entries origin))
      .assignment compound
    initial.answer.1 = some [arrow green] ∧ later.answer.1 = some [exactType,arrow green] ∧
    initial.reads ≠ later.reads := by
  refine ⟨by cbv,by cbv,?_⟩
  intro same
  have changed := congrArg thirdTypeCount same
  cbv at changed

theorem a_nonmatching_ground_import_preserves_the_observed_query :
    let known := fun origin => if origin = 9 then [generic] else []
    let extra := fun origin => if origin = 7 then [assignment (.symbol "elsewhere") exactType] else known origin
    see (snapshot [] [7,9] known) .assignment compound =
      see (snapshot [] [7,9] extra) .assignment compound := by cbv

theorem annotation_filter_and_supertype_readout_are_different :
    let vacant : OrderedSpaceReads.Offer := ⟨5,[]⟩
    let explicit : OrderedSpaceReads.Offer :=
      ⟨6,[RawBindingReconciliation.newlyAssigned "out" (.ofAtom Atom.undefinedType)]⟩
    RawTypeQueries.word .assignment "out" [vacant,explicit] = [] ∧
    RawTypeQueries.word .supertype "out" [vacant,explicit] = [.var "out",Atom.undefinedType] := by cbv

private def moveOutput : Equiv.Perm String := Equiv.swap "out" "later-out"
private def repeated : Value := .expression .held [.symbol "Pair",.var "item",.var "item"]
private def offerAt (output : String) : OrderedSpaceReads.Offer :=
  ⟨8,[RawBindingReconciliation.newlyAssigned output repeated]⟩
private def absent : OrderedSpaceReads.Offer := ⟨3,[]⟩

theorem coherent_renaming_preserves_the_filtered_word_with_duplicates :
    RawTypeQueries.word .assignment "later-out" [absent,offerAt "later-out",offerAt "later-out"] =
      (RawTypeQueries.word .assignment "out" [absent,offerAt "out",offerAt "out"]).map
        (Spec.Type.RuntimeRefinement.renameTypeVars moveOutput) := by
  have changes : moveOutput "out" = "later-out" := by cbv
  have assigned : RawTypeQueries.RenamedOffer moveOutput (offerAt "out") (offerAt "later-out") := by
    refine ⟨rfl,?_⟩
    have carried :
        RawBindingScopeExit.graph (offerAt "later-out").frame =
          RawBindingReadout.renamedGraph moveOutput (RawBindingScopeExit.graph (offerAt "out").frame) := by cbv
    rw [carried]
    exact RawBindingReadout.renamedGraph_has_renamed_lookups _ _
  have missing : RawTypeQueries.RenamedOffer moveOutput absent absent := ⟨rfl,fun _ => rfl⟩
  simpa only [changes] using RawTypeQueries.word_renamed moveOutput .assignment "out"
    (.cons missing (.cons assigned (.cons assigned .nil)))

theorem no_comparison_is_not_no_declaration :
    (see (snapshot [generic] [] (fun _ => []) 0) .assignment compound).answer.1 = none ∧
    (see (snapshot []) .assignment compound).answer.1 = some [] ∧
    (run (snapshot [generic] [] (fun _ => []) 0).read
      (HEImportedPullApplicability.completeTypes source names compound)).answer.1 = none := by cbv

private def constant : Atom := .symbol "letter"
private def firstType : Atom := .symbol "First"
private def otherType : Atom := .symbol "Other"
private def blockedSubtype : OrderedSpaceReads.Reader := fun raw depth query =>
  match query.term with
  | .expression _ (.symbol ":<" :: _) => none
  | _ => space [] raw depth query
private def blockedView : HEImportedRawTypes.Snapshot :=
  ⟨space [assignment constant firstType],fun _ => blockedSubtype,[7],2,profile,20⟩
private def limits : HEPullRawCast.Limits := ⟨12,16⟩
private def cast (expected : Atom) : HEPullRawCast.Request := ⟨[],[],.ofAtom constant,expected,Bindings.empty⟩
private def castAt (expected : Atom) := run blockedView.read (HEPullRawCast.plan source limits (cast expected) 28 names)

private def familyType (kind : String) (element : Atom) : Atom := .expression [.symbol kind,element]
private def subtype (less more : Atom) : Atom := .expression [.symbol ":<",less,more]

theorem open_subtypes_are_read_in_round_order_and_respect_the_limit :
    let boxed := familyType "Box" green
    let hint := familyType "Hint" green
    let final := familyType "Final" green
    let shape := subtype (familyType "Box" (.var "item")) (familyType "Hint" (.var "item"))
    let reached := snapshot [assignment constant boxed] [7,9]
      (fun origin => if origin = 7 then [shape] else [subtype hint final])
    (run reached.read (HEImportedPullApplicability.completeTypes source names constant)).answer.1 =
      some [.type boxed,.type hint,.type final] ∧
    (run ({reached with limit := 1} : HEImportedRawTypes.Snapshot).read
      (HEImportedPullApplicability.completeTypes source names constant)).answer.1 =
        some [HESubtypeDemands.depthFailure constant 1] := by cbv

private def sharedType (name : String) : Atom := .expression [.symbol "Shared",.var name,.var name]
private def cycleView : HEImportedRawTypes.Snapshot :=
  { snapshot [assignment constant (sharedType "written")] [7]
      (fun _ => [subtype (sharedType "before") (sharedType "after")]) with limit := 1 }
private def cycleFamily (profile : HEImportedPullApplicability.TypeSource RawBindingScopeExit.Frame) :=
  (run cycleView.read (HEImportedPullApplicability.completeTypes profile names constant)).answer.1
private def reportsOneShared : Option (List HEOrderedApplicability.Inferred) → Bool
  | some [.type (.expression [.symbol "Shared",.var first,.var second])] => first == second
  | _ => false
private def exhaustedOne : HEPullCast.PlanResult Bindings → Bool
  | .decided (.exhausted [_]) => true
  | _ => false

theorem freshening_a_subtype_cycle_does_not_spend_another_round :
    reportsOneShared (cycleFamily source) = true ∧
    cycleFamily {source with comparisons := .structural (· == ·)} =
      some [HESubtypeDemands.depthFailure constant 1] := by cbv

theorem a_cast_exhausts_the_real_ancestor_chain_instead_of_reporting_a_limit :
    exhaustedOne (run cycleView.read (HEPullRawCast.plan source limits (cast otherType) 28 names)).answer.1 =
      true := by cbv

private def branchView : HEImportedRawTypes.Snapshot :=
  snapshot [assignment constant firstType,subtype firstType (familyType "Tag" (.var "early"))] [7]
    (fun _ => [subtype firstType otherType,subtype otherType (familyType "Tag" (.var "later"))])

private def twoIndependentTags : Option (List HEOrderedApplicability.Inferred) → Bool
  | some [.type (.symbol "First"),.type (.expression [.symbol "Tag",.var first]),
      .type (.symbol "Other"),.type (.expression [.symbol "Tag",.var second])] => first != second
  | _ => false

theorem an_alpha_equal_type_outside_the_parent_chain_is_retained :
    twoIndependentTags (run branchView.read
      (HEImportedPullApplicability.completeTypes source names constant)).answer.1 = true := by cbv

private def shadeEquality : AtomComparison.GroundEquality
  | .custom "Shade" _, .custom "Shade" _ => true
  | first, second => first == second
private def withShades := HERawInferenceFamilies.indexedSource ⟨"type-match"⟩ profile 20
  (fun kind key => .grounded (.custom kind key)) fresh shadeEquality 6

theorem a_known_ground_type_uses_source_equality_even_on_another_branch :
    let cool := Atom.grounded (.custom "Shade" "cool")
    let warm := Atom.grounded (.custom "Shade" "warm")
    let view := snapshot [assignment constant firstType,assignment constant cool] [7]
      (fun _ => [subtype firstType warm])
    let observed src := (run view.read (HEImportedPullApplicability.completeTypes src names constant)).answer.1
    (observed withShades).map List.length = some 2 ∧
      (observed {withShades with comparisons.literal := (· == ·)}).map List.length = some 3 := by cbv

theorem earlier_cast_witness_does_not_force_a_later_unavailable_subtype :
    (castAt firstType).answer.1 = .decided (.selected (.matched firstType Bindings.empty [])) ∧
    (castAt otherType).answer.1 = .unavailable ∧
    (run blockedView.read (HEImportedPullApplicability.completeTypes source names constant)).answer.1 = none := by cbv

private def importedView := snapshot [] [7] (fun _ => [generic])
private def beforeImport := snapshot [] [7]
private def history (tick : Cut 1) : HEPullRawCast.Key → HEPullRawCast.Reply :=
  if tick.val = 0 then beforeImport.read else importedView.read
private def version (tick : Cut 1) (key : HEPullRawCast.Key) : Nat :=
  if tick.val = 0 then 0 else if beforeImport.read key = importedView.read key then 0 else 1
private theorem validVersions : IsVersioning history id version := by
  apply IsVersioning.of_laws
  · intro time key
    have first : time = (0 : Fin 1) := Subsingleton.elim _ _
    subst time
    exact Nat.zero_le _
  · intro time key changed
    have first : time = (0 : Fin 1) := Subsingleton.elim _ _
    subst time
    change importedView.read key ≠ beforeImport.read key at changed
    change 0 < (if beforeImport.read key = importedView.read key then 0 else 1)
    simp [changed.symm]

private def saved {A : Type} (tick : Cut 1) (query : Program HEPullRawCast.Key HEPullRawCast.Reply A) :
    RetainedDecision history id version query tick :=
  RetainedDecision.save history id version query (earlier := 0) (Fin.zero_le _)
private def reading : Unit → CastReads (Cut 1) := fun _ =>
  CastReads.versioned source limits history id id version validVersions (fun tick query => some (saved tick query))
private def authored : HERawTypedPreparation.Site := ⟨[],[],.active,.ofAtom compound,[],Atom.undefinedType⟩
private def entered := applicability authored [] Bindings.empty
private def selectedSignature : SelectedTypePolicy := ⟨arrow green,[],green,rfl⟩
private def selected : HEPullRawApplicability.Offer := .invoke selectedSignature Bindings.empty
private def site : Site Unit Nat := ⟨0,.head ⟨authored,selectedSignature⟩,(),[],[],none,none⟩
private def state : Session (Cut 1) Nat := {ambient := 1,names := names,parentScope := fun _ => some []}
private def env : Environment Unit (Cut 1) where
  view _ _ := Space.ofList [generic]
  services := {contextPayload := fun _ => .custom "Space" "here",nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False,outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations _ _ := OrderedSpaceReads.moduleReader importedView.own (importedView.dependencies.map importedView.imports)
  classes _ _ := profile

private def selectionPlan := HEPullRawApplicability.plan source limits entered 24 names
private def afterSelection := (run importedView.read selectionPlan).answer.2

theorem an_open_import_invalidates_a_retained_type_decision :
    (resolve selectionPlan 1 (some (saved 1 selectionPlan))).2 = .recomputed := by
  change (use id version history selectionPlan 1 (record id version history selectionPlan 0)).2 = .recomputed
  apply (use_recomputed_iff validVersions selectionPlan (show (0 : Cut 1) ≤ 1 from Fin.zero_le _)).mpr
  intro agrees
  have same := run_eq_of_agrees (history 0) (history 1) selectionPlan agrees
  have incompatible := congrArg (fun observation => observation.answer.1) same
  cbv at incompatible
  have words := HEPullApplicability.PlanResult.decided.inj incompatible
  cases (List.cons.inj words).1

theorem an_imported_open_assignment_selects_the_live_compound_operator :
    Instruction env .ready reading 20 (.select site authored []) state
      [.pending (.offer site authored [] selected)] {state with names := afterSelection} := by
  have offer : HEPullRawApplicability.Reads importedView.read source limits entered names [selected] afterSelection := by
    exact (HEPullRawApplicability.read_exact ..).mpr ⟨24,by cbv⟩
  have emptyRecord : Presents Bindings.empty [] := by
    refine ⟨List.nodup_nil,?_,fun _ => rfl⟩
    intro _ member
    cases member
  exact Instruction.select (env := env) (policy := .ready) (casts := reading) (bounds := 20)
    (site := site) (written := authored) (before := state) (record := Bindings.empty)
    (visible := []) rfl emptyRecord (((reading ()).selects_exact ..).mpr offer)

#print axioms an_indexed_open_assignment_types_the_actual_subject
#print axioms literal_lookup_precedes_open_lookup_and_does_not_drop_duplicates
#print axioms the_import_word_includes_a_previously_empty_space
#print axioms a_nonmatching_ground_import_preserves_the_observed_query
#print axioms annotation_filter_and_supertype_readout_are_different
#print axioms coherent_renaming_preserves_the_filtered_word_with_duplicates
#print axioms no_comparison_is_not_no_declaration
#print axioms open_subtypes_are_read_in_round_order_and_respect_the_limit
#print axioms freshening_a_subtype_cycle_does_not_spend_another_round
#print axioms a_cast_exhausts_the_real_ancestor_chain_instead_of_reporting_a_limit
#print axioms an_alpha_equal_type_outside_the_parent_chain_is_retained
#print axioms a_known_ground_type_uses_source_equality_even_on_another_branch
#print axioms earlier_cast_witness_does_not_force_a_later_unavailable_subtype
#print axioms an_open_import_invalidates_a_retained_type_decision
#print axioms an_imported_open_assignment_selects_the_live_compound_operator

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawIndexedTypeControls
