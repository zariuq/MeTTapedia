module

public import Mettapedia.GSLT.LanguageDef.BagEquationDecision.OutputObservationLaws
import all Mettapedia.GSLT.LanguageDef.BagEquationDecision.OutputObservationLaws
import all Mathlib.Data.List.Sort
import Mathlib.Data.List.Nodup
import all Init.Data.List.Pairwise
import all Mathlib.Data.List.Nodup
import all Init.Data.List.Find
import all Mettapedia.OSLF.MeTTaIL.Syntax
import all MeTTailCore.MeTTaIL.Syntax

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

open Mettapedia.OSLF.MeTTaIL
open _root_.Mettapedia.OSLF.MeTTaIL.Syntax
open CollectionLaws CanonicalBags.RoleAware
open Mettapedia.GSLT.LanguageDef.WellSorted EquationSemantics

def proc : TypeExpr := .base "P"
def dataType : TypeExpr := .collection .hashBag proc
def nestedType : TypeExpr := .collection .hashBag dataType
def bag (elements : List Pattern) : Pattern := .collection .hashBag elements none
def a : Pattern := .apply "A" []
def b : Pattern := .apply "B" []
def z : Pattern := .apply "Z" []
def zero : GrammarRule where
  label := "Z"
  category := "P"
  params := []
  syntaxPattern := []
def atomA : GrammarRule := {zero with label := "A"}
def atomB : GrammarRule := {zero with label := "B"}
def carrier : GrammarRule where
  label := "Par"
  category := "P"
  params := [.simple "items" dataType]
  syntaxPattern := []
  algebra? := some {flatten := true, unit := some "Z"}
def wrapper : GrammarRule where
  label := "Box"
  category := "P"
  params := [.simple "data" nestedType, .simple "algebra" proc]
  syntaxPattern := []
  collectionRepresentation := .wrapped
def language : LanguageDef.Source where
  name := "RoleAwareSource"
  types := [TypeDecl.plain "P"]
  terms := [zero, atomA, atomB, carrier, wrapper]
  equations := []
  rewrites := []
def dataInput : Pattern := bag [bag [a], bag [z,a]]
def source : Pattern := .apply "Box" [dataInput, bag [bag [a,b], z]]
def result : Pattern := .apply "Box" [dataInput, bag [a,b]]
def subSource : Pattern := .subst (bag [bag [.bvar 0, .bvar 1], z]) a
def subResult : Pattern := .subst (bag [.bvar 0, .bvar 1]) a

private theorem declared : CollectionLaws.declared language = [⟨.hashBag, some "Z"⟩] := by cbv
private theorem homogeneous : checkBareHomogeneous (CollectionLaws.declared language) language = true := by decide +kernel

private theorem carrier_algebra : AlgebraRule language carrier .hashBag ⟨true, some "Z"⟩ := by
  refine ⟨by decide +kernel, rfl, ⟨"items", rfl⟩, ?_⟩
  intro identifier selected
  cases Option.some.inj selected
  exact ⟨zero, by decide +kernel, rfl, rfl, rfl⟩

private theorem authorized : SourceAlgebras (CollectionLaws.declared language) language := by
  intro rule member kind parameter law shape found
  have choices : rule = zero ∨ rule = atomA ∨ rule = atomB ∨ rule = carrier ∨ rule = wrapper := by
    simpa only [language, List.mem_cons, List.not_mem_nil, or_false] using member
  have ordinaryShape := (GrammarRule.bareParams_cons_iff _ _ _).mp shape |>.2
  rcases choices with rfl | rfl | rfl | rfl | rfl
  · simp [zero] at ordinaryShape
  · simp [atomA, zero] at ordinaryShape
  · simp [atomB, zero] at ordinaryShape
  · cases kind <;> simp [carrier, dataType, proc] at ordinaryShape
    rw [declared] at found
    simp only [lawFor, List.find?_cons] at found
    cases found
    exact carrier_algebra
  · simp [wrapper] at ordinaryShape

private theorem literal_source (label : String) : ReferenceStep.SourceCollections language (.apply label []) :=
  .apply (by intro item member; cases member)

private theorem par_source {bound : List TypeExpr} {elements : List Pattern}
    (typed : HasType language FreeTypeContext.empty bound (bag elements) dataType)
    (children : ∀ item ∈ elements, ReferenceStep.SourceCollections language item) :
    ReferenceStep.SourceCollections language (bag elements) :=
  .collection (.inr ⟨carrier, by decide +kernel, .simple "items" dataType,
    by decide +kernel, proc, .here, FreeTypeContext.empty, bound, typed⟩) children

private theorem data_source {elements : List Pattern} {element : TypeExpr}
    (occurs : CollectionTypeOccurs .hashBag element nestedType)
    (typed : HasType language FreeTypeContext.empty [] (bag elements) (.collection .hashBag element))
    (children : ∀ item ∈ elements, ReferenceStep.SourceCollections language item) :
    ReferenceStep.SourceCollections language (bag elements) :=
  .collection (.inr ⟨wrapper, by decide +kernel, .simple "data" nestedType,
    by decide +kernel, element, occurs, FreeTypeContext.empty, [], typed⟩) children

private theorem data_eligible : ReferenceStep.SourceCollections language dataInput := by
  apply data_source (element := dataType) .here (checkHasType_sound (by decide +kernel))
  intro item member
  have choices : item = bag [a] ∨ item = bag [z,a] := by
    simpa only [dataInput, List.mem_cons, List.not_mem_nil, or_false] using member
  rcases choices with rfl | rfl
  · apply data_source (element := proc) (.element .here) (checkHasType_sound (by decide +kernel))
    intro item member
    obtain rfl := List.mem_singleton.mp member
    exact literal_source "A"
  · apply data_source (element := proc) (.element .here) (checkHasType_sound (by decide +kernel))
    intro item member
    rcases List.mem_cons.mp member with rfl | member
    · exact literal_source "Z"
    · obtain rfl := List.mem_singleton.mp member
      exact literal_source "A"

private theorem source_eligible : ReferenceStep.SourceCollections language source := by
  apply ReferenceStep.SourceCollections.apply
  intro item member
  have choices : item = dataInput ∨ item = bag [bag [a,b], z] := by
    simpa only [source, List.mem_cons, List.not_mem_nil, or_false] using member
  rcases choices with rfl | rfl
  · exact data_eligible
  · apply par_source (bound := []) (checkHasType_sound (by decide +kernel))
    intro item member
    rcases List.mem_cons.mp member with rfl | member
    · apply par_source (bound := []) (checkHasType_sound (by decide +kernel))
      intro item member
      rcases List.mem_cons.mp member with rfl | member
      · exact literal_source "A"
      · obtain rfl := List.mem_singleton.mp member
        exact literal_source "B"
    · obtain rfl := List.mem_singleton.mp member
      exact literal_source "Z"

/-- The genuine mixed signature keeps its nested data containers and their
unit-valued data, while the separate base-result algebra slot normalizes. -/
theorem mixed_data_and_algebra (relEnv : Engine.RelationEnv) :
    language.validate = [] ∧
      checkBareHomogeneous (CollectionLaws.declared language) language = true ∧
      HasType language FreeTypeContext.empty [] source proc ∧
      reduceAt (CollectionLaws.declared language) [] language FreeTypeContext.empty [] source proc = result ∧
      source ≠ result ∧
      HasType language FreeTypeContext.empty [] result proc ∧
      ReferenceStep.OnePass.Equivalent relEnv language source result := by
  have typed : HasType language FreeTypeContext.empty [] source proc := checkHasType_sound (by decide +kernel)
  have actual : reduceAt (CollectionLaws.declared language) [] language FreeTypeContext.empty [] source proc = result := by cbv
  have targetTyped := reduceAt_hasType homogeneous [] source typed
  have equivalent := reduceAt_source_equivalent (relEnv := relEnv) homogeneous authorized [] source typed source_eligible
  rw [actual] at targetTyped equivalent
  exact ⟨by cbv, homogeneous, typed, actual, by decide +kernel, targetTyped, equivalent⟩

private theorem substitution_eligible : ReferenceStep.SourceCollections language subSource := by
  apply ReferenceStep.SourceCollections.subst
  · apply par_source (bound := [proc,proc]) (checkHasType_sound (by decide +kernel))
    intro item member
    rcases List.mem_cons.mp member with rfl | member
    · apply par_source (bound := [proc,proc]) (checkHasType_sound (by decide +kernel))
      intro item member
      rcases List.mem_cons.mp member with rfl | member
      · exact .bvar 0
      · obtain rfl := List.mem_singleton.mp member
        exact .bvar 1
    · obtain rfl := List.mem_singleton.mp member
      exact literal_source "Z"
  · exact literal_source "A"

/-- Pending substitution is handled in its actual domain extension, with
normalization under that scope and the original outer bound context retained. -/
theorem pending_substitution_scope (relEnv : Engine.RelationEnv) :
    HasType language FreeTypeContext.empty [proc] subSource proc ∧
      isObjectPattern subSource = false ∧
      reduceAt (CollectionLaws.declared language) [proc] language FreeTypeContext.empty [proc] subSource proc = subResult ∧
      HasType language FreeTypeContext.empty [proc] subResult proc ∧
      ReferenceStep.OnePass.Equivalent relEnv language subSource subResult := by
  have typed : HasType language FreeTypeContext.empty [proc] subSource proc :=
    HasType.subst (domain := proc) (checkHasType_sound (by decide +kernel)) (checkHasType_sound (by decide +kernel))
  have actual : reduceAt (CollectionLaws.declared language) [proc] language FreeTypeContext.empty [proc] subSource proc = subResult := by cbv
  have targetTyped := reduceAt_hasType homogeneous [proc] subSource typed
  have equivalent := reduceAt_source_equivalent (relEnv := relEnv) homogeneous authorized [proc] subSource typed substitution_eligible
  rw [actual] at targetTyped equivalent
  exact ⟨typed, rfl, actual, targetTyped, equivalent⟩


end Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

namespace Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

open Mettapedia.OSLF.MeTTaIL
open _root_.Mettapedia.OSLF.MeTTaIL.Syntax
open CollectionLaws CanonicalBags.RoleAware
open Mettapedia.GSLT.LanguageDef.WellSorted EquationSemantics

def wrongUnit : GrammarRule := {zero with label := "Wrong", category := "Q"}
def unlicensedCarrier : GrammarRule :=
  {carrier with algebra? := some {flatten := true, unit := some "Wrong"}}
def unlicensedLanguage : LanguageDef.Source :=
  {language with
    types := [TypeDecl.plain "P", TypeDecl.plain "Q"]
    terms := [atomA, atomB, wrongUnit, unlicensedCarrier]}
def unlicensedSource : Pattern := bag [bag [a,b]]
def unlicensedTarget : Pattern := bag [a,b]

private theorem unlicensed_no_algebra {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra} :
    ¬ AlgebraRule unlicensedLanguage rule kind algebra := by
  intro declaration
  have choices : rule = atomA ∨ rule = atomB ∨ rule = wrongUnit ∨ rule = unlicensedCarrier := by
    simpa only [unlicensedLanguage, List.mem_cons, List.not_mem_nil, or_false] using declaration.authored
  obtain ⟨parameter, shape⟩ := declaration.selfSorted
  rcases choices with rfl | rfl | rfl | rfl
  · simp [atomA, zero] at shape
  · simp [atomB, zero] at shape
  · simp [wrongUnit, zero] at shape
  · have declared := declaration.declared
    change some (⟨true, some "Wrong"⟩ : CollectionAlgebra) = some algebra at declared
    cases Option.some.inj declared
    obtain ⟨unitRule, member, labelled, sorted, _⟩ := declaration.unitAuthored "Wrong" rfl
    have choices : unitRule = atomA ∨ unitRule = atomB ∨ unitRule = wrongUnit ∨ unitRule = unlicensedCarrier := by
      simpa only [unlicensedLanguage, List.mem_cons, List.not_mem_nil, or_false] using member
    rcases choices with rfl | rfl | rfl | rfl
    · simp [atomA, zero] at labelled
    · simp [atomB, zero] at labelled
    · simp [wrongUnit, zero, unlicensedCarrier, carrier] at sorted
    · simp [unlicensedCarrier, carrier] at labelled

private theorem unlicensed_generator_intrinsic (relEnv : Engine.RelationEnv) {first second : Pattern}
    (generator : ReferenceStep.Generator relEnv unlicensedLanguage first second) :
    CanonicalBags.BagStep first second := by
  rcases generator with authored | derived
  · cases authored with
    | forward member _ _ _ => cases member
    | reverse member _ _ _ => cases member
    | declared member _ _ => cases member
    | premised member _ _ _ => cases member
  · cases derived with
    | bagPerm _ _ permutation => exact .permute rfl permutation
    | setPerm _ _ permutation => exact .permute rfl permutation
    | setDedup _ _ => exact .members fun value => by simp
    | flatten declaration _ _ => exact (unlicensed_no_algebra declaration).elim
    | singleton declaration _ _ => exact (unlicensed_no_algebra declaration).elim
    | unitElim declaration _ _ => exact (unlicensed_no_algebra declaration).elim
    | emptyUnit declaration _ _ => exact (unlicensed_no_algebra declaration).elim

private theorem unlicensed_equivalent_intrinsic (relEnv : Engine.RelationEnv) {first second : Pattern}
    (related : ReferenceStep.OnePass.Equivalent relEnv unlicensedLanguage first second) :
    CanonicalBags.Same first second := by
  induction related with
  | rel _ _ step =>
      cases step with
      | inContext context generator => exact ((unlicensed_generator_intrinsic relEnv generator).fill context).canon_eq
  | refl => rfl
  | symm _ _ _ recurse => exact recurse.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-- Structural validity and typing preservation do not authorize an algebra
whose selected unit has the wrong source category. The actual computed
flattening is refused by the original reference equation relation. -/
theorem wrong_unit_source_authority (relEnv : Engine.RelationEnv) :
    unlicensedLanguage.validate = [] ∧
      checkBareHomogeneous (CollectionLaws.declared unlicensedLanguage) unlicensedLanguage = true ∧
      HasType unlicensedLanguage FreeTypeContext.empty [] unlicensedSource proc ∧
      reduceAt (CollectionLaws.declared unlicensedLanguage) [] unlicensedLanguage
        FreeTypeContext.empty [] unlicensedSource proc = unlicensedTarget ∧
      HasType unlicensedLanguage FreeTypeContext.empty [] unlicensedTarget proc ∧
      ¬ SourceAlgebras (CollectionLaws.declared unlicensedLanguage) unlicensedLanguage ∧
      ¬ ReferenceStep.OnePass.Equivalent relEnv unlicensedLanguage unlicensedSource unlicensedTarget := by
  refine ⟨by cbv, by decide +kernel, checkHasType_sound (by decide +kernel), by cbv,
    checkHasType_sound (by decide +kernel), ?_, ?_⟩
  · intro authorized
    have declaration := authorized unlicensedCarrier (by decide +kernel) .hashBag "items"
      (⟨.hashBag,some "Wrong"⟩ : CollectionLaws.Laws) rfl (by decide +kernel)
    exact unlicensed_no_algebra declaration
  · intro related
    have same := unlicensed_equivalent_intrinsic relEnv related
    have different : ¬ CanonicalBags.Same unlicensedSource unlicensedTarget := by
      unfold CanonicalBags.Same
      cbv
      intro impossible
      cases impossible
    exact different same


end Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

namespace Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

open Mettapedia.OSLF.MeTTaIL
open _root_.Mettapedia.OSLF.MeTTaIL.Syntax
open CollectionLaws CanonicalBags.RoleAware
open Mettapedia.GSLT.LanguageDef.WellSorted EquationSemantics

/-- Typed data readback and source equality have separate jobs. Role-aware
traversal, even followed by intrinsic canonical sorting, keeps two distinct
data presentations which the actual declared unit law equates. -/
theorem data_unit_comparison_separation (relEnv : Engine.RelationEnv) :
    HasType language FreeTypeContext.empty [] (bag [z]) dataType ∧
      HasType language FreeTypeContext.empty [] (bag []) dataType ∧
      ReferenceStep.OnePass.Equivalent relEnv language (bag [z]) (bag []) ∧
      reduceAt (CollectionLaws.declared language) [] language FreeTypeContext.empty [] (bag [z]) dataType = bag [z] ∧
      reduceAt (CollectionLaws.declared language) [] language FreeTypeContext.empty [] (bag []) dataType = bag [] ∧
      CanonicalBags.canon
        (reduceAt (CollectionLaws.declared language) [] language FreeTypeContext.empty [] (bag [z]) dataType) ≠
      CanonicalBags.canon
        (reduceAt (CollectionLaws.declared language) [] language FreeTypeContext.empty [] (bag []) dataType) := by
  have sourceLaw : DerivedInstance language (bag [z]) (bag []) :=
    .unitElim (pre := []) (post := []) carrier_algebra rfl
      ⟨FreeTypeContext.empty, [], checkHasType_sound (by decide +kernel)⟩
  refine ⟨checkHasType_sound (by decide +kernel), checkHasType_sound (by decide +kernel),
    .rel _ _ (.inContext .hole (.inr sourceLaw)), by cbv, by cbv, ?_⟩
  cbv
  intro impossible
  cases impossible


end Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

namespace Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

open Mettapedia.OSLF.MeTTaIL
open _root_.Mettapedia.OSLF.MeTTaIL.Syntax
open CollectionLaws CanonicalBags.RoleAware DerivedContexts
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.BindingSyntax.CollectionEquationFamily
open WithAuthoredEquations.AlgebraFocus RoleAwareReadout

/-- The finite checker reconstructs the source authority from the actual
nonempty algebra row and its correctly sorted nullary unit. -/
theorem automatic_source_algebra_authority :
    checkSourceAlgebras (CollectionLaws.declared language) language = true ∧
      ∃ receipt, checkedSourceAlgebras? (CollectionLaws.declared language) language = some receipt := by
  refine ⟨by decide +kernel, ?_⟩
  exact (checkedSourceAlgebras?_exact _ _).mpr
    (checkSourceAlgebras_sound (by decide +kernel))

theorem automatic_wrong_unit_rejected :
    checkSourceAlgebras (CollectionLaws.declared unlicensedLanguage) unlicensedLanguage = false ∧
      checkedSourceAlgebras? (CollectionLaws.declared unlicensedLanguage) unlicensedLanguage = none := by
  have rejected : checkSourceAlgebras (CollectionLaws.declared unlicensedLanguage) unlicensedLanguage = false := by decide +kernel
  exact ⟨rejected, by simp only [checkedSourceAlgebras?, rejected, Bool.false_eq_true, dite_false]⟩

/-- The mixed nested-data output retains its actual declared collection type
occurrences, including unit-valued data, without reusing an existential sort. -/
theorem mixed_output_source_collections : ReferenceStep.SourceCollections language result := by
  have typed : HasType language FreeTypeContext.empty [] source proc := checkHasType_sound (by decide +kernel)
  have output := reduceAt_sourceCollections homogeneous [] (by intro domain member; cases member)
    source typed source_eligible (SourceTypeOccurrences.base language "P")
  have actual : reduceAt (CollectionLaws.declared language) [] language FreeTypeContext.empty [] source proc = result := by cbv
  exact actual ▸ output

theorem substitution_output_source_collections : ReferenceStep.SourceCollections language subResult := by
  have typed : HasType language FreeTypeContext.empty [proc] subSource proc :=
    HasType.subst (domain := proc) (checkHasType_sound (by decide +kernel)) (checkHasType_sound (by decide +kernel))
  have output := reduceAt_sourceCollections homogeneous [proc]
    (by intro domain member; cases List.mem_singleton.mp member; exact SourceTypeOccurrences.base language "P")
    subSource typed substitution_eligible (SourceTypeOccurrences.base language "P")
  have actual : reduceAt (CollectionLaws.declared language) [proc] language FreeTypeContext.empty [proc] subSource proc = subResult := by cbv
  exact actual ▸ output

def algebraSlot : SourceOccurrence :=
  ⟨bag [bag [a,b],z], [1], .apply "Box" [dataInput] .hole [], bag [bag [a,b],z]⟩

private theorem algebraSlot_typed :
    TypedAt language FreeTypeContext.empty algebraSlot.original algebraSlot.context [] proc [] proc := by
  apply TypedAt.application (rule := wrapper) (beforeParams := [.simple "data" nestedType])
    (afterParams := []) (parameter := .simple "algebra" proc)
  · decide +kernel
  · intro bare
    have checked := (usesBareCollection?_eq_true_iff wrapper).mpr bare
    simp [usesBareCollection?, wrapper] at checked
  · exact checkArgumentsHaveTypes_sound_of
      (fun _ _ _ accepted => checkHasType_sound accepted) (by decide +kernel)
  · rfl
  · rfl
  · rfl
  · exact .here (checkHasType_sound (by decide +kernel))

/-- Normalizing the real algebra slot retains the same globally typed zipper,
its original address, and the surrounding nested-data argument. -/
theorem typed_original_algebra_slot (relEnv : Engine.RelationEnv) :
    (sourceRecord (CollectionLaws.declared language) [] language FreeTypeContext.empty [] proc algebraSlot).address = [1] ∧
      (sourceRecord (CollectionLaws.declared language) [] language FreeTypeContext.empty [] proc algebraSlot).context = algebraSlot.context ∧
      TypedAt language FreeTypeContext.empty
        (sourceRecord (CollectionLaws.declared language) [] language FreeTypeContext.empty [] proc algebraSlot).value
        algebraSlot.context [] proc [] proc ∧
      ReferenceStep.OnePass.Equivalent relEnv language source result := by
  refine ⟨rfl, rfl, sourceRecord_typedAt homogeneous [] algebraSlot_typed, ?_⟩
  have sourceSlot : ReferenceStep.SourceCollections language algebraSlot.original := by
    have whole := source_eligible
    cases whole with
    | apply children =>
        exact children (bag [bag [a,b],z]) (List.mem_cons_of_mem _ List.mem_cons_self)
  have equivalent := sourceRecord_source (relEnv := relEnv) homogeneous
    (checkSourceAlgebras_sound automatic_source_algebra_authority.1) [] algebraSlot_typed sourceSlot
  have actual : sourceRecord (CollectionLaws.declared language) [] language FreeTypeContext.empty [] proc algebraSlot =
      {algebraSlot with value := bag [a,b]} := by cbv
  change ReferenceStep.OnePass.Equivalent relEnv language (algebraSlot.context.fill algebraSlot.original)
    (algebraSlot.context.fill (sourceRecord (CollectionLaws.declared language) [] language
      FreeTypeContext.empty [] proc algebraSlot).value) at equivalent
  rw [actual] at equivalent
  exact equivalent

/-- Unit deletion changes output positions. Reusing the output index as the
source token address points at Z, whereas the two surviving equal tokens
came from the distinct original addresses 1 and 2. -/
theorem output_index_is_not_source_origin :
    reduceAt (CollectionLaws.declared language) [] language FreeTypeContext.empty [] (bag [z,a,a]) proc = bag [a,a] ∧
      reduceAt (CollectionLaws.declared language) [] language FreeTypeContext.empty [] (bag [z,a,a]) dataType = bag [z,a,a] ∧
      (sourceOccurrences "Z" (bag [z,a,a])).map SourceOccurrence.address = [[0],[1],[2]] ∧
      (sourceOccurrences "Z" (bag [z,a,a])).map SourceOccurrence.original = [z,a,a] ∧
      ((sourceOccurrences "Z" (bag [z,a,a]))[0]?).map SourceOccurrence.original ≠ some a := by
  refine ⟨by cbv, by cbv, by cbv, by cbv, ?_⟩
  decide +kernel


end Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

namespace Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

open Mettapedia.OSLF.MeTTaIL
open _root_.Mettapedia.OSLF.MeTTaIL.Syntax
open CollectionLaws CanonicalBags.RoleAware DerivedContexts
open Mettapedia.GSLT.LanguageDef.WellSorted
open WithAuthoredEquations.AlgebraFocus RoleAwareReadout

def tracedData : Pattern := bag [bag [z,a,a]]
def tracedSource : Pattern := .apply "Box" [tracedData, bag [bag [a,a],z]]
def tracedTarget : Pattern := .apply "Box" [tracedData, bag [a,a]]
def actualTrace : TaggedReduction :=
  reduceAtTagged (CollectionLaws.declared language) [] language FreeTypeContext.empty [] tracedSource proc

/-- The actual mixed traversal keeps the data Z and both distinct copies of
A. Only the scalar carrier and its separate unit are administration. -/
theorem mixed_trace_physical_account :
    HasType language FreeTypeContext.empty [] tracedSource proc ∧
      actualTrace.complete = true ∧ actualTrace.target = tracedTarget ∧
      actualTrace.unitRemovals.map (fun event => event.origin.source.address) = [[1,1]] ∧
      actualTrace.carrierRemovals.map (fun event => event.origin.source.address) = [[1,0]] ∧
      actualTrace.survivors.map (fun origin => origin.source.address) =
        [[],[0],[0,0],[0,0,0],[0,0,1],[0,0,2],[1],[1,0,0],[1,0,1]] ∧
      (actualTrace.visited.map (fun origin => origin.source.address)).Nodup ∧
      actualTrace.SourceAccount ∧
      (∀ origin ∈ actualTrace.visited, TypedOrigin.Rooted tracedSource origin) := by
  refine ⟨checkHasType_sound (by decide +kernel), by cbv, by cbv, by cbv, by cbv, by cbv,
    by decide +kernel, reduceAtTagged_source_account _ _ _ _ _ _ _,
    reduceAtTagged_original_points _ _ _ _ _ _ _⟩

def originalUnitRecord : TypedOrigin :=
  ⟨⟨z,[1,1],.apply "Box" [tracedData] (.collection .hashBag [bag [a,a]] .hole [] none) [],z⟩,
    [],some proc,some (0,zero)⟩

/-- The removal retains the actual unit constructor and the actual Par row
which licenses it. Supplying a surviving A address for that record is false. -/
theorem wrong_trace_origin_rejected :
    actualTrace.unitRemovals = [⟨originalUnitRecord,(3,carrier),⟨.hashBag,some "Z"⟩⟩] ∧
      TypedOrigin.Rooted tracedSource originalUnitRecord ∧
      ¬ TypedOrigin.Rooted tracedSource
        {originalUnitRecord with source := {originalUnitRecord.source with address := [1,0,0]}} := by
  refine ⟨by cbv, ⟨rfl,rfl⟩, ?_⟩
  intro wrong
  have addresses := wrong.2
  change [1,0,0] = [1,1] at addresses
  cases addresses

def actualSubstitutionTrace : TaggedReduction :=
  reduceAtTagged (CollectionLaws.declared language) [proc] language FreeTypeContext.empty [proc] subSource proc

/-- Both bound-variable visits retain the exact domain extension under the
pending substitution. Their source zippers still rebuild the original schema. -/
theorem substitution_trace_scope_account :
    actualSubstitutionTrace.complete = true ∧
      actualSubstitutionTrace.target = subResult ∧
      actualSubstitutionTrace.unitRemovals.map (fun event => event.origin.source.address) = [[0,1]] ∧
      actualSubstitutionTrace.carrierRemovals.map (fun event => event.origin.source.address) = [[0,0]] ∧
      (actualSubstitutionTrace.visited.filter (fun origin =>
        origin.source.original == .bvar 0 || origin.source.original == .bvar 1)).map
        (fun origin => (origin.bound,origin.expected,origin.source.address)) =
        [([proc,proc],some proc,[0,0,0]),([proc,proc],some proc,[0,0,1])] ∧
      actualSubstitutionTrace.SourceAccount ∧
      (∀ origin ∈ actualSubstitutionTrace.visited, TypedOrigin.Rooted subSource origin) := by
  exact ⟨by cbv, by cbv, by cbv, by cbv, by cbv,
    reduceAtTagged_source_account _ _ _ _ _ _ _, reduceAtTagged_original_points _ _ _ _ _ _ _⟩


end Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

namespace Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

open Mettapedia.OSLF.MeTTaIL
open _root_.Mettapedia.OSLF.MeTTaIL.Syntax
open CollectionLaws CanonicalBags.RoleAware DerivedContexts
open Mettapedia.GSLT.LanguageDef.WellSorted
open WithAuthoredEquations.AlgebraFocus RoleAwareReadout

def secondSort : TypeExpr := .base "Q"
def firstDomain : TypeExpr := .arrow proc proc
def selectedDomain : TypeExpr := .arrow secondSort secondSort
def domainChoiceLanguage : LanguageDef.Source :=
  {language with types := [TypeDecl.plain "P", TypeDecl.plain "Q"]}
def identityReplacement : Pattern := .lambda none (.bvar 0)
def domainChoiceSource : Pattern := .subst a identityReplacement
def domainChoiceTrace : TaggedReduction :=
  reduceAtTagged (CollectionLaws.declared domainChoiceLanguage) [selectedDomain,firstDomain]
    domainChoiceLanguage FreeTypeContext.empty [] domainChoiceSource proc

/-- A valid raw signature does not make the existential substitution domain
unique. The traversal records the actual finite checker's chosen domain;
an arbitrary different typing derivation does not identify that context. -/
theorem pending_domain_choice_boundary :
    domainChoiceLanguage.validate = [] ∧
      TypedAt domainChoiceLanguage FreeTypeContext.empty a (.substBody .hole identityReplacement)
        [] proc [firstDomain] proc ∧
      TypedAt domainChoiceLanguage FreeTypeContext.empty a (.substBody .hole identityReplacement)
        [] proc [selectedDomain] proc ∧
      substitutionDomain? [selectedDomain,firstDomain] domainChoiceLanguage FreeTypeContext.empty []
        proc a identityReplacement = some selectedDomain ∧
      domainChoiceTrace.visited.map (fun origin => (origin.source.address,origin.bound,origin.expected)) =
        [([],[],some proc),([0],[selectedDomain],some proc),([1],[],some selectedDomain),
          ([1,0],[secondSort],some secondSort)] ∧
      [firstDomain] ≠ [selectedDomain] ∧ isObjectPattern domainChoiceSource = false := by
  refine ⟨by cbv, ?_, ?_, by cbv, by cbv, by decide +kernel, rfl⟩
  · exact .substBody (checkHasType_sound (by decide +kernel))
      (.here (checkHasType_sound (by decide +kernel)))
  · exact .substBody (checkHasType_sound (by decide +kernel))
      (.here (checkHasType_sound (by decide +kernel)))


end Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

namespace Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

open Mettapedia.OSLF.MeTTaIL
open _root_.Mettapedia.OSLF.MeTTaIL.Syntax
open CollectionLaws CanonicalBags.RoleAware DerivedContexts
open Mettapedia.GSLT.LanguageDef.WellSorted
open WithAuthoredEquations.AlgebraFocus RoleAwareReadout TypedPaths

private theorem traced_open :
    OpenPatternWellSorted language FreeTypeContext.empty [] proc tracedSource := by
  have typed := mixed_trace_physical_account.1
  exact ⟨typed, by decide +kernel, by decide +kernel, typed.isWellScopedAt⟩

/-- The exact mixed trace has a path in the ordinary typed equation carrier.
The separate data Z and duplicate source visits retain their physical account. -/
theorem mixed_trace_typed_normalization (relEnv : Engine.RelationEnv)
    (discipline : ReferenceStep.EquationDiscipline) :
    ReferenceStep.TypedEquivalent relEnv language discipline FreeTypeContext.empty [] proc
        (objectFormation []) tracedSource actualTrace.target ∧
      actualTrace.target = tracedTarget ∧ actualTrace.SourceAccount ∧
      (actualTrace.partition.map (fun origin => origin.source.address)).Nodup := by
  have path := reduceAtTagged_typed_equivalent (relEnv := relEnv) homogeneous authorized
    discipline [] FreeTypeContext.empty tracedSource traced_open
  exact ⟨path, mixed_trace_physical_account.2.2.1,
    reduceAtTagged_source_account _ _ _ _ _ _ _,
    (reduceAtTagged_original_partition _ _ _ _ _ _ _).2.1⟩

def binderInput : Pattern :=
  .lambda none (.multiLambda 2 [] (bag [bag [.bvar 3,.bvar 0,.bvar 1,.bvar 0],z]))
def binderOutput : Pattern :=
  .lambda none (.multiLambda 2 [] (bag [.bvar 3,.bvar 0,.bvar 1,.bvar 0]))
def binderType : TypeExpr := .arrow proc (.arrow (.multiBinder proc) proc)

/-- Lambda and multi-binder scopes retain the ambient variable and both local
binders. The repeated local variable is not collapsed or relabelled. -/
theorem binder_scopes_typed_normalization (relEnv : Engine.RelationEnv)
    (discipline : ReferenceStep.EquationDiscipline) :
    OpenPatternWellSorted language FreeTypeContext.empty [proc] binderType binderInput ∧
      reduceAt (CollectionLaws.declared language) [] language FreeTypeContext.empty [proc]
        binderInput binderType = binderOutput ∧
      ReferenceStep.TypedEquivalent relEnv language discipline FreeTypeContext.empty [proc] binderType
        (objectFormation [proc]) binderInput binderOutput := by
  have typed : HasType language FreeTypeContext.empty [proc] binderInput binderType :=
    checkHasType_sound (by decide +kernel)
  have good : OpenPatternWellSorted language FreeTypeContext.empty [proc] binderType binderInput :=
    ⟨typed,by decide +kernel,by decide +kernel,typed.isWellScopedAt⟩
  have actual : reduceAt (CollectionLaws.declared language) [] language FreeTypeContext.empty [proc]
      binderInput binderType = binderOutput := by cbv
  refine ⟨good,actual,?_⟩
  simpa only [actual] using
    reduceAt_typed_equivalent (relEnv := relEnv) homogeneous authorized discipline []
      FreeTypeContext.empty binderInput good

/-- Actual declared nested-parameter evidence licenses the selected lexical
permutation at a data role. It keeps the unit-valued data and both copies of A. -/
theorem nested_data_lexical_typed_step (relEnv : Engine.RelationEnv)
    (discipline : ReferenceStep.EquationDiscipline) :
    PatternLexOrder.sortLex [b,z,a,a] = [a,a,b,z] ∧
      ReferenceStep.TypedStep relEnv language discipline FreeTypeContext.empty [] dataType
        (objectFormation []) (bag [b,z,a,a]) (bag [a,a,b,z]) := by
  have typed : HasType language FreeTypeContext.empty [] (bag [b,z,a,a]) dataType :=
    checkHasType_sound (by decide +kernel)
  have good : OpenPatternWellSorted language FreeTypeContext.empty [] dataType (bag [b,z,a,a]) :=
    ⟨typed,by decide +kernel,by decide +kernel,typed.isWellScopedAt⟩
  have site : ReferenceStep.CollectionLawSite language .hashBag [b,z,a,a] :=
    .inr ⟨wrapper,by decide +kernel,.simple "data" nestedType,by decide +kernel,
      proc,.element .here,FreeTypeContext.empty,[],typed⟩
  have actual : PatternLexOrder.sortLex [b,z,a,a] = [a,a,b,z] := by decide +kernel
  refine ⟨actual,?_⟩
  simpa only [actual, bag] using lexical_permutation_step (relEnv := relEnv) discipline rfl site good

/-- Same-context typing rules out replacing the result by an arrow-valued
object, even though that object has valid scope and binder metadata. -/
theorem wrong_sort_typed_path_rejected (relEnv : Engine.RelationEnv)
    (discipline : ReferenceStep.EquationDiscipline) :
    ¬ ReferenceStep.TypedEquivalent relEnv language discipline FreeTypeContext.empty [] proc
      (objectFormation []) tracedSource (.lambda none (.bvar 0)) := by
  intro path
  have target := path.formed_right (formed_iff_open.mpr traced_open)
  cases target.typed

/-- An escaping variable is not a well-typed endpoint of this closed fibre. -/
theorem escaping_typed_path_rejected (relEnv : Engine.RelationEnv)
    (discipline : ReferenceStep.EquationDiscipline) :
    ¬ ReferenceStep.TypedEquivalent relEnv language discipline FreeTypeContext.empty [] proc
      (objectFormation []) tracedSource (.bvar 0) := by
  intro path
  have target := path.formed_right (formed_iff_open.mpr traced_open)
  cases target.typed with
  | bvar selected => cases selected

/-- Correct endpoint types do not supply a missing unit declaration. -/
theorem wrong_unit_typed_path_rejected (relEnv : Engine.RelationEnv)
    (discipline : ReferenceStep.EquationDiscipline) :
    ¬ ReferenceStep.TypedEquivalent relEnv unlicensedLanguage discipline FreeTypeContext.empty [] proc
      (objectFormation []) unlicensedSource unlicensedTarget := by
  obtain ⟨_,_,_,_,_,_,refused⟩ := wrong_unit_source_authority relEnv
  intro path
  exact refused path.toDisciplined.toEquivalent

/-- Pending substitution has its existing raw source path. It is schema
syntax, so its nontrivial normalization is outside the object typed carrier. -/
theorem pending_substitution_typed_object_boundary (relEnv : Engine.RelationEnv)
    (discipline : ReferenceStep.EquationDiscipline) :
    ReferenceStep.OnePass.Equivalent relEnv language subSource subResult ∧
      ¬ ReferenceStep.TypedEquivalent relEnv language discipline FreeTypeContext.empty [proc] proc
        (objectFormation [proc]) subSource subResult := by
  refine ⟨(pending_substitution_scope relEnv).2.2.2.2,?_⟩
  intro path
  rcases path.ends with same | both
  · exact (by decide +kernel : subSource ≠ subResult) same
  · have impossible := both.1.object
    change false = true at impossible
    cases impossible


end Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

namespace Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

open Mettapedia.OSLF.MeTTaIL
open _root_.Mettapedia.OSLF.MeTTaIL.Syntax
open CollectionLaws CanonicalBags.RoleAware DerivedContexts
open Mettapedia.GSLT.LanguageDef.WellSorted
open WithAuthoredEquations.AlgebraFocus RoleAwareReadout TypedPaths

/-- Every mixed-trace visit has its actual typed original zipper, local
normalization path and original declaration index. Equal tokens stay separate
members of the already conserved physical visit list. -/
theorem mixed_visits_typed_readback (relEnv : Engine.RelationEnv)
    (discipline : ReferenceStep.EquationDiscipline) :
    ∀ origin ∈ actualTrace.visited, ∃ role, origin.expected = some role ∧
      TypedAt language FreeTypeContext.empty origin.source.original origin.source.context [] proc origin.bound role ∧
      ReferenceStep.TypedEquivalent relEnv language discipline FreeTypeContext.empty origin.bound role
        (objectFormation origin.bound) origin.source.original origin.source.value ∧
      ∀ index declaration, origin.declaration = some (index,declaration) → language.terms[index]? = some declaration := by
  intro origin member
  obtain ⟨role,expectedRead,selected,path,_⟩ :=
    reduceAtTagged_visit_typed_equivalent (relEnv := relEnv) homogeneous authorized discipline []
      FreeTypeContext.empty tracedSource traced_open member
  refine ⟨role,expectedRead,selected,path,?_⟩
  intro index declaration recorded
  exact reduceAtTagged_visits_declared _ _ _ _ _ traced_open.1 traced_open.2.2.1 member recorded

def nestedDataVisit : TypedOrigin :=
  ⟨⟨tracedData,[0],.apply "Box" [] .hole [bag [bag [a,a],z]],tracedData⟩,[],some nestedType,none⟩

/-- The actual inverse captures a nested data container at its data type.
The inner Z remains data; the recovered body is not silently given P. -/
theorem nested_data_capture_typed_readback (relEnv : Engine.RelationEnv)
    (discipline : ReferenceStep.EquationDiscipline) :
    nestedDataVisit ∈ actualTrace.visited ∧ nestedDataVisit.source.address = [0] ∧
      RuleBinding.recoverValue? [] 0 0 [] nestedDataVisit.source.value = some ⟨[],0,tracedData⟩ ∧
      Admissible language FreeTypeContext.empty [] nestedType tracedData := by
  have member : nestedDataVisit ∈ actualTrace.visited := by decide +kernel
  have recovered : RuleBinding.recoverValue? [] 0 0 [] nestedDataVisit.source.value = some ⟨[],0,tracedData⟩ := by decide +kernel
  obtain ⟨role,locals,expectedRead,boundRead,valueGood,readout⟩ :=
    reduceAtTagged_visit_capture_readout (relEnv := relEnv) homogeneous authorized discipline []
      FreeTypeContext.empty tracedSource traced_open member
  change some nestedType = some role at expectedRead
  cases Option.some.inj expectedRead
  change [] = locals ++ [] at boundRead
  simp only [List.append_nil] at boundRead
  subst locals
  have spine : RestAwareTyping.PartialSortedSpine [] [] [] := by
    constructor <;> simp
  have body := readout [] [] [] ⟨[],0,tracedData⟩ (by decide +kernel) spine recovered
  exact ⟨member,rfl,recovered,body.2.2⟩

def forgedTraceRoot : TypedOrigin := {actualTrace.root with declaration := some (3,wrapper)}

/-- A genuine original zipper does not validate a forged declaration header.
The actual traversal cannot publish this otherwise unchanged root record. -/
theorem wrong_declared_origin_rejected :
    TypedOrigin.Rooted tracedSource forgedTraceRoot ∧ forgedTraceRoot ∉ actualTrace.visited := by
  have rootMember : actualTrace.root ∈ actualTrace.visited := by decide +kernel
  have rooted := reduceAtTagged_original_points (CollectionLaws.declared language) [] language
    FreeTypeContext.empty tracedSource [] proc actualTrace.root rootMember
  refine ⟨rooted,?_⟩
  intro member
  have declared := reduceAtTagged_visits_declared (CollectionLaws.declared language) [] language
    FreeTypeContext.empty tracedSource traced_open.1 traced_open.2.2.1 member
    (show forgedTraceRoot.declaration = some (3,wrapper) from rfl)
  have refused : language.terms[3]? ≠ some wrapper := by decide +kernel
  exact refused declared


end Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

namespace Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

open Mettapedia.OSLF.MeTTaIL
open _root_.Mettapedia.OSLF.MeTTaIL.Syntax
open CollectionLaws CanonicalBags.RoleAware DerivedContexts
open Mettapedia.GSLT.LanguageDef.WellSorted EquationSemantics GeneralTypedOccurrence
open WithAuthoredEquations.AlgebraFocus RoleAwareReadout OutputSites

def mixedOutputEntries : List OutputOrigin :=
  (readOutput language [] proc actualTrace).getD []

/-- Exact original records are paired with their new output positions.
The nested data Z remains present, while the scalar unit and flattened
carrier remain separate original administrations. -/
theorem mixed_output_sites_and_account (relEnv : Engine.RelationEnv)
    (discipline : ReferenceStep.EquationDiscipline) :
    readOutput language [] proc actualTrace = some mixedOutputEntries ∧
      mixedOutputEntries.map (fun entry => entry.origin.source.address) =
        [[],[0],[0,0],[0,0,0],[0,0,1],[0,0,2],[1],[1,0,0],[1,0,1]] ∧
      mixedOutputEntries.map (fun entry => entry.site.address) =
        [[],[0],[0,0],[0,0,0],[0,0,1],[0,0,2],[1],[1,0],[1,1]] ∧
      (actualTrace).unitRemovals.map (fun event => event.origin.source.address) = [[1,1]] ∧
      (actualTrace).carrierRemovals.map (fun event => event.origin.source.address) = [[1,0]] ∧
      mixedOutputEntries[3]?.map (fun entry => entry.site.focus) = some z ∧
      ∀ entry ∈ mixedOutputEntries,
        Licensed language FreeTypeContext.empty GeneralTypedSites.OperationalPermissions.all [] proc (actualTrace).target entry.site ∧
        TypedAt language FreeTypeContext.empty entry.site.focus entry.site.context [] proc entry.site.focusBound entry.site.focusType ∧
        entry.site.context.fill entry.site.focus = (actualTrace).target ∧
        entry.site.address = GeneralTypedSites.contextAddress entry.site.context ∧ HeaderMatches entry := by
  have accepted : readOutput language [] proc actualTrace = some mixedOutputEntries := by decide +kernel
  refine ⟨accepted,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro entry member
  obtain ⟨licensed,metadata⟩ := reduceAtTagged_readOutput_supported (relEnv := relEnv)
    homogeneous authorized discipline [] FreeTypeContext.empty tracedSource traced_open mixedOutputEntries accepted entry member
  exact ⟨licensed,licensed.typedAt,licensed.source_eq,licensed.address_eq,metadata⟩

/-- The second output A has a new structural index. Substituting that
output address into its original source record is a false source origin. -/
theorem output_address_is_not_original_address :
    ∃ entry ∈ mixedOutputEntries, entry.site.address = [1,1] ∧
      entry.origin.source.address = [1,0,1] ∧ entry.site.focus = a ∧
      ¬ TypedOrigin.Rooted tracedSource
        {entry.origin with source := {entry.origin.source with address := entry.site.address}} := by
  let entry := mixedOutputEntries[8]'(by decide +kernel)
  have member : entry ∈ mixedOutputEntries := by decide +kernel
  refine ⟨entry,member,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro rooted
  have wrong := rooted.2
  change entry.site.address = GeneralTypedSites.contextAddress entry.origin.source.context at wrong
  have refused : entry.site.address ≠ GeneralTypedSites.contextAddress entry.origin.source.context := by decide +kernel
  exact refused wrong

def scopedOutputSource : Pattern :=
  .lambda none (.multiLambda 2 [] (bag [bag [.bvar 0,.bvar 3],z]))
def scopedOutputType : TypeExpr := .arrow proc (.arrow (.multiBinder proc) proc)
def scopedOutputTrace : TaggedReduction :=
  reduceAtTagged (CollectionLaws.declared language) [] language FreeTypeContext.empty
    [proc] scopedOutputSource scopedOutputType
def scopedOutputEntries : List OutputOrigin :=
  (readOutput language [proc] scopedOutputType scopedOutputTrace).getD []
private theorem scopedOutputGood :
    OpenPatternWellSorted language FreeTypeContext.empty [proc] scopedOutputType scopedOutputSource := by
  have typed : HasType language FreeTypeContext.empty [proc] scopedOutputSource scopedOutputType :=
    checkHasType_sound (by decide +kernel)
  exact ⟨typed,by decide +kernel,by decide +kernel,typed.isWellScopedAt⟩

/-- Actual output capture crosses one lambda, a two-variable binder and
an ambient variable. The nonempty increasing dependency spine is preserved. -/
theorem scoped_output_capture_readback (relEnv : Engine.RelationEnv)
    (discipline : ReferenceStep.EquationDiscipline) :
    readOutput language [proc] scopedOutputType scopedOutputTrace = some scopedOutputEntries ∧
      ∃ entry ∈ scopedOutputEntries,
        entry.site.focus = .bvar 0 ∧ entry.site.focusBound = [proc,proc,proc,proc] ∧
        RuleBinding.recoverValue? [proc,proc] 1 3 [.bvar 0,.bvar 2] entry.site.focus =
          some ⟨[proc,proc],1,.bvar 0⟩ ∧
        Admissible language FreeTypeContext.empty ([proc,proc] ++ [proc]) proc (.bvar 0) := by
  have accepted : readOutput language [proc] scopedOutputType scopedOutputTrace = some scopedOutputEntries := by decide +kernel
  let entry := scopedOutputEntries[3]'(by decide +kernel)
  have member : entry ∈ scopedOutputEntries := by decide +kernel
  have focusRead : entry.site.focus = .bvar 0 := by decide +kernel
  have boundRead : entry.site.focusBound = [proc,proc,proc,proc] := by decide +kernel
  have typeRead : entry.site.focusType = proc := by decide +kernel
  have recovered : RuleBinding.recoverValue? [proc,proc] 1 3 [.bvar 0,.bvar 2] entry.site.focus =
      some ⟨[proc,proc],1,.bvar 0⟩ := by decide +kernel
  obtain ⟨locals,prefixRead,_,readout⟩ := reduceAtTagged_readOutput_capture (relEnv := relEnv)
    homogeneous authorized discipline [] FreeTypeContext.empty scopedOutputSource scopedOutputGood scopedOutputEntries accepted member
  rw [boundRead] at prefixRead
  have prefixes : locals ++ [proc] = [proc,proc,proc] ++ [proc] := prefixRead.symm
  have localsEq := List.append_cancel_right prefixes
  subst locals
  have spine : RestAwareTyping.PartialSortedSpine [proc,proc] [proc,proc,proc] [0,2] := by
    constructor <;> decide +kernel
  have body := readout [proc,proc] [.bvar 0,.bvar 2] [0,2] ⟨[proc,proc],1,.bvar 0⟩
    (by decide +kernel) spine recovered
  rw [typeRead] at body
  exact ⟨accepted,entry,member,focusRead,boundRead,recovered,body.2.2⟩

def rootUnitTrace : TaggedReduction :=
  reduceAtTagged (CollectionLaws.declared language) [] language FreeTypeContext.empty [] z proc
def rootUnitEntries : List OutputOrigin :=
  (readOutput language [] proc rootUnitTrace).getD []
def unsupportedUnitPresentation : TaggedReduction :=
  let originalRoot := rootUnitTrace.root
  let presentedRoot : TypedOrigin := {originalRoot with source := {originalRoot.source with value := bag []}}
  {rootUnitTrace with
    target := bag []
    root := presentedRoot}

/-- The declared unit has a genuine empty-carrier equation, while the
actual reducer keeps a unit at its own root. The unit constructor record
cannot be reused as the empty carrier's declaration authority. -/
theorem unit_root_presentation_requires_output_declaration (relEnv : Engine.RelationEnv) :
    rootUnitTrace.target = z ∧ readOutput language [] proc rootUnitTrace = some rootUnitEntries ∧
      rootUnitEntries.map (fun entry => entry.origin.declaration) = [some (0,zero)] ∧
      ReferenceStep.OnePass.Equivalent relEnv language z (bag []) ∧
      readOutput language [] proc unsupportedUnitPresentation = none ∧
      zero ≠ carrier := by
  have emptyTyped : HasType language FreeTypeContext.empty [] (bag []) proc := checkHasType_sound (by decide +kernel)
  have declaredEmpty : DerivedInstance language (bag []) z :=
    .emptyUnit carrier_algebra rfl ⟨FreeTypeContext.empty,[],emptyTyped⟩
  have equation : ReferenceStep.OnePass.Equivalent relEnv language (bag []) z :=
    .rel _ _ (.inContext .hole (.inr declaredEmpty))
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,.symm _ _ equation,
    by decide +kernel,by decide +kernel⟩


end Mettapedia.GSLT.LanguageDef.BagNormalForm.RoleAwareSourceControls

end
