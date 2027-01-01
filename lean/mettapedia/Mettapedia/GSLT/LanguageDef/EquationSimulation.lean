module

public import Mettapedia.GSLT.LanguageDef.SymbolMapSimulation
public import Mettapedia.GSLT.LanguageDef.SchematicSignatureTransport
public import Mettapedia.GSLT.LanguageDef.CollectionAlgebraTransport
public import Mettapedia.GSLT.LanguageDef.ScopedMatchingMaps
public import Mettapedia.GSLT.LanguageDef.SymbolMapPlaces

/-!
# The static equivalence along a structural presentation morphism

`SymbolMapSimulation` carries one-step reduction along a structural
presentation morphism.  This module carries the static equivalence: every
generator of the equation theory of the source is sent to a generator of the
equation theory of the target, so equivalent patterns have equivalent images.

There are two kinds of generator.

* An instance of an authored equation.  The morphism sends the equation to an
  equation of the target, matching is carried by every map of symbols, and
  the premises are transported with the same evidence that transports the
  premises of a rewrite.
* A law derived from a collection declaration.  The complete declaration
  action transports its algebra metadata, including the unit constructor
  reference.  Permutation, deduplication, flattening, singleton and both unit
  laws therefore transport without a fixed-unit or injectivity assumption.

The evaluator with no external relation still requires preservation of its
built-in `"eq"` relation. The spelling of a unit can change along with its
declaration. `unit_transport` identifies the actual receiving declaration.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.EquationSimulation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.StructuralRenamingSemantics
open Mettapedia.GSLT.LanguageDef.StructuralSimulation
open Mettapedia.GSLT.LanguageDef.SymbolMapSimulation
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.StructuralMorphism
open Mettapedia.GSLT.LanguageDef.SymbolMapPlaces

/-! ## Instances of authored equations -/



section Declared

open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (Assignment matchRuleAt matchRuleWithAt reduct? instantiateAt?)
open Mettapedia.GSLT.LanguageDef.ScopedMatchingMaps (mapAssignment mapValue)

/-- The closed captures read through the map are the closed captures of the mapped assignment. -/
theorem closedRoot_map (symbols : LanguageDefSymbolMap) (captured : Assignment) :
    closedRoot (mapAssignment symbols captured) = mapBindings symbols (closedRoot captured) := by
  simp only [closedRoot, mapAssignment, mapBindings, List.filterMap_map, List.map_filterMap]
  congr 1
  funext entry
  by_cases closed : entry.2.dependencies = [] <;> simp [closed, mapValue]

/-- Closing premise outputs commutes with the map. -/
theorem mapAssignment_extendClosed (symbols : LanguageDefSymbolMap) (ambient : Nat) (captured : Assignment)
    (final : Bindings) :
    mapAssignment symbols (extendClosed ambient captured final) =
      extendClosed ambient (mapAssignment symbols captured) (mapBindings symbols final) := by
  have kept : (fun entry : String × Pattern =>
      (Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.lookup (mapAssignment symbols captured) entry.1).isNone) =
      fun entry => (Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.lookup captured entry.1).isNone := by
    funext entry
    rw [ScopedMatchingMaps.lookup_map, Option.isNone_map]
  unfold extendClosed
  rw [kept]
  simp [mapAssignment, mapBindings, List.filter_map, Function.comp_def, mapValue]

/-- **A declared instance maps to a declared instance of the image equation**, with its premises transported like
the premises of a rewrite. -/
theorem declaredInstanceAt_map_of_rewrites
    {symbols : LanguageDefSymbolMap} {base base' : BasePremiseEvaluator} {source target : LanguageDef.Source}
    (mapsRules : ∀ rule, List.Mem rule source.rewrites → List.Mem (mapRewriteRule symbols rule) target.rewrites)
    (mapsBaseResults : MapsBasePremiseResultsAt symbols base base' source target)
    {fuel ambient : Nat} {equation : Equation}
    {orientation : Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.Orientation} {left right : Pattern}
    (declared : DeclaredInstanceAt base source fuel ambient equation orientation left right) :
    DeclaredInstanceAt base' target fuel ambient (mapEquation symbols equation) orientation
      (mapPattern symbols left) (mapPattern symbols right) := by
  obtain ⟨spec, captured, final, bound, admitted, sourceScoped, matched, premises, applied, targetScoped⟩ :=
    declared
  have maps := ScopedMatchingMaps.orientedRule_maps symbols equation orientation
  refine ⟨mapRuleBindingSpec symbols spec, mapAssignment symbols captured, mapBindings symbols final,
    by rw [ScopedMatchingMaps.orientedRule_bindings_map, bound]; rfl,
    ScopedMatchingMaps.admittedFor_map symbols maps spec admitted,
    by rw [isWellScopedAt_mapPattern]; exact sourceScoped, ?_, ?_, ?_,
    by rw [isWellScopedAt_mapPattern]; exact targetScoped⟩
  · simp only [matchRuleAt, matchRuleWithAt, maps.left] at matched ⊢
    exact ScopedMatchingMaps.matchAt_map symbols maps spec ambient .left _ [] 0 [] left captured matched
  · rw [closedRoot_map]
    exact premisesAt_map_of_rewrites mapsRules mapsBaseResults premises
  · simp only [reduct?, instantiateAt?, maps.right] at applied ⊢
    rw [← mapAssignment_extendClosed]
    exact ScopedMatchingMaps.instantiate_map symbols maps spec ambient .right _ [] 0 _ right applied

end Declared

/-- A bounded instance of an authored equation maps to a bounded instance of
the image equation, in the same orientation and at the same depth. -/
theorem equationInstanceAt_map_of_rewrites
    {symbols : LanguageDefSymbolMap} {base base' : BasePremiseEvaluator}
    {source target : LanguageDef.Source}
    (mapsEquations : ∀ equation, List.Mem equation source.equations →
      List.Mem (mapEquation symbols equation) target.equations)
    (mapsRules : ∀ rule, List.Mem rule source.rewrites →
      List.Mem (mapRewriteRule symbols rule) target.rewrites)
    (mapsBaseResults : MapsBasePremiseResultsAt symbols base base' source target)
    {fuel : Nat} {left right : Pattern}
    (evidence : EquationInstanceAt base source fuel left right) :
    EquationInstanceAt base' target fuel
      (mapPattern symbols left) (mapPattern symbols right) := by
  cases evidence with
  | forward member raw matched premises built plain =>
      rename_i equation initial final
      refine EquationInstanceAt.forward
        (equation := mapEquation symbols equation)
        (initialBindings := mapBindings symbols initial)
        (finalBindings := mapBindings symbols final)
        (mapsEquations equation member) (by rw [readsRaw_mapEquation]; exact raw) ?_ ?_ ?_
        (by rw [keepsPlace_mapEquation]; exact plain)
      · exact mem_matchPattern_mapPattern symbols matched
      · exact premisesAt_map_of_rewrites mapsRules mapsBaseResults premises
      · show applyBindings (mapBindings symbols final)
          (mapPattern symbols equation.right) = _
        rw [applyBindings_mapPattern, built]
  | reverse member raw matched premises built plain =>
      rename_i equation initial final
      refine EquationInstanceAt.reverse
        (equation := mapEquation symbols equation)
        (initialBindings := mapBindings symbols initial)
        (finalBindings := mapBindings symbols final)
        (mapsEquations equation member) (by rw [readsRaw_mapEquation]; exact raw) ?_ ?_ ?_
        (by rw [keepsPlace_mapEquation]; exact plain)
      · exact mem_matchPattern_mapPattern symbols matched
      · exact premisesAt_map_of_rewrites mapsRules mapsBaseResults premises
      · show applyBindings (mapBindings symbols final)
          (mapPattern symbols equation.left) = _
        rw [applyBindings_mapPattern, built]
  | declared member notRaw produced =>
      exact EquationInstanceAt.declared (mapsEquations _ member)
        (by rw [readsRaw_mapEquation]; exact notRaw)
        (declaredInstanceAt_map_of_rewrites mapsRules mapsBaseResults produced)
  | moving member notPlain read matched premises built =>
      rename_i equation orientation initial final
      refine EquationInstanceAt.moving (equation := mapEquation symbols equation) (orientation := orientation)
        (initialBindings := mapBindings symbols initial) (finalBindings := mapBindings symbols final)
        (mapsEquations equation member) (by rw [keepsPlace_mapEquation]; exact notPlain)
        (by rw [readsOriented_mapEquation]; exact read) ?_ ?_ ?_
      · rw [orientedRule_mapEquation_left]
        exact mem_matchPattern_mapPattern symbols matched
      · exact premisesAt_map_of_rewrites mapsRules mapsBaseResults premises
      · have sites := CaptureScope.applyBindingsScoped_congr
          (captureSitesOf_map_alike symbols (Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule equation orientation).left equation.premises)
          (mapBindings symbols final) 0 (mapPattern symbols (Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule equation orientation).right)
        have mapped := CaptureScope.applyBindingsScoped_congr
          (first := mapPattern symbols (Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSitesOf (Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule equation orientation).left equation.premises))
          (second := Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSitesOf (Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule equation orientation).left equation.premises)
          (fun name => StructuralRenamingSemantics.captureDepth_mapPattern symbols name 0 _)
          (mapBindings symbols final) 0 (mapPattern symbols (Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule equation orientation).right)
        rw [← built, orientedRule_mapEquation_left, orientedRule_mapEquation_right,
          show (mapEquation symbols equation).premises = equation.premises.map (mapPremise symbols) from rfl, sites,
          ← mapped, StructuralRenamingSemantics.applyBindingsScoped_mapPattern]

/-- Bounded authored equation instances map along a structural morphism.
The premises use the same direct transport as rewrite premises. -/
theorem equationInstanceAt_map_of_structuralMorphism
    {base base' : BasePremiseEvaluator} {source target : ValidatedLanguageDef}
    (morphism : StructuralMorphism source target)
    (mapsBaseResults : MapsBasePremiseResults morphism.symbols base base')
    (baseMono : ∀ bindings premise result,
      result ∈ base' (mapLanguageDef morphism.symbols source.language)
          bindings premise →
        result ∈ base' target.language bindings premise)
    {fuel : Nat} {left right : Pattern}
    (evidence : EquationInstanceAt base source.language fuel left right) :
    EquationInstanceAt base' target.language fuel
      (mapPattern morphism.symbols left) (mapPattern morphism.symbols right) :=
  equationInstanceAt_map_of_rewrites morphism.mapsEquations morphism.mapsRewrites
    (mapsBaseResults.toTarget source.language target.language baseMono) evidence

/-- An instance of an authored equation maps to an instance of the image
equation. -/
theorem equationInstance_map_of_structuralMorphism
    {base base' : BasePremiseEvaluator} {source target : ValidatedLanguageDef}
    (morphism : StructuralMorphism source target)
    (mapsBaseResults : MapsBasePremiseResults morphism.symbols base base')
    (baseMono : ∀ bindings premise result,
      result ∈ base' (mapLanguageDef morphism.symbols source.language)
          bindings premise →
        result ∈ base' target.language bindings premise)
    {left right : Pattern}
    (evidence : EquationInstance base source.language left right) :
    EquationInstance base' target.language
      (mapPattern morphism.symbols left) (mapPattern morphism.symbols right) := by
  obtain ⟨fuel, bounded⟩ := evidence
  exact ⟨fuel, equationInstanceAt_map_of_structuralMorphism morphism mapsBaseResults baseMono
    bounded⟩

/-! ## Laws derived from collection declarations -/

/-- Sorting at a category maps to sorting at the image category. -/
theorem sortedAt_map_of_structuralMorphism {source target : ValidatedLanguageDef}
    (morphism : StructuralMorphism source target) {pattern : Pattern} {category : String}
    (sorted : SortedAt source.language pattern category) :
    SortedAt target.language (mapPattern morphism.symbols pattern)
      (morphism.symbols.sort category) := by
  obtain ⟨free, bound, typed⟩ := sorted
  exact ⟨free.map morphism.symbols, bound.map (mapTypeExpr morphism.symbols),
    typed.map morphism⟩

/-- A declared collection carrier maps to a declared collection carrier of the
same kind. -/
theorem collectionCarrierRule_map_of_structuralMorphism
    {source target : ValidatedLanguageDef} (morphism : StructuralMorphism source target)
    {rule : GrammarRule} {kind : CollType}
    (declaration : CollectionCarrierRule source.language rule kind) :
    CollectionCarrierRule target.language (mapGrammarRule morphism.symbols rule) kind where
  authored := morphism.mapsTerms rule declaration.authored
  selfSorted := by
    obtain ⟨parameterName, elementType, parameters⟩ := declaration.selfSorted
    exact ⟨parameterName, mapTypeExpr morphism.symbols elementType, by
      simp [mapGrammarRule, parameters, mapTermParam, mapTypeExpr]⟩

/-- A structural morphism preserves the selected parameter/type position and
its actual typed collection data, independently of bare representation. -/
theorem collectionTypedAt_map_of_structuralMorphism
    {source target : ValidatedLanguageDef} (morphism : StructuralMorphism source target)
    {rule : GrammarRule} {kind : CollType} {elements : List Pattern}
    (typed : CollectionTypedAt source.language rule kind elements) :
    CollectionTypedAt target.language (mapGrammarRule morphism.symbols rule) kind
      (elements.map (mapPattern morphism.symbols)) :=
  SchematicTransport.Terms.carrier (s := morphism.symbols) morphism.mapsTerms typed

/-- The constructor map fixes every unit that a collection algebra of the
language declares. -/
def FixesDeclaredUnits (symbols : LanguageDefSymbolMap) (language : LanguageDef.Source) : Prop :=
  ∀ rule ∈ language.terms, ∀ algebra, rule.algebra? = some algebra →
    ∀ unit, algebra.unit = some unit → symbols.constructor unit = unit

/-- A language whose constructors declare no collection algebra has no
declared unit to fix. -/
theorem fixesDeclaredUnits_of_no_algebra (symbols : LanguageDefSymbolMap)
    {language : LanguageDef.Source} (none : language.hasAlgebraDeclarations = false) :
    FixesDeclaredUnits symbols language := by
  intro rule membership algebra declared
  have absent := List.any_eq_false.mp none rule membership
  rw [declared] at absent
  simp at absent

/-- A constructor map that is the identity fixes every declared unit. -/
theorem fixesDeclaredUnits_of_constructor_id (symbols : LanguageDefSymbolMap)
    (language : LanguageDef.Source) (fixed : ∀ label, symbols.constructor label = label) :
    FixesDeclaredUnits symbols language :=
  fun _ _ _ _ unit _ => fixed unit

/-- A declaration map transports the complete algebra, including its unit.
No injectivity or fixed-unit condition is needed for this renamed law. -/
theorem algebraRule_transport_of_structuralMorphism
    {source target : ValidatedLanguageDef} (morphism : StructuralMorphism source target)
    {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra}
    (declaration : AlgebraRule source.language rule kind algebra) :
    AlgebraRule target.language (mapGrammarRule morphism.symbols rule) kind
      (mapCollectionAlgebra morphism.symbols.constructor algebra) :=
  SchematicTransport.Terms.algebra (s := morphism.symbols) morphism.mapsTerms declaration

/-- A declared unit maps to the unit of the transported operation.
The receiver contains a nullary declaration of that very sort and name. -/
theorem unit_transport
    {source target : ValidatedLanguageDef} (morphism : StructuralMorphism source target)
    {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra} {u : String}
    (declaration : AlgebraRule source.language rule kind algebra) (unit : algebra.unit = some u) :
    (mapGrammarRule morphism.symbols rule).algebra?.bind CollectionAlgebra.unit =
      some (morphism.symbols.constructor u) ∧
    ∃ r ∈ target.language.terms, r.label = morphism.symbols.constructor u ∧
      r.category = morphism.symbols.sort rule.category ∧ r.params = [] := by
  have mapped := algebraRule_transport_of_structuralMorphism morphism declaration
  have image : (mapCollectionAlgebra morphism.symbols.constructor algebra).unit =
      some (morphism.symbols.constructor u) := congrArg (Option.map morphism.symbols.constructor) unit
  exact ⟨by rw [mapped.declared,Option.bind_some]; exact image, mapped.unitAuthored _ image⟩

#print axioms unit_transport

/-- All declaration-derived laws survive complete signature transport,
including a renamed unit. Constructor injectivity is unnecessary. -/
theorem derivedInstance_transport_of_structuralMorphism
    {source target : ValidatedLanguageDef} (morphism : StructuralMorphism source target)
    {left right : Pattern} (derived : DerivedInstance source.language left right) :
    DerivedInstance target.language (mapPattern morphism.symbols left)
      (mapPattern morphism.symbols right) :=
  SchematicTransport.Terms.structural (s := morphism.symbols) morphism.mapsTerms derived

/-! ## The static equivalence -/

/-- A map preserving contextual equation generators preserves their least
equivalence closure.  The target equivalence pulls back to an equivalence on
the source, so Mathlib's closure elimination discharges the common law. -/
theorem equationEquiv_map_of_contextSteps {base base' : BasePremiseEvaluator}
    {source target : LanguageDef.Source} (mapping : Pattern → Pattern)
    (maps : ∀ {left right : Pattern}, EquationContextStep base source left right →
      EquationContextStep base' target (mapping left) (mapping right))
    {left right : Pattern} (equivalent : EquationEquiv base source left right) :
    EquationEquiv base' target (mapping left) (mapping right) :=
  Relation.EqvGen.eqvGen_le
    (r' := Function.onFun (Relation.EqvGen (EquationContextStep base' target)) mapping)
    (fun _ _ step => Relation.EqvGen.rel _ _ (maps step)) _ _ equivalent

/-- Forward transport of both contextual equations and primitive reduction
preserves a step modulo equations.  This law does not assume that the map is
injective, or that every target step has a source preimage. -/
theorem stepModuloEquations_map_of_contextSteps {base base' : BasePremiseEvaluator}
    {source target : LanguageDef.Source} (mapping : Pattern → Pattern)
    (mapsEquations : ∀ {left right : Pattern}, EquationContextStep base source left right →
      EquationContextStep base' target (mapping left) (mapping right))
    (mapsSteps : ∀ {left right : Pattern}, Step base source left right →
      Step base' target (mapping left) (mapping right))
    {left right : Pattern} (step : StepModuloEquations base source left right) :
    StepModuloEquations base' target (mapping left) (mapping right) := by
  obtain ⟨redex, contractum, before, primitive, after⟩ := step
  exact ⟨mapping redex, mapping contractum,
    equationEquiv_map_of_contextSteps mapping mapsEquations before,
    mapsSteps primitive, equationEquiv_map_of_contextSteps mapping mapsEquations after⟩

/-! ## Complete algebra transport -/

/-- Contextual equation generators transport with the whole declaration,
including renamed unit references. -/
theorem equationContextStep_transport_of_structuralMorphism
    {base base' : BasePremiseEvaluator} {source target : ValidatedLanguageDef}
    (morphism : StructuralMorphism source target)
    (mapsBaseResults : MapsBasePremiseResults morphism.symbols base base')
    (baseMono : ∀ bindings premise result,
      result ∈ base' (mapLanguageDef morphism.symbols source.language)
          bindings premise →
        result ∈ base' target.language bindings premise)
    {left right : Pattern}
    (step : EquationContextStep base source.language left right) :
    EquationContextStep base' target.language (mapPattern morphism.symbols left)
      (mapPattern morphism.symbols right) := by
  cases step with
  | inContext context generator =>
      rw [← CIGSLT.mapOneHoleContext_fill, ← CIGSLT.mapOneHoleContext_fill]
      refine EquationContextStep.inContext _ ?_
      rcases generator with authored | derived
      · exact Or.inl (equationInstance_map_of_structuralMorphism morphism mapsBaseResults
          baseMono authored)
      · exact Or.inr (derivedInstance_transport_of_structuralMorphism morphism derived)

/-- Static equivalence transports along a complete declaration map. -/
theorem equationEquiv_transport_of_structuralMorphism
    {base base' : BasePremiseEvaluator} {source target : ValidatedLanguageDef}
    (morphism : StructuralMorphism source target)
    (mapsBaseResults : MapsBasePremiseResults morphism.symbols base base')
    (baseMono : ∀ bindings premise result,
      result ∈ base' (mapLanguageDef morphism.symbols source.language)
          bindings premise →
        result ∈ base' target.language bindings premise)
    {left right : Pattern}
    (equivalent : EquationEquiv base source.language left right) :
    EquationEquiv base' target.language (mapPattern morphism.symbols left)
      (mapPattern morphism.symbols right) :=
  equationEquiv_map_of_contextSteps (mapPattern morphism.symbols)
    (equationContextStep_transport_of_structuralMorphism morphism mapsBaseResults baseMono)
    equivalent

/-- Reduction modulo equations transports with renamed collection units. -/
theorem stepModuloEquations_transport_of_structuralMorphism
    {base base' : BasePremiseEvaluator} {source target : ValidatedLanguageDef}
    (morphism : StructuralMorphism source target)
    (mapsBaseResults : MapsBasePremiseResults morphism.symbols base base')
    (baseMono : ∀ bindings premise result,
      result ∈ base' (mapLanguageDef morphism.symbols source.language)
          bindings premise →
        result ∈ base' target.language bindings premise)
    {left right : Pattern}
    (step : StepModuloEquations base source.language left right) :
    StepModuloEquations base' target.language (mapPattern morphism.symbols left)
      (mapPattern morphism.symbols right) :=
  stepModuloEquations_map_of_contextSteps (mapPattern morphism.symbols)
    (equationContextStep_transport_of_structuralMorphism morphism mapsBaseResults baseMono)
    (SymbolMapSimulation.step_map_of_structuralMorphism morphism mapsBaseResults baseMono) step

/-- With no external relation, contextual equations transport whenever the
built-in equality relation keeps its name. -/
theorem equationContextStep_transport_default {source target : ValidatedLanguageDef}
    (morphism : StructuralMorphism source target)
    (relationFixesEq : morphism.symbols.relation "eq" = "eq")
    {left right : Pattern}
    (step : EquationContextStep (engineBasePremises RelationEnv.empty) source.language
      left right) :
    EquationContextStep (engineBasePremises RelationEnv.empty) target.language
      (mapPattern morphism.symbols left) (mapPattern morphism.symbols right) :=
  equationContextStep_transport_of_structuralMorphism morphism
    (SymbolMapSimulation.engineBasePremises_empty_maps_results morphism.symbols relationFixesEq)
    (engineBasePremises_empty_mono _ _) step

/-- Complete declaration transport preserves static equivalence for the
empty external-relation evaluator. -/
theorem equationEquiv_transport_default {source target : ValidatedLanguageDef}
    (morphism : StructuralMorphism source target)
    (relationFixesEq : morphism.symbols.relation "eq" = "eq")
    {left right : Pattern}
    (equivalent : EquationEquiv (engineBasePremises RelationEnv.empty) source.language
      left right) :
    EquationEquiv (engineBasePremises RelationEnv.empty) target.language
      (mapPattern morphism.symbols left) (mapPattern morphism.symbols right) :=
  equationEquiv_transport_of_structuralMorphism morphism
    (SymbolMapSimulation.engineBasePremises_empty_maps_results morphism.symbols relationFixesEq)
    (engineBasePremises_empty_mono _ _) equivalent

/-- Complete declaration transport preserves reduction modulo equations
for the empty external-relation evaluator. -/
theorem stepModuloEquations_transport_default {source target : ValidatedLanguageDef}
    (morphism : StructuralMorphism source target)
    (relationFixesEq : morphism.symbols.relation "eq" = "eq")
    {left right : Pattern}
    (step : StepModuloEquations (engineBasePremises RelationEnv.empty) source.language
      left right) :
    StepModuloEquations (engineBasePremises RelationEnv.empty) target.language
      (mapPattern morphism.symbols left) (mapPattern morphism.symbols right) :=
  stepModuloEquations_transport_of_structuralMorphism morphism
    (SymbolMapSimulation.engineBasePremises_empty_maps_results morphism.symbols relationFixesEq)
    (engineBasePremises_empty_mono _ _) step

end Mettapedia.GSLT.LanguageDef.EquationSimulation

#print axioms Mettapedia.GSLT.LanguageDef.EquationSimulation.collectionTypedAt_map_of_structuralMorphism
