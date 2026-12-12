module

public import Mettapedia.GSLT.LanguageDef.Cost.Layer.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Widesubcategory

/-!
# The normalizer-indexed one-step Cost category

The generated Cost presentation has a forced declaration map: every source
symbol moves under its reserved Cost tag and every Cost apparatus symbol is
fixed.  Behavioral preservation is a separate semantic arrow law, just as it
is for ordinary `IGSLT.Morphism`s.

This file builds that action in layers.  It does not accept an output
`CIGSLT.Morphism` as data: the generated interactive map is constructed from
the source morphism, and later layers add only the irreducible laws
needed for reflection, selected-normalizer naturality, and canonical keys.
-/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef

open Mettapedia.GSLT
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.ConstructorCategory

private theorem typeDecl_ext {left right : TypeDecl}
    (names : left.name = right.name)
    (carriers : left.carrier = right.carrier) : left = right := by
  cases left
  cases right
  simp_all

namespace WrappableIGSLT.Morphism

/-- The declaration-derived Cost interaction map.  Its symbol action is
forced by `costLanguageDefSymbolMap`; the selected wrapped carrier, contact,
and funded rewrite are transported from their generated declarations. -/
def costWholeInteractive {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    InteractiveMorphism source.costWholeInteractivePresentation
      target.costWholeInteractivePresentation where
  structural := morphism.costWholeStructural
  mapsInteractingSort := by
    apply Subtype.ext
    change TypeDecl.mk
        ((costLanguageDefSymbolMap
          morphism.underlying.structural.structural.symbols).sort
            costWrappedSortName) .ast =
      TypeDecl.mk costWrappedSortName .ast
    rw [costLanguageDefSymbolMap_sort_wrapped]
  mapsContactConstructor := by
    apply Subtype.ext
    simp [costWholeInteractivePresentation, costWholeContactConstructor,
      costWholeStructural, StructuralMorphism.mapConstructor,
      costContactConstructor, mapGrammarRule, mapTermParam, mapTypeExpr,
      costContactConstructorName,
      costLanguageDefSymbolMap_constructor_apparatus]
  mapsInteractionRewrite := by
    apply Subtype.ext
    exact morphism.map_costWholeRedexRewrite

/-- The generated interactive action sends identity to identity. -/
@[simp]
theorem costWholeInteractive_id (source : WrappableIGSLT) :
    (WrappableIGSLT.Morphism.id source).costWholeInteractive =
      InteractiveMorphism.id source.costWholeInteractivePresentation := by
  apply InteractiveMorphism.ext
  apply StructuralMorphism.ext
  exact costLanguageDefSymbolMap_id

/-- The generated interactive action respects composition. -/
theorem costWholeInteractive_comp {first second third : WrappableIGSLT}
    (left : first.Morphism second) (right : second.Morphism third) :
    (WrappableIGSLT.Morphism.comp left right).costWholeInteractive =
      InteractiveMorphism.comp left.costWholeInteractive
        right.costWholeInteractive := by
  apply InteractiveMorphism.ext
  apply StructuralMorphism.ext
  exact costLanguageDefSymbolMap_comp
    left.underlying.structural.structural.symbols
    right.underlying.structural.structural.symbols

/-- The distinguished contact sort of the generated cut is the natural base
copy of the source contact sort. -/
theorem mapsCostCoreSort {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    morphism.costWholeStructural.mapSort
        source.costInteractionCut.coreContact.sort =
      target.costInteractionCut.coreContact.sort := by
  apply Subtype.ext
  apply typeDecl_ext
  · change (costLanguageDefSymbolMap
      morphism.underlying.structural.structural.symbols).sort
        (costBaseSortName source.cut.coreContact.sort.1.name) =
      costBaseSortName target.cut.coreContact.sort.1.name
    rw [costLanguageDefSymbolMap_sort_base]
    exact congrArg (fun name => costBaseSortName name)
      (congrArg TypeDecl.name
        (congrArg Subtype.val morphism.mapsCoreSort))
  · change source.cut.coreContact.sort.1.carrier =
      target.cut.coreContact.sort.1.carrier
    simpa [StructuralMorphism.mapSort, mapTypeDecl] using
      congrArg TypeDecl.carrier
        (congrArg Subtype.val morphism.mapsCoreSort)

/-- The distinguished contact constructor of the generated cut is the
natural base copy of the source contact constructor. -/
theorem mapsCostCoreContactConstructor {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    morphism.costWholeStructural.mapConstructor
        source.costInteractionCut.coreContact.constructor =
      target.costInteractionCut.coreContact.constructor := by
  apply Subtype.ext
  change mapGrammarRule
      (costLanguageDefSymbolMap
        morphism.underlying.structural.structural.symbols)
      (costBaseConstructor source.cut source.cut.coreContact.constructor.1) =
    costBaseConstructor target.cut target.cut.coreContact.constructor.1
  rw [morphism.mapGrammarRule_costBaseConstructor]
  rw [show mapGrammarRule
      morphism.underlying.structural.structural.symbols
      source.cut.coreContact.constructor.1 =
        target.cut.coreContact.constructor.1 from
    congrArg Subtype.val morphism.mapsCoreContactConstructor]

/-- The generated cut core is natural under the forced Cost symbol action. -/
theorem mapsCostCorePattern {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    mapPattern morphism.costWholeStructural.symbols
        source.costInteractionCut.sourceShape.core =
      target.costInteractionCut.sourceShape.core := by
  change mapPattern
      (costLanguageDefSymbolMap
        morphism.underlying.structural.structural.symbols)
      source.costBaseInteractionCore = target.costBaseInteractionCore
  exact morphism.map_costBaseInteractionCore

/-- The generated whole-redex envelope is natural independently of the
pattern plugged into its hole. -/
theorem mapsCostSourceEnvelope {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    CIGSLT.mapOneHoleContext morphism.costWholeStructural.symbols
        source.costInteractionCut.sourceShape.envelope =
      target.costInteractionCut.sourceShape.envelope := by
  change CIGSLT.mapOneHoleContext
      (costLanguageDefSymbolMap
        morphism.underlying.structural.structural.symbols)
      source.costWholeRedexEnvelope = target.costWholeRedexEnvelope
  exact morphism.map_costWholeRedexEnvelope

/-- Base transport of an operand schema is natural under a map of wrappable
theories. -/
theorem mapCostBaseSchemaPattern {source target : WrappableIGSLT}
    (morphism : source.Morphism target) (pattern : Pattern) :
    mapPattern morphism.costWholeStructural.symbols
        (costBaseSchemaPattern pattern) =
      costBaseSchemaPattern
        (mapPattern morphism.underlying.structural.structural.symbols
          pattern) := by
  unfold costBaseSchemaPattern
  rw [mapPattern_mapPatternSchemaNames]
  apply congrArg (mapPatternSchemaNames costSourceSchemaName)
  change mapPattern
      (costLanguageDefSymbolMap
        morphism.underlying.structural.structural.symbols)
      (mapPattern costBaseLanguageDefSymbolMap pattern) = _
  exact mapPattern_costBasePresentation_natural _ _

/-- The generated program introduction is the natural base copy of the
selected source introduction. -/
theorem mapsCostProgramConstructor {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    morphism.costWholeStructural.mapConstructor
        source.costInteractionCut.program.constructor =
      target.costInteractionCut.program.constructor := by
  apply Subtype.ext
  rw [costInteractionCut_program_constructor,
    costInteractionCut_program_constructor]
  change mapGrammarRule morphism.costWholeStructural.symbols
      (costBaseConstructor source.cut source.cut.program.constructor.1) =
    costBaseConstructor target.cut target.cut.program.constructor.1
  change mapGrammarRule
      (costLanguageDefSymbolMap
        morphism.underlying.structural.structural.symbols)
      (costBaseConstructor source.cut source.cut.program.constructor.1) = _
  rw [morphism.mapGrammarRule_costBaseConstructor]
  rw [show mapGrammarRule
      morphism.underlying.structural.structural.symbols
      source.cut.program.constructor.1 = target.cut.program.constructor.1 from
    congrArg Subtype.val morphism.mapsProgramConstructor]

/-- The generated environment introduction is natural for the same reason. -/
theorem mapsCostEnvironmentConstructor {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    morphism.costWholeStructural.mapConstructor
        source.costInteractionCut.environment.constructor =
      target.costInteractionCut.environment.constructor := by
  apply Subtype.ext
  rw [costInteractionCut_environment_constructor,
    costInteractionCut_environment_constructor]
  change mapGrammarRule morphism.costWholeStructural.symbols
      (costBaseConstructor source.cut source.cut.environment.constructor.1) =
    costBaseConstructor target.cut target.cut.environment.constructor.1
  change mapGrammarRule
      (costLanguageDefSymbolMap
        morphism.underlying.structural.structural.symbols)
      (costBaseConstructor source.cut source.cut.environment.constructor.1) = _
  rw [morphism.mapGrammarRule_costBaseConstructor]
  rw [show mapGrammarRule
      morphism.underlying.structural.structural.symbols
      source.cut.environment.constructor.1 =
        target.cut.environment.constructor.1 from
    congrArg Subtype.val morphism.mapsEnvironmentConstructor]

theorem mapsCostProgramSchema {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    mapPattern morphism.costWholeStructural.symbols
        source.costInteractionCut.program.schemaTerm =
      target.costInteractionCut.program.schemaTerm := by
  change mapPattern morphism.costWholeStructural.symbols
      source.costProgramOperand.schemaTerm = target.costProgramOperand.schemaTerm
  rw [costProgramOperand_schemaTerm, costProgramOperand_schemaTerm,
    morphism.mapCostBaseSchemaPattern, morphism.mapsProgramSchema]

theorem mapsCostEnvironmentSchema {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    mapPattern morphism.costWholeStructural.symbols
        source.costInteractionCut.environment.schemaTerm =
      target.costInteractionCut.environment.schemaTerm := by
  change mapPattern morphism.costWholeStructural.symbols
      source.costEnvironmentOperand.schemaTerm =
        target.costEnvironmentOperand.schemaTerm
  rw [costEnvironmentOperand_schemaTerm,
    costEnvironmentOperand_schemaTerm,
    morphism.mapCostBaseSchemaPattern, morphism.mapsEnvironmentSchema]

theorem mapsCostProgramContinuation {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    mapPattern morphism.costWholeStructural.symbols
        source.costInteractionCut.program.continuationPattern =
      target.costInteractionCut.program.continuationPattern := by
  change mapPattern morphism.costWholeStructural.symbols
      source.costProgramOperand.continuationPattern =
        target.costProgramOperand.continuationPattern
  rw [costProgramOperand_continuationPattern,
    costProgramOperand_continuationPattern,
    morphism.mapCostBaseSchemaPattern, morphism.mapsProgramContinuation]

theorem mapsCostEnvironmentContinuation {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    mapPattern morphism.costWholeStructural.symbols
        source.costInteractionCut.environment.continuationPattern =
      target.costInteractionCut.environment.continuationPattern := by
  change mapPattern morphism.costWholeStructural.symbols
      source.costEnvironmentOperand.continuationPattern =
        target.costEnvironmentOperand.continuationPattern
  rw [costEnvironmentOperand_continuationPattern,
    costEnvironmentOperand_continuationPattern,
    morphism.mapCostBaseSchemaPattern, morphism.mapsEnvironmentContinuation]

theorem reflectsCostInteractingSort {source target : WrappableIGSLT}
    (morphism : source.Morphism target) (sourceSort : String)
    (mapped : morphism.costWholeStructural.symbols.sort sourceSort =
      target.costIGSLT.presentation.interactingSort.1.name) :
    sourceSort = source.costIGSLT.presentation.interactingSort.1.name := by
  change (costLanguageDefSymbolMap
      morphism.underlying.structural.structural.symbols).sort sourceSort =
    costWrappedSortName at mapped
  exact (costLanguageDefSymbolMap_sort_eq_wrapped_iff _ _).mp mapped

theorem mapsCostProgramContinuationIndex {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    source.costInteractionCut.program.continuation.index =
      target.costInteractionCut.program.continuation.index := by
  rw [costInteractionCut_program_continuation_index,
    costInteractionCut_program_continuation_index]
  exact morphism.mapsProgramContinuationIndex

theorem mapsCostEnvironmentContinuationIndex {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    source.costInteractionCut.environment.continuation.index =
      target.costInteractionCut.environment.continuation.index := by
  rw [costInteractionCut_environment_continuation_index,
    costInteractionCut_environment_continuation_index]
  exact morphism.mapsEnvironmentContinuationIndex

theorem mapsCostProgramKind {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    source.costInteractionCut.program.kind =
      target.costInteractionCut.program.kind := by
  change source.costProgramOperand.kind = target.costProgramOperand.kind
  rw [costProgramOperand_kind, costProgramOperand_kind]
  exact morphism.mapsProgramKind

theorem mapsCostEnvironmentKind {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    source.costInteractionCut.environment.kind =
      target.costInteractionCut.environment.kind := by
  change source.costEnvironmentOperand.kind = target.costEnvironmentOperand.kind
  rw [costEnvironmentOperand_kind, costEnvironmentOperand_kind]
  exact morphism.mapsEnvironmentKind

theorem mapsCostProgramSubject {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    CIGSLT.mapOptionalPattern morphism.costWholeStructural.symbols
        source.costInteractionCut.program.subject.pattern =
      target.costInteractionCut.program.subject.pattern := by
  change CIGSLT.mapOptionalPattern morphism.costWholeStructural.symbols
      source.costProgramOperand.subject.pattern =
    target.costProgramOperand.subject.pattern
  simp [CIGSLT.mapOptionalPattern]

theorem mapsCostEnvironmentSubject {source target : WrappableIGSLT}
    (morphism : source.Morphism target) :
    CIGSLT.mapOptionalPattern morphism.costWholeStructural.symbols
        source.costInteractionCut.environment.subject.pattern =
      target.costInteractionCut.environment.subject.pattern := by
  change CIGSLT.mapOptionalPattern morphism.costWholeStructural.symbols
      source.costEnvironmentOperand.subject.pattern =
    target.costEnvironmentOperand.subject.pattern
  simp [CIGSLT.mapOptionalPattern]

end WrappableIGSLT.Morphism

/-- The irreducible behavioral condition for lifting a morphism of wrappable
theories through the generated Cost iGSLT.  The term action is not supplied: it
is the structural action forced by
`WrappableIGSLT.Morphism.costWholeInteractive`. -/
def CostGeneratedBisimPreserving {source target : WrappableIGSLT}
    (morphism : source.Morphism target) : Prop :=
  ∀ {left right : source.costIGSLT.presentation.Term},
    source.costIGSLT.toGSLT.Bisimilar left right →
      target.costIGSLT.toGSLT.Bisimilar
        (IGSLT.mapClosedTerm morphism.costWholeInteractive left)
        (IGSLT.mapClosedTerm morphism.costWholeInteractive right)

/-- Preservation of the generated Cost quotation boundaries.  As for an
ordinary morphism of wrappable theories, this is stronger than declaration
membership: the target may contain additional reflective presentations, so
scope safety must hold against the entire target profile. -/
def CostGeneratedReflectiveScopePreserving {source target : WrappableIGSLT}
    (morphism : source.Morphism target) : Prop :=
  ∀ {depth pattern},
    ReflectiveWellSorted.ReflectiveScopeSafeAt
        source.costWholeReflectionProfile depth pattern →
      ReflectiveWellSorted.ReflectiveScopeSafeAt
        target.costWholeReflectionProfile depth
        (mapPattern
          (costLanguageDefSymbolMap
            morphism.underlying.structural.structural.symbols)
          pattern)

namespace WrappableIGSLT.Morphism

/-- Map one typed open term of the generated Cost presentation. -/
def mapCostOpenTerm {source target : WrappableIGSLT}
    (morphism : source.Morphism target)
    (scope : CostGeneratedReflectiveScopePreserving morphism)
    {free bound sort}
    (term : ReflectiveWellSorted.OpenTerm source.costWholeReflectionProfile
      source.costWholeLanguage free bound sort) :
    ReflectiveWellSorted.OpenTerm target.costWholeReflectionProfile
      target.costWholeLanguage
      (free.map morphism.costWholeStructural.symbols)
      (bound.map (mapTypeExpr morphism.costWholeStructural.symbols))
      (WellSorted.mapLangSort morphism.costWholeStructural sort) :=
  term.map morphism.costWholeStructural scope

/-- A Cost-behavior-preserving map of wrappable theories induces the exact
generated iGSLT morphism.  Only the semantic preservation proof is additional;
the interactive declaration map was constructed above. -/
def costIGSLTMorphism {source target : WrappableIGSLT}
    (morphism : source.Morphism target)
    (preserves : CostGeneratedBisimPreserving morphism) :
    IGSLT.Morphism source.costIGSLT target.costIGSLT where
  structural := morphism.costWholeInteractive
  preservesBisim := preserves

end WrappableIGSLT.Morphism

namespace CostGeneratedBisimPreserving

/-- Identity satisfies the generated behavioral obligation. -/
theorem id (source : WrappableIGSLT) :
    CostGeneratedBisimPreserving (WrappableIGSLT.Morphism.id source) := by
  intro left right equivalent
  rw [WrappableIGSLT.Morphism.costWholeInteractive_id]
  simpa [IGSLT.mapClosedTerm, InteractiveMorphism.id,
    StructuralMorphism.id, mapPattern_id] using equivalent

/-- Generated behavioral preservation is closed under composition. -/
theorem comp {first second third : WrappableIGSLT}
    {left : first.Morphism second} {right : second.Morphism third}
    (leftPreserves : CostGeneratedBisimPreserving left)
    (rightPreserves : CostGeneratedBisimPreserving right) :
    CostGeneratedBisimPreserving (WrappableIGSLT.Morphism.comp left right) := by
  intro source target equivalent
  rw [WrappableIGSLT.Morphism.costWholeInteractive_comp]
  exact (IGSLT.Morphism.comp
    (left.costIGSLTMorphism leftPreserves)
    (right.costIGSLTMorphism rightPreserves)).preservesBisim equivalent

end CostGeneratedBisimPreserving

namespace CostGeneratedReflectiveScopePreserving

/-- Identity preserves every generated Cost quotation boundary. -/
theorem id (source : WrappableIGSLT) :
    CostGeneratedReflectiveScopePreserving (WrappableIGSLT.Morphism.id source) := by
  intro depth pattern safe
  change ReflectiveWellSorted.ReflectiveScopeSafeAt
    source.costWholeReflectionProfile depth
      (mapPattern (costLanguageDefSymbolMap LanguageDefSymbolMap.id) pattern)
  rw [costLanguageDefSymbolMap_id, mapPattern_id]
  exact safe

/-- Generated Cost quotation-boundary preservation composes. -/
theorem comp {first second third : WrappableIGSLT}
    {left : first.Morphism second} {right : second.Morphism third}
    (leftPreserves : CostGeneratedReflectiveScopePreserving left)
    (rightPreserves : CostGeneratedReflectiveScopePreserving right) :
    CostGeneratedReflectiveScopePreserving
      (WrappableIGSLT.Morphism.comp left right) := by
  intro depth pattern safe
  have firstSafe := leftPreserves safe
  have secondSafe := rightPreserves firstSafe
  change ReflectiveWellSorted.ReflectiveScopeSafeAt
    third.costWholeReflectionProfile depth
      (mapPattern
        (costLanguageDefSymbolMap
          (left.underlying.structural.structural.symbols.comp
            right.underlying.structural.structural.symbols)) pattern)
  rw [costLanguageDefSymbolMap_comp, mapPattern_comp]
  exact secondSafe

end CostGeneratedReflectiveScopePreserving

namespace WrappableIGSLT.Morphism

/-- The semantic laws under which the Cost image of a morphism of wrappable
theories is a morphism of the Cost images.  The declaration-derived
construction does not force them: the first two concern the generated
behaviour and quotation scope, the other three the generated cut. -/
structure CostLaws {source target : WrappableIGSLT}
    (morphism : source.Morphism target) : Prop where
  preservesGeneratedBisim : CostGeneratedBisimPreserving morphism
  preservesGeneratedReflectiveScope :
    CostGeneratedReflectiveScopePreserving morphism
  reflectsGeneratedProgramConstructor : ∀ constructor,
    mapGrammarRule
        (costLanguageDefSymbolMap morphism.underlying.structural.structural.symbols)
        constructor = target.costInteractionCut.program.constructor.1 →
      constructor = source.costInteractionCut.program.constructor.1
  reflectsGeneratedEnvironmentConstructor : ∀ constructor,
    mapGrammarRule
        (costLanguageDefSymbolMap morphism.underlying.structural.structural.symbols)
        constructor = target.costInteractionCut.environment.constructor.1 →
      constructor = source.costInteractionCut.environment.constructor.1
  mapsGeneratedWrappedLabelMembership : ∀ sourceLabel,
    (costLanguageDefSymbolMap
        morphism.underlying.structural.structural.symbols).constructor
          sourceLabel ∈ target.costContinuationRetyping.wrappedLabels ↔
      sourceLabel ∈ source.costContinuationRetyping.wrappedLabels

namespace CostLaws

/-- The identity satisfies the laws. -/
theorem id (source : WrappableIGSLT) : (Morphism.id source).CostLaws where
  preservesGeneratedBisim := CostGeneratedBisimPreserving.id _
  preservesGeneratedReflectiveScope :=
    CostGeneratedReflectiveScopePreserving.id _
  reflectsGeneratedProgramConstructor := by
    intro constructor equality
    change mapGrammarRule
      (costLanguageDefSymbolMap LanguageDefSymbolMap.id) constructor = _
        at equality
    rw [costLanguageDefSymbolMap_id, mapGrammarRule_id] at equality
    exact equality
  reflectsGeneratedEnvironmentConstructor := by
    intro constructor equality
    change mapGrammarRule
      (costLanguageDefSymbolMap LanguageDefSymbolMap.id) constructor = _
        at equality
    rw [costLanguageDefSymbolMap_id, mapGrammarRule_id] at equality
    exact equality
  mapsGeneratedWrappedLabelMembership := by
    intro sourceLabel
    change (costLanguageDefSymbolMap LanguageDefSymbolMap.id).constructor
        sourceLabel ∈ _ ↔ sourceLabel ∈ _
    rw [costLanguageDefSymbolMap_id]
    rfl

/-- The laws are closed under composition. -/
theorem comp {first second third : WrappableIGSLT}
    {left : first.Morphism second} {right : second.Morphism third}
    (leftLaws : left.CostLaws) (rightLaws : right.CostLaws) :
    (Morphism.comp left right).CostLaws where
  preservesGeneratedBisim := CostGeneratedBisimPreserving.comp
    leftLaws.preservesGeneratedBisim rightLaws.preservesGeneratedBisim
  preservesGeneratedReflectiveScope :=
    CostGeneratedReflectiveScopePreserving.comp
      leftLaws.preservesGeneratedReflectiveScope
      rightLaws.preservesGeneratedReflectiveScope
  reflectsGeneratedProgramConstructor := by
    intro constructor equality
    change mapGrammarRule
        (costLanguageDefSymbolMap
          (left.underlying.structural.structural.symbols.comp
            right.underlying.structural.structural.symbols))
        constructor = _ at equality
    rw [costLanguageDefSymbolMap_comp, mapGrammarRule_comp] at equality
    exact leftLaws.reflectsGeneratedProgramConstructor constructor
      (rightLaws.reflectsGeneratedProgramConstructor _ equality)
  reflectsGeneratedEnvironmentConstructor := by
    intro constructor equality
    change mapGrammarRule
        (costLanguageDefSymbolMap
          (left.underlying.structural.structural.symbols.comp
            right.underlying.structural.structural.symbols))
        constructor = _ at equality
    rw [costLanguageDefSymbolMap_comp, mapGrammarRule_comp] at equality
    exact leftLaws.reflectsGeneratedEnvironmentConstructor constructor
      (rightLaws.reflectsGeneratedEnvironmentConstructor _ equality)
  mapsGeneratedWrappedLabelMembership := by
    intro sourceLabel
    change (costLanguageDefSymbolMap
        (left.underlying.structural.structural.symbols.comp
          right.underlying.structural.structural.symbols)).constructor
          sourceLabel ∈ _ ↔ sourceLabel ∈ _
    rw [costLanguageDefSymbolMap_comp]
    change (costLanguageDefSymbolMap
        right.underlying.structural.structural.symbols).constructor
          ((costLanguageDefSymbolMap
            left.underlying.structural.structural.symbols).constructor
              sourceLabel) ∈ _ ↔ sourceLabel ∈ _
    rw [rightLaws.mapsGeneratedWrappedLabelMembership,
      leftLaws.mapsGeneratedWrappedLabelMembership]

end CostLaws

/-- **The Cost image of a lawful morphism of wrappable theories.**  Every
field is the structural action forced by the Cost symbol map; the laws supply
only what that action cannot derive. -/
def cost {source target : WrappableIGSLT} (morphism : source.Morphism target)
    (laws : morphism.CostLaws) : source.cost.Morphism target.cost where
  underlying := morphism.costIGSLTMorphism
    laws.preservesGeneratedBisim
  reflectionSymbols :=
    (costReflectiveSymbols morphism.reflectiveSymbols).reflection
  mapsReflectivePresentations := by
    intro declaration membership
    exact morphism.mapsCostStaticReflectivePresentations
      declaration membership
  mapsReflectiveRules := by
    intro declaration membership
    exact morphism.mapsCostInteractionReflectiveRules
      declaration membership
  mapsReflectiveScope := laws.preservesGeneratedReflectiveScope
  mapsCoreSort := morphism.mapsCostCoreSort
  mapsCoreContactConstructor :=
    morphism.mapsCostCoreContactConstructor
  mapsCorePattern := morphism.mapsCostCorePattern
  mapsSourceEnvelope := morphism.mapsCostSourceEnvelope
  reflectsInteractingSort :=
    morphism.reflectsCostInteractingSort
  mapsWrappedLabelMembership := laws.mapsGeneratedWrappedLabelMembership
  reflectsProgramConstructor := laws.reflectsGeneratedProgramConstructor
  reflectsEnvironmentConstructor :=
    laws.reflectsGeneratedEnvironmentConstructor
  mapsProgramConstructor := morphism.mapsCostProgramConstructor
  mapsEnvironmentConstructor :=
    morphism.mapsCostEnvironmentConstructor
  mapsProgramContinuationIndex :=
    morphism.mapsCostProgramContinuationIndex
  mapsEnvironmentContinuationIndex :=
    morphism.mapsCostEnvironmentContinuationIndex
  mapsProgramKind := morphism.mapsCostProgramKind
  mapsEnvironmentKind := morphism.mapsCostEnvironmentKind
  mapsProgramSchema := morphism.mapsCostProgramSchema
  mapsEnvironmentSchema := morphism.mapsCostEnvironmentSchema
  mapsProgramContinuation :=
    morphism.mapsCostProgramContinuation
  mapsEnvironmentContinuation :=
    morphism.mapsCostEnvironmentContinuation
  mapsProgramSubject := morphism.mapsCostProgramSubject
  mapsEnvironmentSubject := morphism.mapsCostEnvironmentSubject

/-- Cost sends the identity to the identity. -/
@[simp]
theorem cost_id (source : WrappableIGSLT) :
    (Morphism.id source).cost (CostLaws.id source) = Morphism.id source.cost := by
  apply Morphism.ext
  · apply IGSLT.Morphism.ext
    exact costWholeInteractive_id source
  · change (costReflectiveSymbols
        ReflectionExtension.ReflectiveSymbols.id).reflection =
      ReflectionExtension.ReflectionSymbols.id
    exact congrArg ReflectionExtension.ReflectiveSymbols.reflection
      costReflectiveSymbols_id

/-- Cost sends a composite to the composite of the images. -/
theorem cost_comp {first second third : WrappableIGSLT}
    {left : first.Morphism second} {right : second.Morphism third}
    (leftLaws : left.CostLaws) (rightLaws : right.CostLaws) :
    (Morphism.comp left right).cost (CostLaws.comp leftLaws rightLaws) =
      Morphism.comp (left.cost leftLaws) (right.cost rightLaws) := by
  apply Morphism.ext
  · apply IGSLT.Morphism.ext
    exact costWholeInteractive_comp left right
  · change (costReflectiveSymbols
        (left.reflectiveSymbols.comp right.reflectiveSymbols)).reflection =
      ((costReflectiveSymbols left.reflectiveSymbols).reflection.comp
        (costReflectiveSymbols right.reflectiveSymbols).reflection)
    exact congrArg ReflectionExtension.ReflectiveSymbols.reflection
      (costReflectiveSymbols_comp left.reflectiveSymbols right.reflectiveSymbols)

end WrappableIGSLT.Morphism

namespace WrappableIGSLT

/-- The morphisms of wrappable theories that satisfy the Cost laws. -/
def costLawful : CategoryTheory.MorphismProperty WrappableIGSLT :=
  fun _ _ morphism => Morphism.CostLaws morphism

instance : costLawful.IsMultiplicative where
  id_mem source := Morphism.CostLaws.id source
  comp_mem _ _ leftLaws rightLaws := Morphism.CostLaws.comp leftLaws rightLaws

/-- **Cost is a functor** from the wrappable interactive GSLTs with their
Cost-lawful morphisms to the wrappable interactive GSLTs.  Whether the image
of a lawful morphism is again lawful is not claimed. -/
def costFunctor :
    CategoryTheory.Functor (CategoryTheory.WideSubcategory costLawful) WrappableIGSLT where
  obj source := source.obj.cost
  map morphism := Morphism.cost morphism.hom morphism.property
  map_id source := Morphism.cost_id source.obj
  map_comp left right := Morphism.cost_comp left.property right.property

end WrappableIGSLT

/-- Fibrewise semiconjugacy of two selected Cost normalizers along a generated
structural map.  This is the exact square needed for the `mapsOpenCanonical`
field of the eventual continued Cost morphism. -/
def Cost.Normalizer.Semiconj {source target : CIGSLT}
    (morphism : source.Morphism target)
    (scope : CostGeneratedReflectiveScopePreserving morphism.toMorphism)
    (sourceNormalizer : CostOpenNormalizer source)
    (targetNormalizer : CostOpenNormalizer target) : Prop :=
  ∀ {free : WellSorted.FreeTypeContext} {bound : List TypeExpr}
    {sort : LangSort source.costWholeLanguage},
    Function.Semiconj
      (fun term : ReflectiveWellSorted.OpenTerm
          source.costWholeReflectionProfile source.costWholeLanguage
          free bound sort => morphism.mapCostOpenTerm scope term)
      (fun term => sourceNormalizer term)
      (fun term => targetNormalizer term)

/-- Semantic laws on a source continued morphism that are not forced by the
declaration-derived Cost construction.

No output map is stored.  Generated behavior and reflection are properties
of the forced Cost symbol action; `normalizerSemiconj` relates the two
normalizers carried by the endpoint objects; `quoteFaithful` is the exact
canonical-key condition required by a continued morphism. -/
structure Cost.Layer.Hom.CompactMapLaws
    (source target : Cost.Layer)
    (underlying : OrderedCIGSLT.Morphism source.source target.source) : Prop
    extends underlying.underlying.toMorphism.CostLaws where
  normalizerSemiconj :
    Cost.Normalizer.Semiconj underlying.underlying
      preservesGeneratedReflectiveScope source.normalizeOpen
        target.normalizeOpen
  quoteFaithful : Function.Injective
    (fun key : source.compactOutput.toCIGSLT.CanonicalKey =>
      mapPattern
        (costLanguageDefSymbolMap
          underlying.underlying.underlying.structural.structural.symbols)
        key.1.1)

namespace Cost.Layer.Hom.CompactMapLaws

/-- Identity satisfies every generated Cost arrow law.  Normalizer
naturality is inherited from the checked continued identity on the selected
compact output. -/
theorem id (source : Cost.Layer) :
    Cost.Layer.Hom.CompactMapLaws source source
      (OrderedCIGSLT.Morphism.id source.source) where
  toCostLaws := WrappableIGSLT.Morphism.CostLaws.id _
  normalizerSemiconj := by
    intro free bound sort term
    symm
    let structural :=
      (OrderedCIGSLT.Morphism.id source.source).underlying.costWholeStructural
    have symbolsIdentity : structural.symbols = LanguageDefSymbolMap.id := by
      exact costLanguageDefSymbolMap_id
    have freeEquality : free = free.map structural.symbols := by
      rw [symbolsIdentity]
      exact (WellSorted.FreeTypeContext.map_id free).symm
    have boundEquality :
        bound = bound.map (mapTypeExpr structural.symbols) := by
      rw [symbolsIdentity]
      symm
      calc
        bound.map (mapTypeExpr LanguageDefSymbolMap.id) =
            bound.map _root_.id := by
          apply List.map_congr_left
          intro type membership
          exact mapTypeExpr_id type
        _ = bound := List.map_id bound
    have sortEquality : sort = WellSorted.mapLangSort structural sort := by
      apply Subtype.ext
      change sort.1 = structural.symbols.sort sort.1
      rw [symbolsIdentity]
      rfl
    have naturality :=
      source.compactOutput.toCIGSLT.openCanonical.normalize_reindex
        freeEquality boundEquality sortEquality term
    have mappedInputEquality :
        ReflectiveWellSorted.OpenTerm.map structural
            (CostGeneratedReflectiveScopePreserving.id source.source.toCIGSLT)
            term =
          term.reindex freeEquality boundEquality sortEquality := by
      apply Subtype.ext
      calc
        (ReflectiveWellSorted.OpenTerm.map structural
            (CostGeneratedReflectiveScopePreserving.id
              source.source.toCIGSLT) term).1 =
            mapPattern structural.symbols term.1 := rfl
        _ = term.1 := by rw [symbolsIdentity, mapPattern_id]
        _ = (term.reindex freeEquality boundEquality sortEquality).1 :=
          (ReflectiveWellSorted.OpenTerm.reindex_pattern _ _ _ _).symm
    change source.normalizeOpen
        (ReflectiveWellSorted.OpenTerm.map structural _ term) =
      ReflectiveWellSorted.OpenTerm.map structural _
        (source.normalizeOpen term)
    apply Subtype.ext
    rw [mappedInputEquality]
    have rawNaturality := congrArg Subtype.val naturality
    calc
      (source.normalizeOpen
          (term.reindex freeEquality boundEquality sortEquality)).1 =
        ((source.normalizeOpen term).reindex freeEquality boundEquality
          sortEquality).1 := rawNaturality
      _ = (source.normalizeOpen term).1 :=
        ReflectiveWellSorted.OpenTerm.reindex_pattern _ _ _ _
      _ = mapPattern structural.symbols (source.normalizeOpen term).1 := by
        rw [symbolsIdentity, mapPattern_id]
      _ = (ReflectiveWellSorted.OpenTerm.map structural _
          (source.normalizeOpen term)).1 := rfl
  quoteFaithful := by
    intro left right equality
    apply Subtype.ext
    apply Subtype.ext
    change mapPattern (costLanguageDefSymbolMap LanguageDefSymbolMap.id)
        left.1.1 =
      mapPattern (costLanguageDefSymbolMap LanguageDefSymbolMap.id) right.1.1
        at equality
    simpa [costLanguageDefSymbolMap_id] using equality

/-- Assemble the unique compact continued Cost map selected by the source
arrow and its explicit semantic admission laws.  No output morphism is
stored in `Cost.Layer.Hom.CompactMapLaws`. -/
def toCompactCIGSLTMorphism
    {source target : Cost.Layer}
    {underlying : OrderedCIGSLT.Morphism source.source target.source}
    (laws : Cost.Layer.Hom.CompactMapLaws source target underlying) :
    CIGSLT.Morphism source.compactOutput.toCIGSLT
      target.compactOutput.toCIGSLT where
  toMorphism := underlying.underlying.toMorphism.cost laws.toCostLaws
  mapsOpenCanonical := fun term => (laws.normalizerSemiconj term).symm
  quoteFaithful := laws.quoteFaithful

/-- The admissible generated Cost laws are closed under composition.  The
normalizer square is composed in the indexed open-term fibres; the explicit
reindexing below is proof-only and does not alter the represented pattern. -/
theorem comp {first second third : Cost.Layer}
    {left : OrderedCIGSLT.Morphism first.source second.source}
    {right : OrderedCIGSLT.Morphism second.source third.source}
    (leftLaws : Cost.Layer.Hom.CompactMapLaws first second left)
    (rightLaws : Cost.Layer.Hom.CompactMapLaws second third right) :
    Cost.Layer.Hom.CompactMapLaws first third
      (OrderedCIGSLT.Morphism.comp left right) where
  toCostLaws := WrappableIGSLT.Morphism.CostLaws.comp leftLaws.toCostLaws
    rightLaws.toCostLaws
  normalizerSemiconj := by
    intro free bound sort term
    symm
    let firstStructural := left.underlying.costWholeStructural
    let secondStructural := right.underlying.costWholeStructural
    let compositeStructural :=
      (OrderedCIGSLT.Morphism.comp left right).underlying.costWholeStructural
    have symbolsComposite : compositeStructural.symbols =
        firstStructural.symbols.comp secondStructural.symbols := by
      exact costLanguageDefSymbolMap_comp
        left.underlying.underlying.structural.structural.symbols
        right.underlying.underlying.structural.structural.symbols
    let firstMapped := term.map firstStructural
      leftLaws.preservesGeneratedReflectiveScope
    let nestedMapped := firstMapped.map secondStructural
      rightLaws.preservesGeneratedReflectiveScope
    let nestedNormalized :=
      ((first.normalizeOpen term).map firstStructural
        leftLaws.preservesGeneratedReflectiveScope).map secondStructural
          rightLaws.preservesGeneratedReflectiveScope
    have rightNaturality := (rightLaws.normalizerSemiconj firstMapped).symm
    have leftNaturality := congrArg
      (fun mapped => mapped.map secondStructural
        rightLaws.preservesGeneratedReflectiveScope)
      (leftLaws.normalizerSemiconj term).symm
    have combined : third.normalizeOpen nestedMapped = nestedNormalized :=
      rightNaturality.trans leftNaturality
    have freeEquality :
        (free.map firstStructural.symbols).map secondStructural.symbols =
          free.map compositeStructural.symbols := by
      calc
        (free.map firstStructural.symbols).map secondStructural.symbols =
            free.map
              (firstStructural.symbols.comp secondStructural.symbols) :=
          (WellSorted.FreeTypeContext.map_comp free
            firstStructural.symbols secondStructural.symbols).symm
        _ = free.map compositeStructural.symbols := by
          rw [symbolsComposite]
    have boundCompositeToNested :
        bound.map
            (mapTypeExpr
              (firstStructural.symbols.comp secondStructural.symbols)) =
          (bound.map (mapTypeExpr firstStructural.symbols)).map
            (mapTypeExpr secondStructural.symbols) := by
      induction bound with
      | nil => rfl
      | cons type bound inductionHypothesis =>
          simp [mapTypeExpr_comp]
    have boundEquality :
        (bound.map (mapTypeExpr firstStructural.symbols)).map
            (mapTypeExpr secondStructural.symbols) =
          bound.map (mapTypeExpr compositeStructural.symbols) := by
      calc
        (bound.map (mapTypeExpr firstStructural.symbols)).map
              (mapTypeExpr secondStructural.symbols) =
            bound.map (mapTypeExpr
              (firstStructural.symbols.comp secondStructural.symbols)) :=
          boundCompositeToNested.symm
        _ = bound.map (mapTypeExpr compositeStructural.symbols) := by
          rw [symbolsComposite]
    have sortEquality :
        WellSorted.mapLangSort secondStructural
            (WellSorted.mapLangSort firstStructural sort) =
          WellSorted.mapLangSort compositeStructural sort := by
      apply Subtype.ext
      change secondStructural.symbols.sort
          (firstStructural.symbols.sort sort.1) =
        compositeStructural.symbols.sort sort.1
      rw [symbolsComposite]
      rfl
    have normalizationTransport :=
      third.compactOutput.toCIGSLT.openCanonical.normalize_reindex
        freeEquality boundEquality sortEquality nestedMapped
    change third.normalizeOpen
        (nestedMapped.reindex freeEquality boundEquality sortEquality) =
      (third.normalizeOpen nestedMapped).reindex freeEquality boundEquality
        sortEquality at normalizationTransport
    have transportedCombined := congrArg
      (ReflectiveWellSorted.OpenTerm.reindex freeEquality boundEquality
        sortEquality) combined
    have fiberNaturality := normalizationTransport.trans transportedCombined
    have compositeScope : CostGeneratedReflectiveScopePreserving
        (OrderedCIGSLT.Morphism.comp left right).underlying.toMorphism :=
      CostGeneratedReflectiveScopePreserving.comp
        leftLaws.preservesGeneratedReflectiveScope
        rightLaws.preservesGeneratedReflectiveScope
    let compositeMapped := term.map compositeStructural compositeScope
    let compositeNormalized := (first.normalizeOpen term).map
      compositeStructural compositeScope
    have inputEquality :
        nestedMapped.reindex freeEquality boundEquality sortEquality =
          compositeMapped := by
      apply Subtype.ext
      calc
        (nestedMapped.reindex freeEquality boundEquality sortEquality).1 =
            nestedMapped.1 :=
          ReflectiveWellSorted.OpenTerm.reindex_pattern _ _ _ _
        _ = mapPattern secondStructural.symbols
            (mapPattern firstStructural.symbols term.1) := rfl
        _ = mapPattern
            (firstStructural.symbols.comp secondStructural.symbols)
            term.1 :=
          (mapPattern_comp firstStructural.symbols
            secondStructural.symbols term.1).symm
        _ = mapPattern compositeStructural.symbols term.1 := by
          rw [symbolsComposite]
        _ = compositeMapped.1 := rfl
    have outputEquality :
        nestedNormalized.reindex freeEquality boundEquality sortEquality =
          compositeNormalized := by
      apply Subtype.ext
      calc
        (nestedNormalized.reindex freeEquality boundEquality sortEquality).1 =
            nestedNormalized.1 :=
          ReflectiveWellSorted.OpenTerm.reindex_pattern _ _ _ _
        _ = mapPattern secondStructural.symbols
            (mapPattern firstStructural.symbols
              (first.normalizeOpen term).1) := rfl
        _ = mapPattern
            (firstStructural.symbols.comp secondStructural.symbols)
            (first.normalizeOpen term).1 :=
          (mapPattern_comp firstStructural.symbols
            secondStructural.symbols _).symm
        _ = mapPattern compositeStructural.symbols
            (first.normalizeOpen term).1 := by
          rw [symbolsComposite]
        _ = compositeNormalized.1 := rfl
    change third.normalizeOpen compositeMapped = compositeNormalized
    exact (congrArg third.normalizeOpen inputEquality.symm).trans
      (fiberNaturality.trans outputEquality)
  quoteFaithful := by
    intro leftKey rightKey equality
    apply (CIGSLT.Morphism.comp
      leftLaws.toCompactCIGSLTMorphism
      rightLaws.toCompactCIGSLTMorphism).quoteFaithful
    change mapPattern
        ((costLanguageDefSymbolMap
          left.underlying.underlying.structural.structural.symbols).comp
          (costLanguageDefSymbolMap
            right.underlying.underlying.structural.structural.symbols))
        leftKey.1.1 =
      mapPattern
        ((costLanguageDefSymbolMap
          left.underlying.underlying.structural.structural.symbols).comp
          (costLanguageDefSymbolMap
            right.underlying.underlying.structural.structural.symbols))
        rightKey.1.1
    rw [← costLanguageDefSymbolMap_comp]
    exact equality

/-- The constructed compact Cost map sends the admissible identity laws to
the continued identity. -/
@[simp]
theorem toCompactCIGSLTMorphism_id (source : Cost.Layer) :
    (id source).toCompactCIGSLTMorphism =
      CIGSLT.Morphism.id source.compactOutput.toCIGSLT := by
  apply CIGSLT.Morphism.ext
  · apply IGSLT.Morphism.ext
    exact WrappableIGSLT.Morphism.costWholeInteractive_id source.source.toCIGSLT
  · change (costReflectiveSymbols
        ReflectionExtension.ReflectiveSymbols.id).reflection =
      ReflectionExtension.ReflectionSymbols.id
    exact congrArg ReflectionExtension.ReflectiveSymbols.reflection
      costReflectiveSymbols_id

/-- The constructed compact Cost map sends composed admissible laws to the
composite of the constructed compact maps. -/
theorem toCompactCIGSLTMorphism_comp
    {first second third : Cost.Layer}
    {left : OrderedCIGSLT.Morphism first.source second.source}
    {right : OrderedCIGSLT.Morphism second.source third.source}
    (leftLaws : Cost.Layer.Hom.CompactMapLaws first second left)
    (rightLaws : Cost.Layer.Hom.CompactMapLaws second third right) :
    (comp leftLaws rightLaws).toCompactCIGSLTMorphism =
      CIGSLT.Morphism.comp leftLaws.toCompactCIGSLTMorphism
        rightLaws.toCompactCIGSLTMorphism := by
  apply CIGSLT.Morphism.ext
  · apply IGSLT.Morphism.ext
    exact WrappableIGSLT.Morphism.costWholeInteractive_comp
      left.underlying.toMorphism right.underlying.toMorphism
  · change (costReflectiveSymbols
        (left.underlying.reflectiveSymbols.comp
          right.underlying.reflectiveSymbols)).reflection =
      ((costReflectiveSymbols left.underlying.reflectiveSymbols).reflection.comp
        (costReflectiveSymbols
          right.underlying.reflectiveSymbols).reflection)
    exact congrArg ReflectionExtension.ReflectiveSymbols.reflection
      (costReflectiveSymbols_comp left.underlying.reflectiveSymbols
        right.underlying.reflectiveSymbols)

end Cost.Layer.Hom.CompactMapLaws

/-- An arrow between Cost layers.  Its generated compact map is constructed
from `compactMapLaws`; monotonicity of that constructed map is the remaining
ordered-arrow field. -/
structure Cost.Layer.Hom (source target : Cost.Layer) where
  underlying : OrderedCIGSLT.Morphism source.source target.source
  compactMapLaws : Cost.Layer.Hom.CompactMapLaws source target underlying
  compactKeyMonotone : Monotone
    (CIGSLT.Morphism.canonicalKeyMap
      compactMapLaws.toCompactCIGSLTMorphism)

namespace Cost.Layer.Hom

/-- cost layer arrows are determined by their underlying ordered continued map. -/
@[ext]
theorem ext {source target : Cost.Layer}
    {first second : Cost.Layer.Hom source target}
    (underlying : first.underlying = second.underlying) : first = second := by
  cases first
  cases second
  cases underlying
  rfl

/-- Identity cost layer arrow. -/
def id (source : Cost.Layer) : Cost.Layer.Hom source source where
  underlying := OrderedCIGSLT.Morphism.id source.source
  compactMapLaws := Cost.Layer.Hom.CompactMapLaws.id source
  compactKeyMonotone := by
    rw [Cost.Layer.Hom.CompactMapLaws.toCompactCIGSLTMorphism_id]
    intro firstKey secondKey lessOrEqual
    rw [CIGSLT.Morphism.canonicalKeyMap_id,
      CIGSLT.Morphism.canonicalKeyMap_id]
    exact lessOrEqual

/-- Composition of cost layer arrows. -/
def comp {first second third : Cost.Layer}
    (left : Cost.Layer.Hom first second)
    (right : Cost.Layer.Hom second third) : Cost.Layer.Hom first third where
  underlying := OrderedCIGSLT.Morphism.comp left.underlying right.underlying
  compactMapLaws := Cost.Layer.Hom.CompactMapLaws.comp
    left.compactMapLaws right.compactMapLaws
  compactKeyMonotone := by
    rw [Cost.Layer.Hom.CompactMapLaws.toCompactCIGSLTMorphism_comp
      left.compactMapLaws right.compactMapLaws]
    intro firstKey secondKey lessOrEqual
    rw [CIGSLT.Morphism.canonicalKeyMap_comp,
      CIGSLT.Morphism.canonicalKeyMap_comp]
    exact right.compactKeyMonotone (left.compactKeyMonotone lessOrEqual)

/-- Map a cost layer arrow to its generated compact-output arrow. -/
def compactOutput {source target : Cost.Layer}
    (morphism : Cost.Layer.Hom source target) :
    OrderedCIGSLT.Morphism source.compactOutput target.compactOutput where
  underlying := morphism.compactMapLaws.toCompactCIGSLTMorphism
  canonicalKeyMonotone := morphism.compactKeyMonotone

@[simp]
theorem compactOutput_id (source : Cost.Layer) :
    (id source).compactOutput =
      OrderedCIGSLT.Morphism.id source.compactOutput := by
  apply OrderedCIGSLT.Morphism.ext
  exact Cost.Layer.Hom.CompactMapLaws.toCompactCIGSLTMorphism_id source

theorem compactOutput_comp {first second third : Cost.Layer}
    (left : Cost.Layer.Hom first second)
    (right : Cost.Layer.Hom second third) :
    (comp left right).compactOutput =
      OrderedCIGSLT.Morphism.comp left.compactOutput right.compactOutput :=
  by
    apply OrderedCIGSLT.Morphism.ext
    exact Cost.Layer.Hom.CompactMapLaws.toCompactCIGSLTMorphism_comp
      left.compactMapLaws right.compactMapLaws

end Cost.Layer.Hom

/-- The category on explicitly normalizer-indexed cost layer objects and the
arrows along which the generated Cost construction is lawful. -/
instance : CategoryTheory.Category Cost.Layer where
  Hom := Cost.Layer.Hom
  id := Cost.Layer.Hom.id
  comp := Cost.Layer.Hom.comp
  id_comp morphism := by
    apply Cost.Layer.Hom.ext
    apply OrderedCIGSLT.Morphism.ext
    apply CIGSLT.Morphism.ext
    · rfl
    · rfl
  comp_id morphism := by
    apply Cost.Layer.Hom.ext
    apply OrderedCIGSLT.Morphism.ext
    apply CIGSLT.Morphism.ext
    · rfl
    · rfl
  assoc first second third := by
    apply Cost.Layer.Hom.ext
    apply OrderedCIGSLT.Morphism.ext
    apply CIGSLT.Morphism.ext
    · rfl
    · rfl

/-- Forget the selected Cost laws while retaining the ordered source. -/
def Cost.Layer.forget :
    CategoryTheory.Functor Cost.Layer OrderedCIGSLT where
  obj source := source.source
  map morphism := morphism.underlying
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The one-step compact Cost functor.  Its codomain is the ordered continued
category, not the category of Cost layers: a compact output carries no layer
structure of its own.  For rho, the compact normalizer of a second step does
not agree with erasing and recompiling
(`rhoHereditaryCostLayer_not_compactCostNormalizationCoherent`); that a second
layer cannot exist is not claimed. -/
def Cost.Layer.compact :
    CategoryTheory.Functor Cost.Layer OrderedCIGSLT where
  obj source := source.compactOutput
  map morphism := morphism.compactOutput
  map_id source := Cost.Layer.Hom.compactOutput_id source
  map_comp left right := Cost.Layer.Hom.compactOutput_comp left right

/-- The source and compact-output projections form the internal directed graph
of Cost layers in `Cat`.  No horizontal identity or composition is asserted. -/
def Cost.Layer.graph :=
  CategoryTheory.Limits.parallelPair (C := CategoryTheory.Cat)
    Cost.Layer.forget.toCatHom Cost.Layer.compact.toCatHom

end Mettapedia.GSLT.LanguageDef
