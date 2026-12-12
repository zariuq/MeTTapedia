module

public import Mettapedia.GSLT.LanguageDef.Cost.RegionOccurrenceRestoration
import all Mettapedia.GSLT.LanguageDef.Cost.RegionOccurrenceRestoration
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RepeatedBoundaryValueControls
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RepeatedBoundaryValueControls
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.GeneratedCollectionEquationModel
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.GeneratedCollectionEquationModel
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.GeneratedEquationPresentation
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RetainedBoundaryGraftControls
import all Mettapedia.GSLT.LanguageDef.Cost.BoundaryOccurrenceValues
import all Mettapedia.GSLT.LanguageDef.Cost.RegionPlanAbstraction
import all Mettapedia.GSLT.LanguageDef.BindingCollectionEquationFamily
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostCanonicalLaws
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefContinuedInteraction
import all Mettapedia.GSLT.LanguageDef.Cost.CodeAuthority
import all Mettapedia.GSLT.LanguageDef.Cost.FiniteReflection
import all Mettapedia.GSLT.LanguageDef.Cost.RegionOccurrenceTokens
import all Mettapedia.GSLT.LanguageDef.Cost.RetainedBoundaryOriginTransport
import all Mettapedia.GSLT.LanguageDef.Cost.StaticArgumentBoundaryRefinement
import all Mettapedia.GSLT.LanguageDef.BindingSignature
import all Mettapedia.GSLT.LanguageDef.BindingSignatureEquationPresentation
import all Mettapedia.GSLT.LanguageDef.CostRegionTree
import all Mettapedia.GSLT.LanguageDef.CostSemanticSection
import all Mettapedia.GSLT.LanguageDef.EquationOccurrence
import all Mettapedia.GSLT.LanguageDef.WellSortedChecker
import all Mettapedia.OSLF.MeTTaIL.LawNormalTyping
import all Mettapedia.OSLF.Syntax.BindingEquationFamilyModel
import all Mettapedia.OSLF.Syntax.IntrinsicScopedOperationalPresheafProgramModel
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.CanonicalSupport
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.CostFillDeterminism
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.EquationSubstitution
import all Mettapedia.GSLT.LanguageDef.Cost.FiniteInteraction
import all Mettapedia.GSLT.LanguageDef.Cost.FiniteStatic
import all Mettapedia.GSLT.LanguageDef.Cost.FiniteStaticAction
import all Mettapedia.GSLT.LanguageDef.Cost.FiniteStaticPreimage
import all Mettapedia.GSLT.LanguageDef.Cost.FiniteStaticSourceTerm
import all Mettapedia.GSLT.LanguageDef.Cost.RegionBoundaryOccurrenceMap
import all Mettapedia.GSLT.LanguageDef.Cost.StaticArgumentPrefixRefinement
import all Mettapedia.GSLT.LanguageDef.Cost.StaticLeafBoundaryRefinement
import all Mettapedia.GSLT.LanguageDef.Cost.StaticTypeThinning
import all Mettapedia.Data.List.OptionMapM
import all Mettapedia.GSLT.LanguageDef.BindingSignatureOpenReification
import all Mettapedia.GSLT.LanguageDef.CanonicalConstructorSupport
import all Mettapedia.GSLT.LanguageDef.ConstructorSupportTransport
import all Mettapedia.GSLT.LanguageDef.ContextRenamingScope
import all Mettapedia.GSLT.LanguageDef.ContextSupport
import all Mettapedia.GSLT.LanguageDef.Continued.ContinuationDecorationBinding
import all Mettapedia.GSLT.LanguageDef.ContinuedCategory
import all Mettapedia.GSLT.LanguageDef.CostCanonicalSection
import all Mettapedia.GSLT.LanguageDef.CostElaborationTransport
import all Mettapedia.GSLT.LanguageDef.CostRegionNormalization
import all Mettapedia.GSLT.LanguageDef.CostSemanticCarrier
import all Mettapedia.GSLT.LanguageDef.CostSemanticRelation
import all Mettapedia.GSLT.LanguageDef.EquationSemantics
import all Mettapedia.GSLT.LanguageDef.NamedFreeContext
import all Mettapedia.GSLT.LanguageDef.ReflectiveWellSortedChecker
import all Mettapedia.GSLT.LanguageDef.SchemaTyping
import all Mettapedia.GSLT.LanguageDef.WellSorted
import all Mettapedia.GSLT.LanguageDef.WellSortedFillInversion
import all Mettapedia.OSLF.MeTTaIL.DecimalNames
import all Mettapedia.OSLF.MeTTaIL.GeneralPremiseSchemaTyping
import all Mettapedia.OSLF.MeTTaIL.LawNormalInstantiation
import all Mettapedia.OSLF.MeTTaIL.MatchSpec
import all Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations
import all Mettapedia.OSLF.Syntax.BindingCloneContextComparison
import all Mettapedia.OSLF.Syntax.BindingEquationFamilyCongruence
import all Mettapedia.OSLF.Syntax.BindingEquationQuotientModel
import all Mettapedia.OSLF.Syntax.BindingSignature
import all Mettapedia.OSLF.Syntax.BindingTermCongruenceQuotient
import all Mettapedia.OSLF.Syntax.CategoricalBindingEquationEquivalence
import all Mettapedia.OSLF.Syntax.IntrinsicScopedOperationalPresheafEquations
import all Mettapedia.Tools.ExposedRepr
/-!
# Positional restoration of the actual repeated-input region plan

The existing planner's two boundary positions generate the skeleton below.
Supported reflective substitution restores independent current values, including
an actual second-position `setTree` update. This is restoration of a retained
state; it does not assert that the child replacement is a process reduction or
that source canonicalization already transports the occurrence origins.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RepeatedBoundaryPositionalRestoration

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.Cost
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.ConstructorCategory
open WellSorted LanguageDefContinuedInteraction
open RepeatedBoundaryValueControls RetainedBoundaryGraftControls
open CostRegionBoundaryEvidence.OccurrenceRestoration

/-- Run the common positional fold on the existing authored region plan. -/
def sourceSkeleton : Pattern :=
  CostRegionPlanAbstraction.pattern plan CostRegionBoundaryEvidence.OccurrenceTokens.token

def skeleton : Pattern := mapPattern (CostStaticColor.base.symbols rhoCIGSLT) sourceSkeleton

theorem skeleton_exact : skeleton = .collection .hashBag
    [.fvar (CostRegionBoundaryEvidence.OccurrenceTokens.token firstSlot),
     .fvar (CostRegionBoundaryEvidence.OccurrenceTokens.token secondSlot)] none := rfl

theorem skeleton_typed : HasType rhoCIGSLT.costWholeLanguage
    (freeContext frame.boundaryTable) [] skeleton (.base (costBaseSortName "Proc")) := by
  rw [skeleton_exact]
  exact .collectionConstructor (rule := GeneratedCollectionEquationModel.parallelRule .base)
    (GeneratedCollectionEquationModel.parallel_member .base) rfl
    (.cons (.fvar (freeContext_token frame.boundaryTable firstSlot))
      (.cons (.fvar (freeContext_token frame.boundaryTable secondSlot))
        (.nil [] (.base (costBaseSortName "Proc")))))

theorem skeleton_safe : skeleton_typed.ReflectiveSupportSafeAt
    rhoCIGSLT.costWholeReflectionProfile (support frame.boundaryTable) [] := by
  exact HasType.ReflectiveSupportSafeAt.collectionConstructor
    (profile := rhoCIGSLT.costWholeReflectionProfile)
    (support := support frame.boundaryTable)
    (membership := GeneratedCollectionEquationModel.parallel_member .base)
    (parameterShape := rfl)
    (.cons (.fvar (freeContext_token frame.boundaryTable firstSlot) [] ⟨[], rfl⟩)
      (.cons (.fvar (freeContext_token frame.boundaryTable secondSlot) [] ⟨[], rfl⟩)
        (.nil [] (.base (costBaseSortName "Proc")) [])))

def openSkeleton : ReflectiveWellSorted.OpenPattern rhoCIGSLT.costWholeReflectionProfile
    rhoCIGSLT.costWholeLanguage (freeContext frame.boundaryTable) []
    (.base (costBaseSortName "Proc")) :=
  ⟨skeleton, ⟨skeleton_typed, rfl, rfl, skeleton_typed.isWellScopedAt⟩,
    by intro declaration member; exact Mettapedia.OSLF.MeTTaIL.ScopedPattern.scopeSafeAt_of_binderSafeAt _ rfl⟩

/-- Reuse the established typed reflective substitution, with actual current
values from the planner's table. -/
def restored (values : TypedCostRegionBoundaryTable.Values rhoCIGSLT .base
    FreeTypeContext.empty frame.boundaryTable) :=
  ReflectiveWellSorted.OpenPattern.substituteReflectiveSupported
    openSkeleton (supportedAssignment frame.boundaryTable values) skeleton_safe

theorem mixed_restored : (restored mixedValues).1 =
    .collection .hashBag [inputPattern, zeroPattern] none := by
  change ReflectiveContextSupport.substitute rhoCIGSLT.costWholeReflectionProfile
    (support frame.boundaryTable) (assignment frame.boundaryTable mixedValues) [] skeleton = _
  rw [skeleton_exact]
  simp only [ReflectiveContextSupport.substitute, ReflectiveContextSupport.substituteAt,
    List.map_cons, List.map_nil, assignment_token, support_token]
  rfl

theorem uniform_restored : (restored uniformValues).1 = originalPattern := by
  change ReflectiveContextSupport.substitute rhoCIGSLT.costWholeReflectionProfile
    (support frame.boundaryTable) (assignment frame.boundaryTable uniformValues) [] skeleton = _
  rw [skeleton_exact]
  simp only [ReflectiveContextSupport.substitute, ReflectiveContextSupport.substituteAt,
    List.map_cons, List.map_nil, assignment_token, support_token]
  rfl

/-- Unlike whole-key restoration, this actual planner restoration observes the
independently changed second retained value. -/
theorem restorations_different : (restored mixedValues).1 ≠ (restored uniformValues).1 := by
  rw [mixed_restored, uniform_restored]
  decide +kernel

/-- The distinguishing current vector is exactly the existing public update,
and its separately retained child forest is supplied by the same operation. -/
theorem public_update_restored :
    (restored (BoundaryOccurrenceValues.set frame.boundaryTable uniformValues
      secondSlot zeroValue)).1 = .collection .hashBag [inputPattern, zeroPattern] none ∧
    BoundaryOccurrenceValues.setTree frame.boundaryTable uniformValues uniformChildren
      secondSlot zeroValue zeroTree = mixedChildren :=
  ⟨mixed_restored, positional_second_tree_update⟩

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.RepeatedBoundaryPositionalRestoration
