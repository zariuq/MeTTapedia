module

public import Mettapedia.GSLT.LanguageDef.TypedOccurrenceCoverage
public import Mettapedia.GSLT.LanguageDef.TypedSideOccurrenceAdmission
public import Mettapedia.GSLT.LanguageDef.TypedRowArgumentAdmission
public import Mettapedia.GSLT.Examples.TypedRestOccurrenceAddress
public import Mettapedia.GSLT.Examples.TypedOccurrenceAddress

/-!
# Executable occurrence coverage for authored rules

The generic classifier is applied to both address forms in the authored rho
communication rule and to a collection rest under a binder. In particular,
the executable rest slot cannot be mistaken for an ordinary term hole.
-/

@[expose] public section

namespace Mettapedia.GSLT.Examples.TypedOccurrenceCoverage

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.RestAwareTyping
open Mettapedia.GSLT.Examples.ScopedRhoBinding
open Mettapedia.GSLT.Examples.TypedRestOccurrenceAddress
open Mettapedia.GSLT.Examples.TypedOccurrenceSubstitution
open Mettapedia.GSLT.Examples.RestAwareMorphism
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.OccurrenceZipperAddress
open Mettapedia.OSLF.MeTTaIL.RestOccurrenceAddress

set_option autoImplicit false

theorem rhoLeftTermClassified :
    ∃ rootType binderPrefix,
      TypedOccurrenceAt rhoCalcWithScopedSchemas
        (WellSorted.FreeTypeContext.ofList scopedCommRewrite.typeContext)
        [] scopedCommRewrite.left rootType binderPrefix [0, 1, 0] "p" := by
  have membership : scopedCommRewrite ∈ rhoCalcWithScopedSchemas.rewrites := by
    simp [rhoCalcWithScopedSchemas]
  obtain ⟨rootType, leftTyped, _⟩ :=
    checkRewriteHasType_sound
      (scoped_rho_all_rewrites_check scopedCommRewrite membership)
  have observed : occurrenceAt? scopedCommRewrite.left [0, 1, 0] =
      some "p" := by decide +kernel
  obtain ⟨binderPrefix, classified⟩ :=
    leftTyped.occurrenceAt_typed observed
  exact ⟨rootType, binderPrefix, classified⟩

protected def rhoLeftStoredRow : MetavariableOccurrence :=
  { «name» := "p", site := .left, path := [0, 1, 0],
    arguments := [.bvar 0] }
open Mettapedia.GSLT.Examples.TypedOccurrenceCoverage (rhoLeftStoredRow)

/-- A stored row in the canonical rho binding declaration inherits the
typed address from structural admission and rewrite-side typing. -/
theorem rhoLeftStoredRowTyped :
    ∃ pattern rootType binderPrefix,
      sitePattern? scopedCommRewrite rhoLeftStoredRow.site = some pattern ∧
      TypedOccurrenceAt rhoCalcWithScopedSchemas
        (WellSorted.FreeTypeContext.ofList scopedCommRewrite.typeContext)
        [] pattern rootType binderPrefix
        rhoLeftStoredRow.path rhoLeftStoredRow.name := by
  have membership : scopedCommRewrite ∈ rhoCalcWithScopedSchemas.rewrites := by
    simp [rhoCalcWithScopedSchemas]
  have typed : RewriteHasType rhoCalcWithScopedSchemas
      scopedCommRewrite :=
    checkRewriteHasType_sound
      (scoped_rho_all_rewrites_check scopedCommRewrite membership)
  have admitted : admittedFor scopedCommRewrite scopedCommBindingSpec = true := by
    decide +kernel
  have rowMember : rhoLeftStoredRow ∈
      scopedCommBindingSpec.occurrences := by decide +kernel
  exact typed.typedSideRow admitted rowMember
    (Or.inl (by decide +kernel))

/-- The row's declared Name dependency checks under the Name binder of the
authored input continuation. Identifying this exact list with the prefix
extracted from the whole rho side is a separate theorem. -/
theorem rhoLeftStoredArgumentsCheck :
    checkStoredRowArguments rhoCalcWithScopedSchemas
      (WellSorted.FreeTypeContext.ofList scopedCommRewrite.typeContext)
      [.base "Name"] [] scopedCommBindingSpec rhoLeftStoredRow = true := by
  decide +kernel

theorem rhoLeftRestClassified :
    ∃ rootType binderPrefix,
      TypedOccurrenceAt rhoCalcWithScopedSchemas
        (WellSorted.FreeTypeContext.ofList scopedCommRewrite.typeContext)
        [] scopedCommRewrite.left rootType binderPrefix [2] "rest" := by
  have membership : scopedCommRewrite ∈ rhoCalcWithScopedSchemas.rewrites := by
    simp [rhoCalcWithScopedSchemas]
  obtain ⟨rootType, leftTyped, _⟩ :=
    checkRewriteHasType_sound
      (scoped_rho_all_rewrites_check scopedCommRewrite membership)
  have observed : occurrenceAt? scopedCommRewrite.left [2] =
      some "rest" := by decide +kernel
  obtain ⟨binderPrefix, classified⟩ :=
    leftTyped.occurrenceAt_typed observed
  exact ⟨rootType, binderPrefix, classified⟩

theorem rhoRightRestClassified :
    ∃ rootType binderPrefix,
      TypedOccurrenceAt rhoCalcWithScopedSchemas
        (WellSorted.FreeTypeContext.ofList scopedCommRewrite.typeContext)
        [] scopedCommRewrite.right rootType binderPrefix [1] "rest" := by
  have membership : scopedCommRewrite ∈ rhoCalcWithScopedSchemas.rewrites := by
    simp [rhoCalcWithScopedSchemas]
  obtain ⟨rootType, _, rightTyped⟩ :=
    checkRewriteHasType_sound
      (scoped_rho_all_rewrites_check scopedCommRewrite membership)
  have observed : occurrenceAt? scopedCommRewrite.right [1] =
      some "rest" := by decide +kernel
  obtain ⟨binderPrefix, classified⟩ :=
    rightTyped.occurrenceAt_typed observed
  exact ⟨rootType, binderPrefix, classified⟩

theorem nestedRestClassified :
    ∃ binderPrefix, TypedOccurrenceAt
      Mettapedia.GSLT.Examples.RestAwareMorphism.collectionLanguage
      (WellSorted.FreeTypeContext.ofList
        [("rest", .collection .hashBag (.base "Proc"))])
      [.base "Atom"] nestedRestSchema
      (.arrow (.base "Proc") (.collection .hashBag (.base "Proc")))
      binderPrefix [0, 1] "rest" := by
  have observed : occurrenceAt? nestedRestSchema [0, 1] =
      some "rest" := by decide +kernel
  exact nestedRestSchemaTyped.occurrenceAt_typed observed

theorem rhoRestCannotBeTermHole :
    termZipperAt? scopedCommRewrite.left [2] = none := by
  decide +kernel

protected abbrev atom : TypeExpr := .base "Atom"
protected abbrev proc : TypeExpr := .base "Proc"

protected def restFree : WellSorted.FreeTypeContext :=
  WellSorted.FreeTypeContext.ofList
    [("rest", .collection .hashBag Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc)]

protected def nestedSite : RestSite :=
  ⟨"rest", .hashBag, [.apply "Embed" [.bvar 1]],
    .lambda none .hole⟩
open Mettapedia.GSLT.Examples.TypedOccurrenceCoverage (nestedSite)

theorem nestedRestPreciselyClassified :
    TypedOccurrenceAt collectionLanguage Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.restFree [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom]
      nestedRestSchema (.arrow Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc (.collection .hashBag Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc))
      [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc] [0, 1] "rest" := by
  have localTyped : HasType collectionLanguage Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.restFree [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc, Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom]
      nestedSite.focus (.collection .hashBag Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc) :=
    checkSchemaHasType_sound (by decide +kernel)
  exact .rest nestedSite [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc, Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom] (.collection .hashBag Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc) Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc
    (by decide +kernel) rfl localTyped (.lambda (.here localTyped.forget))
    (by decide +kernel) rfl rfl (by decide +kernel)

/-- Local rest typing does not identify the unused binder's sort. The
classifier also checks the actual descent through the complete schema. -/
theorem nestedRestWrongPrefixLocallyTyped :
    HasType collectionLanguage Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.restFree [.arrow Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc, Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom]
      nestedSite.focus (.collection .hashBag Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc) := by
  exact checkSchemaHasType_sound (by decide +kernel)

theorem nestedRestWrongPrefixNotClassified :
    ¬ TypedOccurrenceAt collectionLanguage Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.restFree [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom]
      nestedRestSchema (.arrow Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc (.collection .hashBag Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc))
      [.arrow Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc] [0, 1] "rest" := by
  intro classified
  cases classified with
  | term context focusBound result decoded _ _ _ _ _ =>
      have absent : termZipperAt? nestedRestSchema [0, 1] = none := by
        decide +kernel
      rw [absent] at decoded
      cases decoded
  | rest site focusBound focusType elementType decoded _ _ selected _
      prefixEq _ _ =>
      have actual : restSiteAt? nestedRestSchema [0, 1] = some nestedSite := by
        decide +kernel
      have siteEq : site = nestedSite := Option.some.inj (decoded.symm.trans actual)
      subst site
      change WellSorted.TypedAt collectionLanguage Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.restFree nestedSite.focus
        (.lambda none .hole) [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom]
        (.arrow Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc (.collection .hashBag Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc)) focusBound focusType at selected
      cases selected with
      | lambda inner =>
          have same := inner.hole_indices.1
          rw [prefixEq] at same
          have impossible : TypeExpr.arrow Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc = TypedOccurrenceCoverage.proc :=
            (List.cons.inj same).1
          cases impossible

/-- The rest address is under a Proc binder, while the supplied open Atom
depends on the ambient binder. The selected runtime depth is one and the
returned variable remains at index one. -/
theorem nestedRestOpenInstance :
    ∃ instantiated,
      occurrenceDepthAt? nestedRestSchema [0, 1] 0 = some 1 ∧
      instantiateValue?
        { dependencies := [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom], ambient := 1, body := .bvar 0 }
        1 1 [.bvar 1] = some instantiated ∧
      HasType collectionLanguage Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.restFree [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc, Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom]
        instantiated TypedOccurrenceCoverage.atom := by
  have bodyTyped : HasType collectionLanguage Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.restFree
      ([Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom] ++ [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom]) (.bvar 0) TypedOccurrenceCoverage.atom :=
    checkSchemaHasType_sound (by decide +kernel)
  have argumentsChecked : checkOccurrenceArguments
      collectionLanguage Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.restFree [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc] [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom]
      [.bvar 1] [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom] = true := by decide +kernel
  simpa using nestedRestPreciselyClassified.instantiateChecked
    bodyTyped argumentsChecked

theorem nestedRestOpenInstance_exact :
    instantiateValue?
      { dependencies := [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom], ambient := 1, body := .bvar 0 }
      1 1 [.bvar 1] = some (.bvar 1) ∧
    HasType collectionLanguage Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.restFree [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.proc, Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom] (.bvar 1) TypedOccurrenceCoverage.atom := by
  obtain ⟨instantiated, _, executed, typed⟩ := nestedRestOpenInstance
  have computed : instantiateValue?
      { dependencies := [Mettapedia.GSLT.Examples.TypedOccurrenceCoverage.atom], ambient := 1, body := .bvar 0 }
      1 1 [.bvar 1] = some (.bvar 1) := by decide +kernel
  have resultEq : instantiated = .bvar 1 :=
    Option.some.inj (executed.symm.trans computed)
  exact ⟨computed, resultEq ▸ typed⟩

theorem wrongAddressNotClassified
    {rootType : TypeExpr} {binderPrefix : List TypeExpr} :
    ¬ TypedOccurrenceAt rhoCalcWithScopedSchemas
      (WellSorted.FreeTypeContext.ofList scopedCommRewrite.typeContext)
      [] scopedCommRewrite.left rootType binderPrefix [2] "p" := by
  intro classified
  have observed := classified.executable
  have actual : occurrenceAt? scopedCommRewrite.left [2] =
      some "rest" := by decide +kernel
  rw [actual] at observed
  have wrong : ("rest" : String) = "p" := Option.some.inj observed
  exact (by decide : ("rest" : String) ≠ "p") wrong

protected def wrongSortStoredSpec : RuleBindingSpec :=
  wrongSortBindingRule.bindings.getD { dependencies := [] }
open Mettapedia.GSLT.Examples.TypedOccurrenceCoverage (wrongSortStoredSpec)

protected def wrongSortStoredRow : MetavariableOccurrence :=
  { «name» := "X", site := .left, path := [0, 0],
    arguments := [.bvar 0] }
open Mettapedia.GSLT.Examples.TypedOccurrenceCoverage (wrongSortStoredRow)

theorem wrongSortRowIsStructurallyAdmitted :
    wrongSortBindingRule.bindings = some wrongSortStoredSpec ∧
    wrongSortStoredRow ∈ wrongSortStoredSpec.occurrences ∧
    admittedFor wrongSortBindingRule wrongSortStoredSpec = true := by
  decide +kernel

/-- The existing structural gate accepts this exact stored row, but sorted
checking rejects its Proc argument at the declared Atom dependency sort. -/
theorem wrongSortStoredArgumentsRejected :
    checkStoredRowArguments wrongSortBindingLanguage
      (WellSorted.FreeTypeContext.ofList
        wrongSortBindingRule.typeContext)
      [.base "Proc"] [] wrongSortStoredSpec wrongSortStoredRow = false := by
  decide +kernel

theorem wrongSortRawExecutionDoesNotCertifyTyping :
    admittedFor wrongSortBindingRule wrongSortStoredSpec = true ∧
    checkStoredRowArguments wrongSortBindingLanguage
      (WellSorted.FreeTypeContext.ofList
        wrongSortBindingRule.typeContext)
      [.base "Proc"] [] wrongSortStoredSpec wrongSortStoredRow = false ∧
    instantiateValue?
      { dependencies := [.base "Atom"], ambient := 0, body := .bvar 0 }
      0 1 wrongSortStoredRow.arguments = some (.bvar 0) := by
  exact ⟨wrongSortRowIsStructurallyAdmitted.2.2,
    wrongSortStoredArgumentsRejected, by decide +kernel⟩

end Mettapedia.GSLT.Examples.TypedOccurrenceCoverage
