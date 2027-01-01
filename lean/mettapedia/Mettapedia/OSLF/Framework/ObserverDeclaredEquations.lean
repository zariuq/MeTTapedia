module

public import Mettapedia.OSLF.Framework.ObserverMixedCoverage
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations

/-!
# Admitting the actual declared equation theory

The reference equality is the least fixed point for the language's
conditional equations, including the derived collection laws where
their typing hypotheses hold. We use exactly that equality on terms
with the display annotations erased. On canonical terms the erasure
can be removed from the statement.

This file concerns joint experiments, with one representative selected
for all requests in an experiment. Intermediate conversion at arbitrary
instrument positions is a different observation discipline.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

namespace Declared

open DerivedContexts
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance AlgebraRule SortedAt)

variable {source : LanguageDef.Source} {env : RelationEnv}

/-- The pullback of the fixed-point equality along metadata erasure. -/
def theory (env : RelationEnv) (source : LanguageDef.Source) : Setoid Pattern where
  r p q := ReferenceStep.Equivalent env source p.eraseBinderMetadata q.eraseBinderMetadata
  iseqv := ⟨fun _ => (ReferenceStep.equivalentSetoid env source).refl _,
    fun h => (ReferenceStep.equivalentSetoid env source).symm h,
    fun h g => (ReferenceStep.equivalentSetoid env source).trans h g⟩

theorem canonical (hp : p.hasCanonicalBinderMetadata = true)
    (hq : q.hasCanonicalBinderMetadata = true) :
    (theory env source).r p q ↔ ReferenceStep.Equivalent env source p q := by
  change ReferenceStep.Equivalent _ _ _ _ ↔ _
  rw [Pattern.eraseBinderMetadata_eq_self_of_canonical hp,
    Pattern.eraseBinderMetadata_eq_self_of_canonical hq]

theorem fixed_iff :
    ReferenceStep.Equivalent env source p q ↔
      Relation.EqvGen (ReferenceStep.EquationClosure.Edge .schematic env source
        (ReferenceStep.equivalentSetoid env source)) p q := by
  change _ ↔ (ReferenceStep.EquationClosure.generate .schematic env source
    (ReferenceStep.equivalentSetoid env source)).r p q
  rw [ReferenceStep.equivalent_fixed]
  rfl

theorem fill (ctx : OneHoleContext) (h : ReferenceStep.Equivalent env source p q) :
    ReferenceStep.Equivalent env source (ctx.fill p) (ctx.fill q) := by
  rw [fixed_iff] at h ⊢
  induction h with
  | rel l r step =>
    cases step with
    | apply inner edge =>
      apply Relation.EqvGen.rel
      simpa only [OneHoleContext.fill_comp] using
        (ReferenceStep.EquationClosure.Edge.apply (ctx.comp inner) edge)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

theorem derived (h : DerivedInstance source p q) :
    ReferenceStep.Equivalent env source p q :=
  fixed_iff.mpr (.rel _ _ (.apply .hole (.inl h)))

theorem app_congr (c : String) (h : List.Forall₂ (theory env source).r xs ys) :
    (theory env source).r (.apply c xs) (.apply c ys) := by
  have aux (before : List Pattern) :
      ReferenceStep.Equivalent env source
        (.apply c (before ++ xs.map Pattern.eraseBinderMetadata))
        (.apply c (before ++ ys.map Pattern.eraseBinderMetadata)) := by
    induction h generalizing before with
    | nil => exact (ReferenceStep.equivalentSetoid _ _).refl _
    | @cons a b xs ys step tail ih =>
      refine (ReferenceStep.equivalentSetoid env source).trans
        (fill (.apply c before .hole (xs.map Pattern.eraseBinderMetadata)) step) ?_
      simpa only [OneHoleContext.fill,List.map_cons,List.append_assoc,List.singleton_append]
        using! ih (before ++ [b.eraseBinderMetadata])
  change ReferenceStep.Equivalent env source (Pattern.eraseBinderMetadata _)
    (Pattern.eraseBinderMetadata _)
  simpa only [Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
    List.nil_append] using aux []

theorem lambda_congr (a b : Option String) (h : (theory env source).r p q) :
    (theory env source).r (.lambda a p) (.lambda b q) :=
  fill (.lambda none .hole) h

theorem multi_congr (n : ℕ) (as bs : List String) (h : (theory env source).r p q) :
    (theory env source).r (.multiLambda n as p) (.multiLambda n bs q) :=
  fill (.multiLambda n [] .hole) h

theorem pair_congr {a b : Pattern} (h : (theory env source).r p q)
    (g : (theory env source).r a b) :
    (theory env source).r (bag [p,a]) (bag [q,b]) :=
  (ReferenceStep.equivalentSetoid env source).trans
    (fill (.collection .hashBag [] .hole [a.eraseBinderMetadata] none) h)
    (fill (.collection .hashBag [q.eraseBinderMetadata] .hole [] none) g)

end Declared

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

