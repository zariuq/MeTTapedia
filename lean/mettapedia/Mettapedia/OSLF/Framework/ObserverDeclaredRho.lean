module

import all Init.Data.Repr
public import Mettapedia.OSLF.Framework.ObserverDeclaredObjects
public import Mettapedia.OSLF.Framework.ObserverScopedControls
public import Mettapedia.OSLF.Framework.ObserverRawReconstruction
public import Mettapedia.OSLF.NativeTypes.Instances.Rho.TypedEquations

/-!
# Rho with its authored quote equation and declared parallel algebra

The actual six declarations suffice for coverage. No restriction on bag
cardinality, constructor nesting or the number of enclosing inputs is
needed. The declarations and observations concern syntax. There is no
claim here that reduction bisimilarity recovers this structural equality.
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

namespace Rho

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.DerivedEquationCompleteness
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Canonical (canonicalize)
open Mettapedia.OSLF.NativeTypes.Instances.Rho.TypedEquations

def heads := ["PZero","PDrop","NQuote","POutput","PInput"]

def language := extend rhoCalc .hashBag heads ["Proc"]

theorem validated : language.validate.isEmpty = true := by decide +kernel

theorem coverage : Covers rhoCalc language .hashBag [] := by
  refine ⟨heads_of_check (candidates := [Scoped.Rho.site]) (by decide +kernel),
    ⟨Scoped.Rho.site,?_⟩,fun _ h => (nomatch h),⟨"Proc",?_⟩⟩
  · unfold Isolated; decide +kernel
  · unfold Isolated; decide +kernel

theorem bare_origin {r : GrammarRule} (member : r ∈ rhoCalc.terms) {n : String}
    {k : CollType} {ty : TypeExpr} (args : r.bareParams = [.simple n (.collection k ty)]) :
    r = pparRule ∧ k = .hashBag ∧ ty = TypeExpr.proc := by
  change r ∈ [rhoCalc.terms[0],rhoCalc.terms[1],rhoCalc.terms[2],pparRule,
    rhoCalc.terms[4],rhoCalc.terms[5]] at member
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> cases args
  exact ⟨rfl,rfl,rfl⟩

theorem signature : Unary rhoCalc where
  fields r member ordinary := by
    have h : rhoCalc.terms.all (fun r => bare r || objectFields r) = true := by decide +kernel
    exact (Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp h r member)).resolve_left
      (mt bare_iff.mp ordinary)
  carriers r member n e args := by
    obtain ⟨rfl,_,rfl⟩ := bare_origin member args
    exact ⟨rfl,rfl,_,rhoParallelAlgebra,rfl⟩
  ordinary r member ordinary := by
    have h : rhoCalc.terms.all (fun r => bare r || ordinaryFields r) = true := by decide +kernel
    exact (Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp h r member)).resolve_left
      (mt bare_iff.mp ordinary)
  collections _ member _ _ _ args := (bare_origin member args).2.1

abbrev observer (base : BasePremiseEvaluator) (env : RelationEnv) (free : FreeTypeContext) :=
  model base language .hashBag env rhoCalc free

variable {free : FreeTypeContext} {Γ : List TypeExpr} {c : String}
  {x y : State (At rhoCalc free) (Γ,.base c)}

theorem all_objects (object : isObjectPattern x.val = true) :
    ((observer base env free).Bisimilar (Γ,.base c) x y ↔
      ReferenceStep.Equivalent env rhoCalc x.val.eraseBinderMetadata y.val.eraseBinderMetadata) ∧
    (GSLT.HigherOrderModal.Equivalent (observer base env free) (Γ,.base c) x y ↔
      ReferenceStep.Equivalent env rhoCalc x.val.eraseBinderMetadata y.val.eraseBinderMetadata) :=
  signature.all_objects coverage rfl object

theorem raw (object : isObjectPattern x.val = true) :
    Raw.Bisimilar base language x.val y.val ↔ Relation.EqvGen rearrange x.val y.val :=
  Raw.reconstruction (coverage.visible (signature.fragment x.property.1 object rfl) x.property.1)

theorem characteristic (object : isObjectPattern x.val = true) :
    ∃ φ, ∀ y : State (At rhoCalc free) (Γ,.base c),
      GSLT.HigherOrderModal.Holds (observer base env free) φ y ↔
        ReferenceStep.Equivalent env rhoCalc x.val.eraseBinderMetadata y.val.eraseBinderMetadata :=
  Declared.characteristic signature.toSignature coverage
    (signature.fragment x.property.1 object rfl)

end Rho

end Declared

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

