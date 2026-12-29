module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadReductionModel

/-!
# Composition of reductions on constants

The second conversion can identify a translated constant with a
further expansion at the translated type. Before transitivity, the
first conversion casts that type back to the original signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)

namespace HeadAction

open TypeGeneration (Generation)

variable {a t u : Theory} {φ ψ : Expr → Expr} {U : Nat} {x y T : Expr}

theorem Interprets.empty (h : Interprets t u φ)
    (d : Revision.Derives t U .safe [] x y T) : Revision.Derives u U .safe [] (φ x) (φ y) (φ T) :=
  (h.morphism U).map_derives d

theorem Interprets.compose (second : Interprets t u φ) (first : Interprets a t ψ) :
    Interprets a u (φ ∘ ψ) where
  source := first.source
  target := second.target
  record _ _ hit kind := by
    obtain ⟨mid,fixed,name⟩ := first.record hit kind
    obtain ⟨final,fixed',name'⟩ := second.record mid kind
    refine ⟨final,?_,?_⟩
    · rw [Function.comp_apply,fixed,fixed']
    · intro ls
      rw [Function.comp_apply,name,name']
  projections _ h := second.projections (first.projections h)
  eta _ h := second.eta (first.eta h)
  literals hit i := by
    have mid := (first.record hit .family).1
    rw [Function.comp_apply,first.literals hit,second.literals mid]
  action := second.action.compose first.action
  closed := second.closed
  constant _ _ _ _ _ hit legal scope wf wf' size eq :=
    second.empty (first.constant hit legal scope wf wf' size eq)
  delta _ _ _ _ _ hit legal val scope body wf size :=
    second.empty (first.delta hit legal val scope body wf size)
  equation _ _ _ law legal left right ty wf size :=
    second.empty (first.equation law legal left right ty wf size)

theorem Reduction.compose (second : Reduction t u φ) (first : Reduction a t ψ)
    (start : Generation a .safe) (middle : Generation t .safe) :
    Reduction a u (φ ∘ ψ) where
  forward := second.forward.compose first.forward
  backward := first.backward.compose second.backward
  fresh _ absent := by
    obtain ⟨old,fixed⟩ := first.fresh absent
    obtain ⟨free,fixed'⟩ := second.fresh old
    refine ⟨free,?_⟩
    intro ls
    rw [Function.comp_apply,fixed,fixed']
  reduces := by
    intro U c ci ls seen legal dom wf size
    have head := first.reduces seen legal dom wf size
    obtain ⟨_,type⟩ := start.types.constant seen legal wf size
    have cast := first.reduces.term first.forward.action start
      (P := NameAvailable a.visible .safe) .initial type
    have translated := first.forward.constant seen legal dom wf wf size (ReferenceConversion.reflexive _)
    have next := second.reduces.term second.forward.action middle
      (P := NameAvailable t.visible .safe) .initial translated
    exact head.trans (.defeqDF cast.symm (first.backward.empty next))

theorem RankedImage.pullback (first : Reduction a t ψ) (start : Generation a .safe)
    (middle : Generation t .safe) (later : RankedImage t) : RankedImage a := by
  obtain ⟨_,_,second,valid,model⟩ := later
  exact ⟨_,_,second.compose first start middle,valid,model⟩

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
