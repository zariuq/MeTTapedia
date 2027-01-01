module

import all Init.Data.Repr
public import Mettapedia.OSLF.Framework.ObserverMixedControls
public import Mettapedia.OSLF.Framework.ObserverDeclaredRho

/-!
# Declared equations on mixed unary and multiple receivers

The additional receiver has no collection field and changes no parallel
law. The witness below contains both sorts of binder and a parallel
composition inside the body of the outer input.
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

namespace Multiple

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.DerivedEquationCompleteness
open Many.Controls (language declaration)

theorem algebra :
    AlgebraRule language pparRule .hashBag { flatten := true, unit := some "PZero" } where
  authored := .tail _ pparRule_mem
  declared := rhoParallelAlgebra.declared
  selfSorted := rhoParallelAlgebra.selfSorted
  unitAuthored := by
    intro unit h
    obtain ⟨r,member,rest⟩ := rhoParallelAlgebra.unitAuthored unit h
    exact ⟨r,.tail _ member,rest⟩

theorem signature : Signature language where
  fields r member ordinary := by
    have h : language.terms.all (fun r => bare r || objectFields r) = true := by decide +kernel
    exact (Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp h r member)).resolve_left
      (mt bare_iff.mp ordinary)
  carriers r member n e args := by
    rcases List.mem_cons.mp member with rfl|prior
    · cases args
    obtain ⟨rfl,_,rfl⟩ := Rho.bare_origin prior args
    exact ⟨rfl,rfl,_,algebra,rfl⟩

def lift {Γ : List TypeExpr} {c : String}
    (x : State (Sorted.At language FreeTypeContext.empty) (Γ,.base c)) :
    State (At language FreeTypeContext.empty) (Γ,.base c) := ⟨x.val,x.property,rfl⟩

theorem all {free : FreeTypeContext} {i : Sorted.Context}
    {x y : State (At language free) i} (frag : Fragment [0,2] x.val) :
    (model base Witness.extensions .hashBag env language free).Bisimilar i x y ↔
      ReferenceStep.Equivalent env language x.val.eraseBinderMetadata y.val.eraseBinderMetadata :=
  (reconstruction signature Witness.covers frag).1

theorem mixed_class :
    ∃ φ, ∀ y : State (At language FreeTypeContext.empty) Witness.context,
      GSLT.HigherOrderModal.Holds (model base Witness.extensions .hashBag env language
        FreeTypeContext.empty) φ y ↔
        ReferenceStep.Equivalent env language Witness.source.eraseBinderMetadata y.val.eraseBinderMetadata :=
  characteristic (x := lift Witness.initial) signature Witness.covers Witness.fragment

end Multiple

end Declared

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

