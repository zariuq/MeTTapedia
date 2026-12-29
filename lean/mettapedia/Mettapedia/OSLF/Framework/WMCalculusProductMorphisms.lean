module

public import Mettapedia.OSLF.Framework.WMCalculusProducts

/-!
# Maps between constructor interpretations of the combined WM language

The eight equations here are necessary and sufficient for a natural map on
all supported contexts. The characterization refers only to the constructor
reduct. The separately supplied world constants and query names and the
external scope predicate are not among those constructors.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.WMCalculusProducts

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.OSLF.Binding Mettapedia.OSLF.Binding.Syntactic
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.WMCalculusSupportedContextCategory
open Mettapedia.OSLF.Framework.WMCalculusCombinedIntrinsicTransport (CombinedSignature)
open Mettapedia.OSLF.Framework.WMCalculusCombinedConcreteReading
open Mettapedia.OSLF.Framework.WMCalculusCombinedFirstOrderSemantics

variable {State Query Ev Ov Scope State' Query' Ev' Ov' Scope' : Type}
  {Γ : Ctx CombinedSignature} {s : TypeExpr} {t : Term CombinedSignature Γ s}

@[ext] structure ConstructorMap (M : CombinedReading State Query Ev Ov Scope)
    (N : CombinedReading State' Query' Ev' Ov' Scope') where
  app : ∀ r, Carrier State Query Ev Ov Scope r → Carrier State' Query' Ev' Ov' Scope' r
  revise : ∀ x y, app StateSort (M.core.revise x y) =
    N.core.revise (app StateSort x) (app StateSort y)
  extract : ∀ x q, app EvidenceSort (M.core.extract x q) =
    N.core.extract (app StateSort x) (app QuerySort q)
  combine : ∀ x y, app EvidenceSort (M.core.combine x y) =
    N.core.combine (app EvidenceSort x) (app EvidenceSort y)
  zero : app EvidenceSort M.core.zero = N.core.zero
  merge : ∀ x y, app StateSort (M.overlapMerge x y) =
    N.overlapMerge (app StateSort x) (app StateSort y)
  factor : ∀ x y q, app OverlapSort (M.overlapFactor x y q) =
    N.overlapFactor (app StateSort x) (app StateSort y) (app QuerySort q)
  correct : ∀ x y i, app EvidenceSort (M.overlapCorrect x y i) =
    N.overlapCorrect (app EvidenceSort x) (app EvidenceSort y) (app OverlapSort i)
  forget : ∀ k x, app StateSort (M.forget k x) =
    N.forget (app ScopeSort k) (app StateSort x)

variable {M : CombinedReading State Query Ev Ov Scope}
  {N : CombinedReading State' Query' Ev' Ov' Scope'}

namespace ConstructorMap

theorem denote (f : ConstructorMap M N) (h : FirstOrder t)
    (v : Env State Query Ev Ov Scope Γ) :
    f.app s (FirstOrder.denote M v h) =
      FirstOrder.denote N (fun r i => f.app r (v r i)) h := by
  induction h with
  | «variable» i => rfl
  | zero => exact f.zero
  | revise _ _ ih jh => rw [FirstOrder.denote, f.revise, ih, jh]; rfl
  | extract _ _ ih jh => rw [FirstOrder.denote, f.extract, ih, jh]; rfl
  | combine _ _ ih jh => rw [FirstOrder.denote, f.combine, ih, jh]; rfl
  | overlapMerge _ _ ih jh => rw [FirstOrder.denote, f.merge, ih, jh]; rfl
  | overlapFactor _ _ _ ih jh kh => rw [FirstOrder.denote, f.factor, ih, jh, kh]; rfl
  | overlapCorrect _ _ _ ih jh kh => rw [FirstOrder.denote, f.correct, ih, jh, kh]; rfl
  | forget _ _ ih jh => rw [FirstOrder.denote, f.forget, ih, jh]; rfl

noncomputable def toHom (f : ConstructorMap M N) :
    Pointwise.Hom (coordinates M).algebra (coordinates N).algebra where
  app := f.app
  respects := by
    intro Γ s t permitted v
    obtain ⟨h⟩ := permitted
    exact (congrArg (f.app s) (eval_eq M h v)).trans
      ((f.denote h v).trans (eval_eq N h _).symm)

theorem fold_map (f : Pointwise.Hom (coordinates M).algebra (coordinates N).algebra)
    (h : FirstOrder t) (v : Env State Query Ev Ov Scope Γ) :
    f.app s (FirstOrder.denote M v h) =
      FirstOrder.denote N (fun r i => f.app r (v r i)) h :=
  (congrArg (f.app s) (eval_eq M h v)).symm.trans
    ((f.respects (t := t) ⟨h⟩ v).trans (eval_eq N h _))

def two {A : TypeExpr → Type} {a b : TypeExpr} (x : A a) (y : A b) :
    Pointwise.Values (S := CombinedSignature) A [a,b]
  | _, .zero => x
  | _, .succ .zero => y
  | _, .succ (.succ i) => nomatch i

def three {A : TypeExpr → Type} {a b c : TypeExpr} (x : A a) (y : A b) (z : A c) :
    Pointwise.Values (S := CombinedSignature) A [a,b,c]
  | _, .zero => x
  | _, .succ .zero => y
  | _, .succ (.succ .zero) => z
  | _, .succ (.succ (.succ i)) => nomatch i

/-- Probes at the actual constructor arities recover every homomorphism
equation, including the two different ternary operations. -/
noncomputable def ofHom (f : Pointwise.Hom (coordinates M).algebra (coordinates N).algebra) :
    ConstructorMap M N where
  app := f.app
  revise x y := fold_map (Γ := [StateSort, StateSort]) f
    (.revise (.variable .zero) (.variable (.succ .zero))) (two x y)
  extract x q := fold_map (Γ := [StateSort, QuerySort]) f
    (.extract (.variable .zero) (.variable (.succ .zero))) (two x q)
  combine x y := fold_map (Γ := [EvidenceSort, EvidenceSort]) f
    (.combine (.variable .zero) (.variable (.succ .zero))) (two x y)
  zero := fold_map (Γ := []) f .zero (fun _ i => nomatch i)
  merge x y := fold_map (Γ := [StateSort, StateSort]) f
    (.overlapMerge (.variable .zero) (.variable (.succ .zero))) (two x y)
  factor x y q := fold_map (Γ := [StateSort, StateSort, QuerySort]) f
    (.overlapFactor (.variable .zero) (.variable (.succ .zero)) (.variable (.succ (.succ .zero))))
    (three x y q)
  correct x y i := fold_map (Γ := [EvidenceSort, EvidenceSort, OverlapSort]) f
    (.overlapCorrect (.variable .zero) (.variable (.succ .zero)) (.variable (.succ (.succ .zero))))
    (three x y i)
  forget k x := fold_map (Γ := [ScopeSort, StateSort]) f
    (.forget (.variable .zero) (.variable (.succ .zero))) (two k x)

noncomputable def homEquiv (M : CombinedReading State Query Ev Ov Scope)
    (N : CombinedReading State' Query' Ev' Ov' Scope') :
    ConstructorMap M N ≃ Pointwise.Hom (coordinates M).algebra (coordinates N).algebra :=
  ⟨toHom, ofHom, fun _ => ConstructorMap.ext rfl, fun _ => Pointwise.Hom.ext rfl⟩

noncomputable def natural (M : CombinedReading State Query Ev Ov Scope)
    (N : CombinedReading State' Query' Ev' Ov' Scope') :
    ConstructorMap M N ≃ (environmentFunctor M ⟶ environmentFunctor N) :=
  (homEquiv M N).trans ((coordinates M).maps (coordinates N))

theorem component (f : ConstructorMap M N) (v : Env State Query Ev Ov Scope Γ)
    (s : TypeExpr) (i : Var Γ s) :
    (natural M N f).app (context Γ) v s i = f.app s (v s i) := rfl

end ConstructorMap

end Mettapedia.OSLF.Framework.WMCalculusProducts

