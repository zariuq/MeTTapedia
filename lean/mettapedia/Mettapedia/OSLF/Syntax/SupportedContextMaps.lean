module

public import Mettapedia.OSLF.Syntax.SupportedContextAlgebra

/-!
# Natural transformations of supported context models

Reading singleton contexts gives the carrier maps. Naturality at projections
forces the action on every tuple, and naturality at term arrows is precisely
preservation of the supported operations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Syntactic.Pointwise

open CategoryTheory CategoryTheory.Limits

variable {S : Signature} {P : MorphismProperty (Ctxt S)} [P.IsMultiplicative]
  {D : Pointwise P} {F G : WideSubcategory P ⥤ Type} {A B : S.Srt → Type}
  {Γ : Ctx S} {s : S.Srt}

def singleValues (A : S.Srt → Type) (s : S.Srt) :
    Values (S := S) A [s] ≃ A s where
  toFun x := x _ .zero
  invFun x := fun _ i =>
    match i with
    | .zero => x
    | .succ v => nomatch v
  left_inv x := by
    funext r v
    cases v with
    | zero => rfl
    | succ w => cases w
  right_inv _ := rfl

/-- A map of the term algebras. -/
@[ext] structure Hom (L : Algebra D A) (R : Algebra D B) where
  app : ∀ s, A s → B s
  respects : ∀ {Γ : Ctx S} {s : S.Srt} {t : Term S Γ s} (h : D.allowed t)
    (v : Values (S := S) A Γ), app s (L.eval h v) =
      R.eval h (fun r i => app r (v r i))

namespace Coordinates

variable (C : Coordinates D F A) (H : Coordinates D G B)

/-- A carrier map determines its semantics on every environment. -/
def transform (f : Hom C.algebra H.algebra) : F ⟶ G where
  app X := TypeCat.ofHom fun x =>
    (H.read X).symm fun s i => f.app s (C.read X x s i)
  naturality := by
    intro X Y σ
    apply ConcreteCategory.hom_ext
    intro x
    apply (H.read Y).injective
    change H.read Y ((H.read Y).symm _) = H.read Y (G.map σ ((H.read X).symm _))
    rw [Equiv.apply_symm_apply]
    funext r i
    rw [H.component, Equiv.apply_symm_apply]
    exact (congrArg (f.app r) (C.component σ x r i)).trans
      (f.respects ((D.maps _).mp σ.property r i) (C.read X x))

def onValues (f : F ⟶ G) (s : S.Srt) (v : A s) : B s :=
  H.read _ (f.app (Obj P [s]) ((C.read _).symm
    ((singleValues (S := S) A s).symm v))) s .zero

theorem onValues_single (f : F ⟶ G) (s : S.Srt) (x : F.obj (Obj P [s])) :
    C.onValues H f s (C.read _ x s .zero) = H.read _ (f.app _ x) s .zero := by
  let e := (C.read (Obj P [s])).trans (singleValues (S := S) A s)
  change H.read _ (f.app _ (e.symm (e x))) s .zero = _
  rw [Equiv.symm_apply_apply]

theorem onValues_slot (f : F ⟶ G) (X : WideSubcategory P)
    (x : F.obj X) (s : S.Srt) (i : Var X.obj.vars s) :
    H.read X (f.app X x) s i = C.onValues H f s (C.read X x s i) := by
  rw [← C.project, C.onValues_single, ← H.project, ← ConcreteCategory.comp_apply,
    ← f.naturality, ConcreteCategory.comp_apply]

def hom (f : F ⟶ G) : Hom C.algebra H.algebra where
  app := C.onValues H f
  respects := by
    intro Γ s t ht v
    change C.onValues H f s (C.eval ht v) = H.eval ht _
    have hv : (fun r i => C.onValues H f r (v r i)) =
        H.read _ (f.app (Obj P Γ) ((C.read _).symm v)) := by
      funext r i
      rw [C.onValues_slot, Equiv.apply_symm_apply]
    rw [hv, eval, C.onValues_single, ← ConcreteCategory.comp_apply, f.naturality,
      ConcreteCategory.comp_apply, eval, Equiv.symm_apply_apply]

def maps : Hom C.algebra H.algebra ≃ (F ⟶ G) where
  toFun := C.transform H
  invFun := C.hom H
  left_inv f := by
    apply Hom.ext
    funext s v
    change C.onValues H (C.transform H f) s v = _
    unfold onValues
    change H.read (Obj P [s]) ((H.read _).symm _) s .zero = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  right_inv f := by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro x
    apply (H.read X).injective
    change H.read _ ((H.read _).symm _) = _
    rw [Equiv.apply_symm_apply]
    funext s i
    exact (C.onValues_slot H f X x s i).symm

end Coordinates

end Mettapedia.OSLF.Binding.Syntactic.Pointwise

