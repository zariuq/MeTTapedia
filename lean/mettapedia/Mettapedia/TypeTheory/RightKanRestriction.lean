module

public import Mathlib.CategoryTheory.GuitartExact.KanExtension
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Restriction of dependent sections along a square

The value of a right Kan extension at x is the family of answers, natural
in the dependent endpoint, to all arrows out of x. The comparison along
a square acts by precomposition with its universal factorization map.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.RightKanExactness

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite

universe u

variable {C₁ C₂ C₃ C₄ : Type u} [SmallCategory C₁] [SmallCategory C₂]
  [SmallCategory C₃] [SmallCategory C₄] {T : C₁ ⥤ C₂} {L : C₁ ⥤ C₃}
  {R : C₂ ⥤ C₄} {B : C₃ ⥤ C₄} (w : TwoSquare T L R B)

abbrev routes (B : C₃ ⥤ C₄) (x : C₄) := B ⋙ coyoneda.obj (op x)

variable {F : C₃ ⥤ Type u} {x : C₂}

def restrict (a : routes B (R.obj x) ⟶ F) : routes T x ⟶ L ⋙ F where
  app i := TypeCat.ofHom fun p => a.app (L.obj i) (R.map p ≫ w.app i)
  naturality := by
    intro i j k
    apply ConcreteCategory.hom_ext
    intro p
    have e : R.map (p ≫ T.map k) ≫ w.app j =
        (R.map p ≫ w.app i) ≫ B.map (L.map k) := by
      rw [R.map_comp, Category.assoc, Category.assoc]
      exact congrArg (R.map p ≫ ·) (w.naturality k)
    exact (congrArg (a.app _) e).trans (a.naturality_apply (L.map k) _)

/-- The restriction's pointwise formula. -/
theorem restrict_apply (a : routes B (R.obj x) ⟶ F) (i : C₁) (p : x ⟶ T.obj i) :
    (restrict w a).app i p = a.app (L.obj i) (R.map p ≫ w.app i) := rfl

noncomputable def answers (K : C₄ ⥤ Type u) (ε : B ⋙ K ⟶ F)
    [K.IsRightKanExtension ε] (x : C₄) :
    K.obj x ≃ (routes B x ⟶ F) :=
  coyonedaEquiv.symm.trans (homEquivOfIsRightKanExtension K ε _)

theorem answers_apply (K : C₄ ⥤ Type u) (ε : B ⋙ K ⟶ F)
    [K.IsRightKanExtension ε] {z : C₄} (v : K.obj z) (y : C₃) (p : z ⟶ B.obj y) :
    (answers K ε z v).app y p = ε.app y (K.map p v) := rfl

theorem restrict_answers (K : C₄ ⥤ Type u) (ε : B ⋙ K ⟶ F)
    [K.IsRightKanExtension ε]
    [(R ⋙ K).IsRightKanExtension ((RightExtension.mk K ε).compTwoSquare w).hom]
    (x : C₂) (v : K.obj (R.obj x)) :
    restrict w (answers K ε (R.obj x) v) =
      answers (R ⋙ K) ((RightExtension.mk K ε).compTwoSquare w).hom x v := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro p
  change ε.app _ (K.map (R.map p ≫ w.app i) v) = _
  rw [K.map_comp]
  rfl

/-- An invertible base-change comparison is exactly enough to reconstruct
the whole natural answer family from its restriction. -/
theorem restrict_bijective (x : C₂) (F : C₃ ⥤ Type u)
    (h : IsIso (w.ranBaseChange.app F)) :
    Function.Bijective (restrict w (x := x) (F := F)) := by
  have hp := (w.isIso_ranBaseChange_app_iff F).mp h
  let ε := B.ranCounit.app F
  let K := B.ran.obj F
  let keep : (R ⋙ K).IsRightKanExtension ((RightExtension.mk K ε).compTwoSquare w).hom := hp
  let a := answers K ε (R.obj x)
  let b := answers (R ⋙ K) ((RightExtension.mk K ε).compTwoSquare w).hom x
  have eq : restrict w (x := x) (F := F) = a.symm.trans b := by
    funext d
    obtain ⟨v, rfl⟩ := a.surjective d
    change restrict w (a v) = b (a.symm (a v))
    rw [Equiv.symm_apply_apply]
    exact restrict_answers w K ε x v
  rw [eq]
  exact (a.symm.trans b).bijective

end Mettapedia.TypeTheory.RightKanExactness

