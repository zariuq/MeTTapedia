module

public import Mettapedia.CategoryTheory.Bekic
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Boundaries of simultaneous recursion

Taking the covariant powerset of the helper carrier leaves no initial
algebra. Even when the helper equation has an initial solution at every
parameter, adding an unreachable value to either carrier destroys
initiality of the simultaneous algebra.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.Bekic.Controls

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Endofunctor (Algebra)
open scoped _root_.CategoryTheory.Prod

universe u

/-- The covariant action is direct image. -/
def power : Type u ⥤ Type u where
  obj X := Set X
  map f := ↾(Set.image f)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro s
    exact Set.image_id s
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    exact (Set.image_image g f s).symm

/-- Lambek's lemma would give a surjection from the carrier onto its powerset. -/
theorem no_power_helper (X : Type u) :
    ¬ ∃ A : Algebra (fibre (_root_.CategoryTheory.Prod.snd (Type u) (Type u) ⋙ power) X),
      Nonempty (IsInitial A) := by
  rintro ⟨A,⟨h⟩⟩
  apply Function.cantor_surjective (α := A.a) (Algebra.Initial.strInv h)
  intro s
  exact ⟨A.str s,congrArg (fun f => f s) (Algebra.Initial.right_inv h)⟩

/-- Two public constructors and a helper copying the public type. -/
abbrev tags : Type × Type ⥤ Type := (Functor.const _).obj Bool
abbrev copy : Type × Type ⥤ Type := _root_.CategoryTheory.Prod.fst _ _

def copyAlgebra (X : Type) : Algebra (fibre copy X) := ⟨X,𝟙 X⟩

def copyInitial (X : Type) : IsInitial (copyAlgebra X) :=
  IsInitial.ofUniqueHom (fun B => ⟨B.str,by
    change 𝟙 X ≫ B.str = 𝟙 X ≫ B.str
    rfl⟩) (by
      intro B m
      apply Algebra.ext
      have eq : 𝟙 X ≫ B.str = 𝟙 X ≫ m.f := m.h
      erw [Category.id_comp, Category.id_comp] at eq
      exact eq.symm)

abbrev publicTheory := nested tags copy copyAlgebra copyInitial
abbrev simultaneous := joint tags copy

def tagInitial (X : Algebra publicTheory) (same : X.a = Bool)
    (action : ∀ b : Bool, X.str b = cast same.symm b) : IsInitial X := by
  rcases X with ⟨carrier,str⟩
  change carrier = Bool at same
  subst carrier
  have eq : str = 𝟙 Bool := ConcreteCategory.hom_ext _ _ action
  subst str
  refine IsInitial.ofUniqueHom (fun B => ⟨B.str,rfl⟩) ?_
  intro B m
  apply Algebra.ext
  have eq : 𝟙 Bool ≫ B.str = 𝟙 Bool ≫ m.f := m.h
  erw [Category.id_comp, Category.id_comp] at eq
  exact eq.symm

abbrev Extra := Bool ⊕ Unit

def publicExtra : Algebra simultaneous :=
  ⟨(Extra,Extra), (↾(Sum.inl : Bool → Extra)) ×ₘ 𝟙 Extra⟩

def helperExtra : Algebra simultaneous :=
  ⟨(Bool,Extra), 𝟙 Bool ×ₘ (↾(Sum.inl : Bool → Extra))⟩

private theorem unreachable {L : Type ⥤ Type} (A : Algebra L)
    (absent : ∃ x : A.a, ∀ y, A.str y ≠ x) : ¬ Nonempty (IsInitial A) := by
  rintro ⟨h⟩
  obtain ⟨x,hx⟩ := absent
  exact hx (Algebra.Initial.strInv h x) (congrArg (fun f => f x) (Algebra.Initial.left_inv h))

theorem public_only :
    Nonempty (IsInitial ((collapse tags copy copyAlgebra copyInitial).obj helperExtra)) ∧
    ¬ Nonempty (IsInitial helperExtra) := by
  refine ⟨⟨tagInitial _ rfl (fun _ => rfl)⟩,fun i => ?_⟩
  have wrong := ((joint_iff tags copy copyAlgebra copyInitial helperExtra).mp i).2
  exact unreachable _ ⟨Sum.inr (),fun _ => by exact Sum.inl_ne_inr⟩ wrong

theorem helper_only :
    Nonempty (IsInitial (auxiliary tags copy publicExtra)) ∧
    ¬ Nonempty (IsInitial publicExtra) := by
  refine ⟨⟨copyInitial Extra⟩,fun i => ?_⟩
  have wrong := ((joint_iff tags copy copyAlgebra copyInitial publicExtra).mp i).1
  exact unreachable _ ⟨Sum.inr (),fun _ => by exact Sum.inl_ne_inr⟩ wrong

end Mettapedia.CategoryTheory.Bekic.Controls
