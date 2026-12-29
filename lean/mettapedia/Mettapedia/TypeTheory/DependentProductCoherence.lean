module

public import Mettapedia.TypeTheory.DependentProductComparison
public import Mettapedia.TypeTheory.PresheafPiIndexedCwfBridge

/-!
# Coherence of the dependent product comparison

Even before invertibility, the comparison preserves identities and composes
in the order of substitution. For the presheaf substitutions of the existing
CwF bridge this canonical map is the inverse of its formation isomorphism.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.DependentProductComparison

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open Mettapedia.TypeTheory.CategoryOfElementsBaseChange
open Mettapedia.TypeTheory.CategoryIndexedFamilyCwf
open Mettapedia.TypeTheory.CategoryIndexedFamilyGeneralPi

universe u

variable {X Y Z : Type u} [SmallCategory X] [SmallCategory Y] [SmallCategory Z]
  (σ : X ⥤ Y) (A : Y ⥤ Type u) (B : A.Elements ⥤ Type u)

theorem compare_identity :
    compare (𝟭 Y) A B = 𝟙 (product A B) := by
  symm
  refine unique (𝟭 Y) A B (𝟙 (product A B)) ?_
  change whiskerLeft (projection A) (𝟙 (product A B)) ≫ evaluation A B =
    whiskerLeft (𝟭 A.Elements) (evaluation A B)
  erw [whiskerLeft_id, Category.id_comp]
  rfl

theorem compare_comp (τ : Z ⥤ X) :
    compare (τ ⋙ σ) A B =
      whiskerLeft τ (compare σ A B) ≫
        compare τ (σ ⋙ A) (mapPrecompElements σ A ⋙ B) := by
  symm
  refine unique (τ ⋙ σ) A B (whiskerLeft τ (compare σ A B) ≫
    compare τ (σ ⋙ A) (mapPrecompElements σ A ⋙ B)) ?_
  let L := mapPrecompElements σ A
  let M := mapPrecompElements τ (σ ⋙ A)
  apply NatTrans.ext
  funext i
  let c := (compare σ A B).app (τ.obj i.obj)
  have first := NatTrans.congr_app (evaluation_square σ A B) (M.obj i)
  have second := NatTrans.congr_app (evaluation_square τ (σ ⋙ A) (L ⋙ B)) i
  exact (Category.assoc c ((compare τ (σ ⋙ A) (L ⋙ B)).app i.obj)
    ((evaluation (τ ⋙ σ ⋙ A) (M ⋙ L ⋙ B)).app i)).trans
      ((congrArg (c ≫ ·) second).trans first)

theorem stable_identity (A : Y ⥤ Type u) : Stable (𝟭 Y) A := by
  intro B
  rw [compare_identity]
  exact inferInstanceAs (IsIso (𝟙 (product A B)))

theorem stable_comp (τ : Z ⥤ X) (first : Stable σ A) (second : Stable τ (σ ⋙ A)) :
    Stable (τ ⋙ σ) A := by
  intro B
  rw [compare_comp]
  let h₁ := first B
  let h₂ := second (mapPrecompElements σ A ⋙ B)
  exact inferInstanceAs (IsIso (whiskerLeft τ (compare σ A B) ≫
    compare τ (σ ⋙ A) (mapPrecompElements σ A ⋙ B)))

open PresheafPiIndexedCwfBridge

theorem compare_presheaf {source target : X ⥤ Type u} (change : source ⟶ target)
    (domain : target.Elements ⥤ Type u) (body : domain.Elements ⥤ Type u) :
    compare change.mapElements domain body =
      (presheafGeneralPi_formation_baseChangeIso change domain body).inv := by
  symm
  apply unique
  let c := presheafGeneralPi_formation_baseChangeIso change domain body
  exact ((isoWhiskerLeft (projection (change.mapElements ⋙ domain)) c).inv_comp_eq).2
    (presheafGeneralPi_evaluation_baseChange change domain body).symm

theorem presheaf_stable {source target : X ⥤ Type u} (change : source ⟶ target)
    (domain : target.Elements ⥤ Type u) :
    Stable change.mapElements domain := by
  intro B
  rw [compare_presheaf]
  exact inferInstanceAs (IsIso (presheafGeneralPi_formation_baseChangeIso change domain B).inv)

theorem presheaf_exact {source target : X ⥤ Type u} (change : source ⟶ target)
    (domain : target.Elements ⥤ Type u) :
    (square change.mapElements domain).GuitartExact :=
  (stable_iff _ _).mp (presheaf_stable change domain)

end Mettapedia.TypeTheory.DependentProductComparison

