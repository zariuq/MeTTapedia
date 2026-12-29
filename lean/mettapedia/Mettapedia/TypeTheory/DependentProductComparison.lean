module

public import Mettapedia.TypeTheory.RightKanExactness
public import Mettapedia.TypeTheory.CategoryIndexedFamilyGeneralPi
public import Mettapedia.TypeTheory.CategoryOfElementsBaseChange

/-!
# The exact substitution boundary for category-indexed dependent products

For an arbitrary substitution the canonical comparison goes from the
restricted product to the product after restriction. It always commutes
with evaluation and abstraction. Its invertibility for every dependent
body is equivalent to Guitart exactness of the evidence-bearing square.
A family of Boolean-valued probes detects failure at an actual endpoint.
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

abbrev projection {X : Type u} [SmallCategory X] (A : X ⥤ Type u) :=
  Functor.Elements.π A

noncomputable abbrev product {X : Type u} [SmallCategory X] (A : X ⥤ Type u)
    (B : A.Elements ⥤ Type u) :=
  generalPiFamily (context := Cat.of X) A B

noncomputable abbrev evaluation {X : Type u} [SmallCategory X] (A : X ⥤ Type u)
    (B : A.Elements ⥤ Type u) :=
  generalPiEvaluation (context := Cat.of X) A B

def square :
    TwoSquare (projection (σ ⋙ A)) (mapPrecompElements σ A) σ (projection A) :=
  𝟙 _

noncomputable def compare :
    σ ⋙ product A B ⟶ product (σ ⋙ A) (mapPrecompElements σ A ⋙ B) :=
  generalPiTranspose (context := Cat.of X) (σ ⋙ A)
    (source := σ ⋙ product A B) (codomain := mapPrecompElements σ A ⋙ B)
    (whiskerLeft (mapPrecompElements σ A) (evaluation A B))

theorem compare_kan :
    compare σ A B = (square σ A).ranBaseChange.app B := by
  apply ((generalPiAdjunction (context := Cat.of X) (σ ⋙ A)).homEquiv
    (σ ⋙ product A B) (mapPrecompElements σ A ⋙ B)).symm.injective
  change _ = (((projection (σ ⋙ A)).ranAdjunction _).homEquiv _ _).symm
    ((((projection (σ ⋙ A)).ranAdjunction _).homEquiv _ _)
      (((RightExtension.mk _ ((projection A).ranCounit.app B)).compTwoSquare
        (square σ A)).hom))
  unfold compare generalPiTranspose
  erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  apply NatTrans.ext
  funext i
  simp [RightExtension.compTwoSquare, square, evaluation, generalPiEvaluation,
    weaken, projection, ranCounit]
  change ((projection A).rightKanExtensionCounit B).app ((mapPrecompElements σ A).obj i) =
    ((projection A).ran.obj B).map (𝟙 (σ.obj i.obj)) ≫
      ((projection A).rightKanExtensionCounit B).app ((mapPrecompElements σ A).obj i)
  exact ((congrArg (· ≫ ((projection A).rightKanExtensionCounit B).app
    ((mapPrecompElements σ A).obj i)) (((projection A).ran.obj B).map_id _)).trans
      (Category.id_comp _)).symm

theorem evaluation_square :
    whiskerLeft (projection (σ ⋙ A)) (compare σ A B) ≫
      evaluation (σ ⋙ A) (mapPrecompElements σ A ⋙ B) =
      whiskerLeft (mapPrecompElements σ A) (evaluation A B) :=
  generalPi_beta (context := Cat.of X) (σ ⋙ A) (source := σ ⋙ product A B)
    (codomain := mapPrecompElements σ A ⋙ B) _

theorem unique (candidate : σ ⋙ product A B ⟶ product (σ ⋙ A) (mapPrecompElements σ A ⋙ B))
    (law : whiskerLeft (projection (σ ⋙ A)) candidate ≫
      evaluation (σ ⋙ A) (mapPrecompElements σ A ⋙ B) =
      whiskerLeft (mapPrecompElements σ A) (evaluation A B)) :
    candidate = compare σ A B := by
  rw [← generalPi_eta (context := Cat.of X) (σ ⋙ A) (source := σ ⋙ product A B)
    (codomain := mapPrecompElements σ A ⋙ B) candidate]
  exact congrArg (generalPiTranspose (context := Cat.of X) (σ ⋙ A)
    (source := σ ⋙ product A B) (codomain := mapPrecompElements σ A ⋙ B)) law

theorem transpose_iff {F : Y ⥤ Type u} (body : projection A ⋙ F ⟶ B)
    (candidate : F ⟶ product A B) :
    candidate = generalPiTranspose (context := Cat.of Y) A (source := F) (codomain := B) body ↔
      whiskerLeft (projection A) candidate ≫ evaluation A B = body := by
  constructor
  · rintro rfl
    exact generalPi_beta (context := Cat.of Y) A (source := F) (codomain := B) body
  · intro h
    exact (generalPi_eta (context := Cat.of Y) A (source := F) (codomain := B) candidate).symm.trans
      (congrArg (generalPiTranspose (context := Cat.of Y) A (source := F) (codomain := B)) h)

/-- This substitution law for lambda does not require invertibility. -/
theorem transpose {F : Y ⥤ Type u} (body : projection A ⋙ F ⟶ B) :
    whiskerLeft σ (generalPiTranspose (context := Cat.of Y) A
      (source := F) (codomain := B) body) ≫ compare σ A B =
    generalPiTranspose (context := Cat.of X) (σ ⋙ A)
      (source := σ ⋙ F) (codomain := mapPrecompElements σ A ⋙ B)
      (whiskerLeft (mapPrecompElements σ A) body) := by
  let L := mapPrecompElements σ A
  let app := generalPiTranspose (context := Cat.of Y) A
    (source := F) (codomain := B) body
  apply (transpose_iff (σ ⋙ A) (L ⋙ B) (F := σ ⋙ F)
    (whiskerLeft L body) _).mpr
  have beta : whiskerLeft (projection A) app ≫ evaluation A B = body :=
    generalPi_beta (context := Cat.of Y) A (source := F) (codomain := B) body
  apply NatTrans.ext
  funext i
  have cmp := NatTrans.congr_app (evaluation_square σ A B) i
  have ev := NatTrans.congr_app beta (L.obj i)
  exact (Category.assoc (app.app (σ.obj i.obj)) ((compare σ A B).app i.obj)
    ((evaluation (σ ⋙ A) (L ⋙ B)).app i)).trans
      ((congrArg (app.app (σ.obj i.obj) ≫ ·) cmp).trans ev)

def Stable : Prop := ∀ B : A.Elements ⥤ Type u, IsIso (compare σ A B)

theorem stable_iff : Stable σ A ↔ (square σ A).GuitartExact := by
  unfold Stable
  simp only [compare_kan]
  exact RightKanExactness.exact_iff _

theorem boolean_tests_iff :
    Stable σ A ↔ ∀ y : A.Elements,
      IsIso (compare σ A (RightKanExactness.probes y (ULift.{u} Bool))) := by
  rw [stable_iff]
  simp only [compare_kan]
  exact (RightKanExactness.probes_iff _).symm

theorem obstruction (failed : ¬ Stable σ A) :
    ∃ y : A.Elements, ¬ IsIso (compare σ A (RightKanExactness.probes y (ULift.{u} Bool))) :=
  not_forall.mp (mt (boolean_tests_iff σ A).mpr failed)

end Mettapedia.TypeTheory.DependentProductComparison

