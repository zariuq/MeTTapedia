module

public import Mettapedia.TypeTheory.DependentProductComparison

/-!
# When every change of context preserves a dependent product

Fix the argument family. Base change is invertible for every substitution
and every dependent body precisely when the family transports arguments
bijectively. It is enough to test the inclusions of single contexts. For
a fixed substitution a weaker sufficient condition only checks arrows out
of image objects. These claims are about proof-relevant, covariant families.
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

variable {σ A}

/-- All arguments at future endpoints can be brought back along the route,
with a unique preimage. -/
def Reversible (A : Y ⥤ Type u) : Prop :=
  ∀ {y z : Y} (p : y ⟶ z), Function.Bijective (A.map p)

def ReversibleFrom (σ : X ⥤ Y) (A : Y ⥤ Type u) : Prop :=
  ∀ x {y : Y} (p : σ.obj x ⟶ y), Function.Bijective (A.map p)

abbrev Routes (σ : X ⥤ Y) (A : Y ⥤ Type u)
    {x : X} {y : A.Elements} (g : σ.obj x ⟶ y.obj) :=
  (square σ A).StructuredArrowRightwards (X₂ := x) (X₃ := y) g

/-- A preimage of the future argument gives a factorization whose
source-side route is the identity. -/
def anchor {x : X} {y : A.Elements} (g : σ.obj x ⟶ y.obj)
    (a : A.obj (σ.obj x)) (h : A.map g a = y.val) : Routes σ A (y := y) g :=
  TwoSquare.StructuredArrowRightwards.mk (square σ A) g
    ((σ ⋙ A).elementsMk x a) (𝟙 x) (Functor.Elements.homMk g h)
    (by change σ.map (𝟙 x) ≫ 𝟙 _ ≫ g = g; simp)

theorem from_anchor (rev : ReversibleFrom σ A)
    {x : X} {y : A.Elements} (g : σ.obj x ⟶ y.obj)
    (a : A.obj (σ.obj x)) (h : A.map g a = y.val)
    (z : Routes σ A (y := y) g) :
    Nonempty (anchor (y := y) g a h ⟶ z) := by
  obtain ⟨u, p, q, commute, rfl⟩ := TwoSquare.StructuredArrowRightwards.mk_surjective z
  have triangle : σ.map p ≫ q.hom = g := by
    change σ.map p ≫ 𝟙 _ ≫ q.hom = g at commute
    erw [Category.id_comp] at commute
    exact commute
  have endpoint : (σ ⋙ A).map p a = u.val := by
    apply (rev u.obj q.hom).1
    change A.map q.hom (A.map (σ.map p) a) = A.map q.hom u.val
    erw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, triangle, h]
    exact q.map_val.symm
  refine ⟨StructuredArrow.homMk
    (CostructuredArrow.homMk (Functor.Elements.homMk p endpoint) ?_) ?_⟩
  · ext
    exact triangle
  · ext
    exact Category.id_comp p

theorem stable_of_reversibleFrom (rev : ReversibleFrom σ A) : Stable σ A := by
  apply (stable_iff σ A).mpr
  constructor
  intro x y g
  obtain ⟨a, ha⟩ := (rev x g).2 y.val
  have inhabited : Nonempty (Routes σ A (x := x) (y := y) g) := ⟨anchor _ _ ha⟩
  apply IsConnected.of_constant_of_preserves_morphisms
  intro α f respect j k
  obtain ⟨left⟩ := from_anchor rev g a ha j
  obtain ⟨right⟩ := from_anchor rev g a ha k
  exact (respect left).symm.trans (respect right)

abbrev Single := Discrete PUnit.{u+1}

def point (y : Y) : Single.{u} ⥤ Y := (Functor.const _).obj y

abbrev here : Single.{u} := ⟨PUnit.unit⟩

namespace Point

variable {y : Y} {z : A.Elements}

abbrev Fibre (A : Y ⥤ Type u) {y : Y} {z : A.Elements} (g : y ⟶ z.obj) :=
  Routes (point y) A (x := here) (y := z) g

def prior (g : y ⟶ z.obj) (f : Fibre A (z := z) g) : A.obj y :=
  f.right.left.val

theorem prior_stable (g : y ⟶ z.obj) (i j : Fibre A (z := z) g) (k : i ⟶ j) :
    prior g i = prior g j := by
  have eq := k.right.left.map_val
  change A.map (𝟙 y) (prior g i) = prior g j at eq
  rwa [A.map_id] at eq

theorem prior_image (g : y ⟶ z.obj) (f : Fibre A (z := z) g) :
    A.map g (prior g f) = z.val := by
  obtain ⟨u, p, q, commute, rfl⟩ := TwoSquare.StructuredArrowRightwards.mk_surjective f
  change 𝟙 y ≫ 𝟙 y ≫ q.hom = g at commute
  have e : q.hom = g := by
    erw [Category.id_comp, Category.id_comp] at commute
    exact commute
  change A.map g u.val = z.val
  rw [← e]
  exact q.map_val

theorem reversible_of_stable (h : Stable (point y) A) {t : Y} (g : y ⟶ t) :
    Function.Bijective (A.map g) := by
  have exactSquare := (stable_iff _ _).mp h
  have connected (z : A.obj t) : IsConnected (Fibre A (z := A.elementsMk t z) g) :=
    exactSquare.isConnected_rightwards (X₂ := here) (X₃ := A.elementsMk t z) g
  constructor
  · intro a b e
    let z := A.elementsMk t (A.map g b)
    have hJ : IsConnected (Fibre A (z := z) g) := connected _
    exact constant_of_preserves_morphisms (prior (z := z) g)
      (prior_stable (z := z) g) (anchor (σ := point y) (x := here) (y := z) g a e)
      (anchor (σ := point y) (x := here) (y := z) g b rfl)
  · intro v
    obtain ⟨f⟩ := (connected v).is_nonempty
    exact ⟨_, prior_image (z := A.elementsMk t v) g f⟩

end Point

theorem point_criterion (A : Y ⥤ Type u) :
    (∀ y : Y, Stable (point y) A) ↔ Reversible A :=
  ⟨fun h y _ g => Point.reversible_of_stable (h y) g,
    fun rev _ => stable_of_reversibleFrom fun _ _ g => rev g⟩

theorem universal_criterion (A : Y ⥤ Type u) :
    (∀ (X : Type u) [SmallCategory X] (σ : X ⥤ Y), Stable σ A) ↔ Reversible A :=
  ⟨fun h => (point_criterion A).mp fun y => h _ (point y),
    fun rev _ _ _ => stable_of_reversibleFrom fun _ _ g => rev g⟩

end Mettapedia.TypeTheory.DependentProductComparison

