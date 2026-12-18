module

public import Mettapedia.GSLT.Poly.CollectionLanguage
public import Mettapedia.TypeTheory.IndexedPolynomialListExpansion
public import Mettapedia.TypeTheory.IndexedPolynomialQuotient

/-!
# Quotient collections in indexed recursive families

The ordered implementation uses the ordinary list helpers. Replacing
their public meaning by a quotient of the list polynomial induces a
pointwise surjective map of public layers. Initiality then descends to
the quotient of the public trees by agreement of folds. Indices may
change from parent to child.

A bag forgets order. A finite set forgets order and multiplicity. Neither
identification entails associativity of nested nodes or erasure of their
constructor labels.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Poly.CollectionInitial

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory.Prod
open Mettapedia.TypeTheory
open IndexedPolynomial (Family)
open IndexedPolynomial.ListExpansion
open CollectionLanguage

noncomputable section

/-- A representation with the shape and positions of the list polynomial. -/
def shape {L : PFunctor.{0,0}} (e : L = listPolynomial) (X : Type) : List X ≃ L X := by
  subst L
  exact List.equivSigmaTuple

theorem shape_map {L : PFunctor.{0,0}} (e : L = listPolynomial)
    {X Y : Type} (f : X → Y) (xs : List X) :
    shape e Y (xs.map f) = L.map f (shape e X xs) := by
  subst L
  apply List.equivSigmaTuple.symm.injective
  change List.equivSigmaTuple.symm (List.equivSigmaTuple (xs.map f)) =
    List.ofFn (f ∘ xs.get)
  rw [Equiv.symm_apply_apply, ← List.map_ofFn,List.ofFn_get]

variable (M : Type → Type) [q : QPF.{0,0,0} M] (e : q.P = listPolynomial)

def collect {X : Type} (xs : List X) : M X := QPF.abs (shape e X xs)

theorem collect_map {X Y : Type} (f : X → Y) (xs : List X) :
    collect M e (xs.map f) = f <$> collect M e xs := by
  rw [collect,shape_map,QPF.abs_map]
  rfl

theorem collect_onto {X : Type} (v : M X) : ∃ xs, collect M e xs = v :=
  ⟨(shape e X).symm (QPF.repr v),by rw [collect,Equiv.apply_symm_apply,QPF.abs_repr]⟩

theorem bag_read {X : Type} (xs : List X) : collect Multiset rfl xs = (xs : Multiset X) := by
  change (List.ofFn xs.get : Multiset X) = _
  rw [List.ofFn_get]

open scoped Classical in
theorem set_read {X : Type} (xs : List X) : collect Finset rfl xs = xs.toFinset := by
  change (List.ofFn xs.get).toFinset = _
  rw [List.ofFn_get]

variable {Base : Type} {I : Base → Type}
  (P : IndexedPolynomial.{0,0,0,0} Base I) (field : Fields P)

def pointwise (I : Base → Type) : Family Base I ⥤ Family Base I where
  obj X b i := M (X b i)
  map f := fun b i => ↾(fun xs => (f b i) <$> xs)
  map_id X := by
    funext b i
    apply ConcreteCategory.hom_ext
    intro x
    exact QPF.id_map x
  map_comp f g := by
    funext b i
    apply ConcreteCategory.hom_ext
    intro x
    exact QPF.comp_map (f b i) (g b i) x

/-- Use M on the selected fields only. Other children pass unchanged. -/
abbrev fields := (𝟭 (Family Base I)).prod' (pointwise M I) ⋙ F P field

def readLists (X : Family Base I) : Lists X ⟶ (pointwise M I).obj X :=
  fun _ _ => ↾(collect M e)

def comparison : nested P field ⟶ fields M P field where
  app X := (F P field).map (𝟙 X ×ₘ readLists M e X)
  naturality {X Y} f := by
    change (F P field).map (f ×ₘ (Mettapedia.CategoryTheory.Bekic.helper _
        (listAlgebra P field) (listInitial P field)).map f) ≫
      (F P field).map (𝟙 Y ×ₘ readLists M e Y) =
      (F P field).map (𝟙 X ×ₘ readLists M e X) ≫
        (F P field).map (f ×ₘ (pointwise M I).map f)
    erw [helper_map,← Functor.map_comp,← Functor.map_comp]
    apply congrArg (F P field).map
    apply Prod.hom_ext
    · exact (Category.comp_id f).trans (Category.id_comp f).symm
    · funext b i
      apply ConcreteCategory.hom_ext
      intro xs
      exact collect_map M e (f b i) xs

open IndexedPolynomial.FamilyQuotient

theorem covers : Covers (comparison M e P field) := by
  intro X b i y
  let pick : (pointwise M I).obj X ⟶ Lists X :=
    fun _ _ => ↾(fun v => (collect_onto M e v).choose)
  have inverse : pick ≫ readLists M e X = 𝟙 _ := by
    funext b i
    apply ConcreteCategory.hom_ext
    exact fun v => (collect_onto M e v).choose_spec
  refine ⟨(F P field).map (𝟙 X ×ₘ pick) b i y,?_⟩
  have eq : (F P field).map (𝟙 X ×ₘ pick) ≫ (comparison M e P field).app X = 𝟙 _ := by
    change (F P field).map (𝟙 X ×ₘ pick) ≫ (F P field).map (𝟙 X ×ₘ readLists M e X) = 𝟙 _
    erw [← Functor.map_comp,prod_comp,Category.id_comp,inverse,← prod_id]
    exact (F P field).map_id _
  exact congrArg (fun m => m b i y) eq

/-- The initial algebra of indexed constructors with quotient fields. -/
def model : Endofunctor.Algebra (fields M P field) :=
  algebra (initialNested P field) (comparison M e P field) (covers M e P field)

def initial : IsInitial (model M e P field) :=
  isInitial (initialNested P field) (comparison M e P field) (covers M e P field)

/-- The projection from the public part of the ordinary mutual block. -/
def read : Public P field ⟶ (model M e P field).a :=
  project (initialNested P field) (comparison M e P field)

theorem read_onto (b : Base) (i : I b) :
    Function.Surjective (read M e P field b i) := by
  intro y
  obtain ⟨x,rfl⟩ := Quotient.exists_rep
    (y : Carrier (initialNested P field) (comparison M e P field) b i)
  exact ⟨x,rfl⟩

theorem read_iff (b : Base) (i : I b) (x y : Public P field b i) :
    read M e P field b i x = read M e P field b i y ↔
      ∀ B : Endofunctor.Algebra (fields M P field),
        fold (initialNested P field) (comparison M e P field) B b i x =
        fold (initialNested P field) (comparison M e P field) B b i y :=
  project_eq_iff _ _

/-- Two public constructors agree exactly when their one-layer images
agree. All recursive slots are compared in the quotient at the child index. -/
theorem root_iff (b : Base) (i : I b)
    (x y : (nested P field).obj (Public P field) b i) :
    read M e P field b i ((nestedAlgebra P field).str b i x) =
        read M e P field b i ((nestedAlgebra P field).str b i y) ↔
      (fields M P field).map (read M e P field) b i ((comparison M e P field).app _ b i x) =
        (fields M P field).map (read M e P field) b i ((comparison M e P field).app _ b i y) :=
  constructor_iff (initialNested P field) (comparison M e P field) (covers M e P field) b i x y
end

end Mettapedia.GSLT.Poly.CollectionInitial
