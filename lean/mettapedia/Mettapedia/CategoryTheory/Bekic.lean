module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Bekić's lemma for initial algebras

Suppose a public family X has a constructor using a helper family Y.
Write F(X,Y) for the public layer and G(X,Y) for the helper layer.
For each X choose the initial algebra H(X) of G(X,−). The nested
description is then F(X,H(X)). The simultaneous description is (F,G).

Expanding a nested algebra is left adjoint to interpreting a simultaneous
algebra by folding the helpers. The unit is invertible. On an initial
simultaneous algebra the counit is also invertible, with identity public
component. In particular either initial algebra exists if the other does.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.Bekic

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Endofunctor (Algebra)
open scoped _root_.CategoryTheory.Prod

universe u v u' v'
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (F : C × D ⥤ C) (G : C × D ⥤ D)

/-- The helper equation with the public family fixed. -/
abbrev fibre (X : C) : D ⥤ D := Prod.sectR X D ⋙ G

variable (A : ∀ X, Algebra (fibre G X)) (h : ∀ X, IsInitial (A X))

noncomputable section

/-- An action on the helpers over Y pulls back along any public map X → Y. -/
def along {X Y : C} (f : X ⟶ Y) {Z : D} (b : G.obj (Y,Z) ⟶ Z) : Algebra (fibre G X) where
  a := Z
  str := G.map (f ×ₘ 𝟙 Z) ≫ b

/-- Fold the helpers while transporting public children along f. -/
def fold {X Y : C} (f : X ⟶ Y) {Z : D} (b : G.obj (Y,Z) ⟶ Z) : (A X).a ⟶ Z :=
  ((h X).to (along G f b)).f

theorem fold_commutes {X Y : C} (f : X ⟶ Y) {Z : D} (b : G.obj (Y,Z) ⟶ Z) :
    G.map (f ×ₘ fold G A h f b) ≫ b = (A X).str ≫ fold G A h f b := by
  have eq := ((h X).to (along G f b)).h
  change G.map (𝟙 X ×ₘ fold G A h f b) ≫ G.map (f ×ₘ 𝟙 Z) ≫ b =
    (A X).str ≫ fold G A h f b at eq
  rwa [← G.map_comp_assoc, prod_comp, Category.id_comp, Category.comp_id] at eq

theorem fold_unique {X Y : C} (f : X ⟶ Y) {Z : D} (b : G.obj (Y,Z) ⟶ Z)
    (k : (A X).a ⟶ Z) (commutes : G.map (f ×ₘ k) ≫ b = (A X).str ≫ k) :
    k = fold G A h f b := by
  let m : A X ⟶ along G f b := {
    f := k
    h := by
      change G.map (𝟙 X ×ₘ k) ≫ G.map (f ×ₘ 𝟙 Z) ≫ b = (A X).str ≫ k
      rwa [← G.map_comp_assoc, prod_comp, Category.id_comp, Category.comp_id] }
  exact congrArg (fun u : A X ⟶ along G f b => u.f) ((h X).hom_ext m ((h X).to _))

theorem fold_comp {X Y Y' : C} {Z Z' : D} (f : X ⟶ Y)
    {b : G.obj (Y,Z) ⟶ Z} {c : G.obj (Y',Z') ⟶ Z'} (g : Y ⟶ Y') (k : Z ⟶ Z')
    (commutes : G.map (g ×ₘ k) ≫ c = b ≫ k) :
    fold G A h f b ≫ k = fold G A h (f ≫ g) c := by
  apply fold_unique
  erw [← Category.assoc, ← fold_commutes G A h f b, Category.assoc, ← commutes,
    ← G.map_comp_assoc, prod_comp]

@[simp] theorem fold_id (X : C) : fold G A h (𝟙 X) (A X).str = 𝟙 (A X).a := by
  symm
  apply fold_unique
  erw [← prod_id, G.map_id, Category.id_comp, Category.comp_id]

/-- The parameterized initial algebras form a functor. -/
def helper : C ⥤ D where
  obj X := (A X).a
  map {_ Y} f := fold G A h f (A Y).str
  map_id := fold_id G A h
  map_comp f g := (fold_comp G A h f g _ (fold_commutes G A h g _)).symm

/-- The public constructor after solving the helper recursion. -/
abbrev nested : C ⥤ C := (𝟭 C).prod' (helper G A h) ⋙ F

/-- Both families presented by a single simultaneous algebra. -/
abbrev joint : C × D ⥤ C × D := F.prod' G

def expand : Algebra (nested F G A h) ⥤ Algebra (joint F G) where
  obj X := ⟨(X.a,(A X.a).a), X.str ×ₘ (A X.a).str⟩
  map {X Y} f := {
    f := f.f ×ₘ (helper G A h).map f.f
    h := Prod.hom_ext f.h (fold_commutes G A h f.f (A Y.a).str) }
  map_id X := by
    apply Algebra.ext
    exact Prod.hom_ext rfl (fold_id G A h X.a)
  map_comp f g := by
    apply Algebra.ext
    exact Prod.hom_ext rfl ((helper G A h).map_comp f.f g.f)

/-- The canonical interpretation of a helper at a given simultaneous algebra. -/
def interpret (B : Algebra (joint F G)) : (A B.a.1).a ⟶ B.a.2 :=
  fold G A h (𝟙 B.a.1) B.str.2

theorem map_interpret {X : C} (B : Algebra (joint F G)) (f : X ⟶ B.a.1) :
    (helper G A h).map f ≫ interpret F G A h B = fold G A h f B.str.2 := by
  have eq := fold_comp G A h f (𝟙 B.a.1) _ (fold_commutes G A h (𝟙 B.a.1) B.str.2)
  rw [Category.comp_id] at eq
  exact eq

theorem interpret_natural {B B' : Algebra (joint F G)} (f : B ⟶ B') :
    (helper G A h).map f.f.1 ≫ interpret F G A h B' = interpret F G A h B ≫ f.f.2 := by
  rw [map_interpret]
  have comm : G.map (f.f.1 ×ₘ f.f.2) ≫ B'.str.2 = B.str.2 ≫ f.f.2 := congrArg Prod.snd f.h
  have eq := fold_comp G A h (𝟙 B.a.1) f.f.1 f.f.2 comm
  rw [Category.id_comp] at eq
  exact eq.symm

def collapse : Algebra (joint F G) ⥤ Algebra (nested F G A h) where
  obj B := ⟨B.a.1, F.map (𝟙 B.a.1 ×ₘ interpret F G A h B) ≫ B.str.1⟩
  map {B B'} f := {
    f := f.f.1
    h := by
      have comm : F.map (f.f.1 ×ₘ f.f.2) ≫ B'.str.1 = B.str.1 ≫ f.f.1 := congrArg Prod.fst f.h
      change F.map (f.f.1 ×ₘ (helper G A h).map f.f.1) ≫
          F.map (𝟙 B'.a.1 ×ₘ interpret F G A h B') ≫ B'.str.1 =
        (F.map (𝟙 B.a.1 ×ₘ interpret F G A h B) ≫ B.str.1) ≫ f.f.1
      erw [Category.assoc, ← comm, ← F.map_comp_assoc, ← F.map_comp_assoc,
        prod_comp, prod_comp, Category.comp_id, Category.id_comp, interpret_natural]
      rfl }
  map_id _ := Algebra.ext rfl
  map_comp _ _ := Algebra.ext rfl

/-- A map out of an expanded algebra is determined by its public component. -/
theorem expand_ext {X : Algebra (nested F G A h)} {B : Algebra (joint F G)}
    (f g : (expand F G A h).obj X ⟶ B) (first : f.f.1 = g.f.1) : f = g := by
  have second (m : (expand F G A h).obj X ⟶ B) : m.f.2 = fold G A h m.f.1 B.str.2 :=
    fold_unique G A h m.f.1 B.str.2 m.f.2 (congrArg Prod.snd m.h)
  exact Algebra.ext (Prod.hom_ext first (by rw [second f, second g, first]))

/-- The public part of an expanded map is the original homomorphism. -/
def inclusion : (expand F G A h).FullyFaithful where
  preimage {X Y} f := {
    f := f.f.1
    h := by
      have second : f.f.2 = (helper G A h).map f.f.1 :=
        fold_unique G A h f.f.1 (A Y.a).str f.f.2 (congrArg Prod.snd f.h)
      have comm : F.map (f.f.1 ×ₘ f.f.2) ≫ Y.str = X.str ≫ f.f.1 := congrArg Prod.fst f.h
      rw [second] at comm
      exact comm }
  preimage_map _ := Algebra.ext rfl
  map_preimage _ := expand_ext F G A h _ _ rfl

/-- Folding the helper half of a simultaneous algebra induces an algebra
homomorphism over the identity of its public carrier. -/
def counit (B : Algebra (joint F G)) :
    (expand F G A h).obj ((collapse F G A h).obj B) ⟶ B where
  f := 𝟙 B.a.1 ×ₘ interpret F G A h B
  h := by
    refine Prod.hom_ext ?_ (fold_commutes G A h (𝟙 B.a.1) B.str.2)
    exact (Category.comp_id _).symm

/-- Only the public part of a fold must be specified. -/
def project {X : Algebra (nested F G A h)} {B : Algebra (joint F G)}
    (m : (expand F G A h).obj X ⟶ B) : X ⟶ (collapse F G A h).obj B where
  f := m.f.1
  h := by
    have second : m.f.2 = fold G A h m.f.1 B.str.2 :=
      fold_unique G A h m.f.1 B.str.2 m.f.2 (congrArg Prod.snd m.h)
    have first : F.map (m.f.1 ×ₘ m.f.2) ≫ B.str.1 = X.str ≫ m.f.1 := congrArg Prod.fst m.h
    change F.map (m.f.1 ×ₘ (helper G A h).map m.f.1) ≫
        F.map (𝟙 B.a.1 ×ₘ interpret F G A h B) ≫ B.str.1 = X.str ≫ m.f.1
    erw [← F.map_comp_assoc, prod_comp, Category.comp_id, map_interpret, ← second]
    exact first

def homEquiv (X : Algebra (nested F G A h)) (B : Algebra (joint F G)) :
    ((expand F G A h).obj X ⟶ B) ≃ (X ⟶ (collapse F G A h).obj B) where
  toFun := project F G A h
  invFun f := (expand F G A h).map f ≫ counit F G A h B
  left_inv f := expand_ext F G A h _ _ (Category.comp_id f.f.1)
  right_inv f := Algebra.ext (Category.comp_id f.f)

def adjunction : expand F G A h ⊣ collapse F G A h :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv F G A h
    homEquiv_naturality_left_symm := by
      intro X Y B f g
      change (expand F G A h).map (f ≫ g) ≫ counit F G A h B = _
      rw [Functor.map_comp, Category.assoc]
      rfl
    homEquiv_naturality_right := by
      intros
      exact Algebra.ext rfl }

/-- Expanding any initial nested algebra gives an initial simultaneous algebra. -/
def expandInitial {X : Algebra (nested F G A h)} (initial : IsInitial X) :
    IsInitial ((expand F G A h).obj X) :=
  IsInitial.ofUniqueHom (fun B => (homEquiv F G A h X B).symm (initial.to _)) (by
    intro B f
    apply (homEquiv F G A h X B).injective
    exact initial.hom_ext _ _)

/-- The helper component is canonical at an initial simultaneous algebra.
The inverse is forced by initiality. The second triangle uses the uniqueness
of the helper fold, since the *domain* of that composite need not yet be
known to be initial. -/
def restoration {B : Algebra (joint F G)} (initial : IsInitial B) :
    (expand F G A h).obj ((collapse F G A h).obj B) ≅ B where
  hom := counit F G A h B
  inv := initial.to _
  inv_hom_id := initial.hom_ext _ _
  hom_inv_id := by
    apply expand_ext F G A h
    have triangle := initial.hom_ext (initial.to _ ≫ counit F G A h B) (𝟙 B)
    have first := congrArg (fun m : B ⟶ B => m.f.1) triangle
    let u : B ⟶ (expand F G A h).obj ((collapse F G A h).obj B) := initial.to _
    change u.f.1 ≫ 𝟙 B.a.1 = 𝟙 B.a.1 at first
    change 𝟙 B.a.1 ≫ u.f.1 = 𝟙 B.a.1
    erw [Category.comp_id] at first
    erw [Category.id_comp]
    exact first

/-- Restricting the isomorphism to the public family makes no change. -/
@[simp] theorem restoration_first {B : Algebra (joint F G)} (initial : IsInitial B) :
    (restoration F G A h initial).hom.f.1 = 𝟙 B.a.1 := rfl

/-- Full faithfulness reflects initiality. -/
def reflectInitial {X : Algebra (nested F G A h)}
    (initial : IsInitial ((expand F G A h).obj X)) : IsInitial X :=
  IsInitial.ofUniqueHom (fun Y => (inclusion F G A h).preimage
    (initial.to ((expand F G A h).obj Y))) (by
      intro Y f
      rw [← initial.hom_ext ((expand F G A h).map f) (initial.to _)]
      exact ((inclusion F G A h).preimage_map f).symm)

theorem bekic (X : Algebra (nested F G A h)) :
    Nonempty (IsInitial ((expand F G A h).obj X)) ↔ Nonempty (IsInitial X) :=
  ⟨Nonempty.map (reflectInitial F G A h), Nonempty.map (expandInitial F G A h)⟩

/-- Solving the helper recursion leaves an initial public algebra on
the very same public carrier. -/
def collapseInitial {B : Algebra (joint F G)} (initial : IsInitial B) :
    IsInitial ((collapse F G A h).obj B) :=
  reflectInitial F G A h (initial.ofIso (restoration F G A h initial).symm)

def auxiliary (B : Algebra (joint F G)) : Algebra (fibre G B.a.1) :=
  ⟨B.a.2,B.str.2⟩

/-- The second projection recovers precisely the helpers at the public carrier. -/
def helperIso {B : Algebra (joint F G)} (initial : IsInitial B) :
    A B.a.1 ≅ auxiliary F G B :=
  Algebra.isoMk ((Algebra.forget (joint F G) ⋙ _root_.CategoryTheory.Prod.snd C D).mapIso (restoration F G A h initial))
    (fold_commutes G A h (𝟙 B.a.1) B.str.2)

/-- The nested public algebra and the helper at that public carrier
must both be initial. Initiality of either in isolation is insufficient. -/
theorem joint_iff (B : Algebra (joint F G)) :
    Nonempty (IsInitial B) ↔
      Nonempty (IsInitial ((collapse F G A h).obj B)) ∧ Nonempty (IsInitial (auxiliary F G B)) := by
  constructor
  · rintro ⟨initial⟩
    exact ⟨⟨collapseInitial F G A h initial⟩,⟨(h _).ofIso (helperIso F G A h initial)⟩⟩
  · rintro ⟨⟨publicPart⟩,⟨helpers⟩⟩
    let e := (h B.a.1).uniqueUpToIso helpers
    have eq : e.hom.f = interpret F G A h B :=
      fold_unique G A h (𝟙 B.a.1) B.str.2 e.hom.f e.hom.h
    refine ⟨(expandInitial F G A h publicPart).ofIso
      (Algebra.isoMk (Iso.prod (Iso.refl B.a.1) ((Algebra.forget _).mapIso e)) ?_)⟩
    change (joint F G).map (𝟙 B.a.1 ×ₘ e.hom.f) ≫ B.str =
      ((expand F G A h).obj ((collapse F G A h).obj B)).str ≫ (𝟙 B.a.1 ×ₘ e.hom.f)
    erw [eq]
    exact (counit F G A h B).h

theorem exists_initial_iff :
    (∃ B : Algebra (joint F G), Nonempty (IsInitial B)) ↔
      ∃ X : Algebra (nested F G A h), Nonempty (IsInitial X) := by
  constructor
  · rintro ⟨B,⟨i⟩⟩
    exact ⟨_,⟨collapseInitial F G A h i⟩⟩
  · rintro ⟨X,⟨i⟩⟩
    exact ⟨_,⟨expandInitial F G A h i⟩⟩

end

end Mettapedia.CategoryTheory.Bekic
