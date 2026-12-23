module

public import Mettapedia.CategoryTheory.IndRelationImages

/-!
# When an individual proof represents all its alternatives

A transition may offer several proof histories. The quotient by
*all* transitions identifies every one of them with the origin.
It can name the exact set of descendants of a proof precisely if,
after each chosen continuation, there is some later transition
where no other choice can still deliver a different set of answers.

This is a forward condition on one branch at a time. It does not
require choosing a functorial system of representatives. For
reading classes back out of arbitrary sets the corresponding
condition is totality of each transition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.LaxRelFunctor

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory.IndDiagram (Represents)

universe u v

variable {C : Type u} [Category.{v} C]
variable (R : LaxRelFunctor.{v} C) {X : IndDiagram C}

open Presentation (Linked Components)

def component (X : IndDiagram C) (i : X.I) (x : R.obj (X.F.obj i)) : Components R X :=
  Quot.mk (Linked R X) ⟨i,x⟩

theorem exists_component (c : Components R X) :
    ∃ (i : X.I) (x : R.obj (X.F.obj i)), R.component X i x = c :=
  Quot.inductionOn c fun ⟨i,x⟩ => ⟨i,x,rfl⟩

theorem component_step {i j : X.I} (u : i ⟶ j) {x : R.obj (X.F.obj i)} {y : R.obj (X.F.obj j)}
    (r : R.rel (X.F.map u) x y) : R.component X i x = R.component X j y :=
  Quot.sound ⟨u,r⟩

def Serial (X : IndDiagram C) : Prop :=
  ∀ {i j : X.I} (u : i ⟶ j), R.Total (X.F.map u)

/-- At some later leg, every result of the entire composite is already
a continuation of the selected branch. The leg may depend on the branch. -/
def Absorbs (X : IndDiagram C) : Prop :=
  ∀ {i j : X.I} (u : i ⟶ j) (x : R.obj (X.F.obj i)) (y : R.obj (X.F.obj j)),
    R.rel (X.F.map u) x y → ∃ (k : X.I) (v : j ⟶ k),
      ∀ z, R.rel (X.F.map (u ≫ v)) x z → R.rel (X.F.map v) y z

theorem class_images_iff (X : IndDiagram C) :
    R.Serial X ↔ ∀ {i j : X.I} (u : i ⟶ j) (s : Set (R.obj (X.F.obj i))),
      R.component X j '' R.direct (X.F.map u) s = R.component X i '' s := by
  constructor
  · intro h i j u s
    apply Set.Subset.antisymm
    · rintro _ ⟨y,⟨x,hx,r⟩,rfl⟩
      exact ⟨x,hx,R.component_step u r⟩
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,r⟩ := h u x
      exact ⟨y,⟨x,hx,r⟩,(R.component_step u r).symm⟩
  · intro h i j u x
    have mem : R.component X i x ∈ R.component X i '' {x} := ⟨x,rfl,rfl⟩
    rw [← h u] at mem
    obtain ⟨y,r,_⟩ := mem
    exact ⟨y,(R.mem_direct_singleton _ _ _).mp r⟩

namespace Strict

variable {R : LaxRelFunctor.{v} C} (H : R.Strict)

noncomputable section

theorem chosen_iff {i j : X.I} (u : i ⟶ j) {x : R.obj (X.F.obj i)} {y : R.obj (X.F.obj j)}
    (r : R.rel (X.F.map u) x y) :
    H.pack X i {x} = H.pack X j {y} ↔
      ∃ (k : X.I) (v : j ⟶ k), ∀ z, R.rel (X.F.map (u ≫ v)) x z → R.rel (X.F.map v) y z := by
  rw [← H.pack_step u {x}, H.pack_eq_at]
  constructor
  · rintro ⟨k,v,e⟩
    rw [← H.direct_comp, ← X.F.map_comp] at e
    refine ⟨k,v,fun z hit => ?_⟩
    have mem := (R.mem_direct_singleton _ x z).mpr hit
    rw [e] at mem
    exact (R.mem_direct_singleton _ _ _).mp mem
  · rintro ⟨k,v,h⟩
    refine ⟨k,v,?_⟩
    rw [← H.direct_comp, ← X.F.map_comp]
    ext z
    rw [mem_direct_singleton, mem_direct_singleton]
    refine ⟨h z,fun h' => ?_⟩
    rw [X.F.map_comp]
    exact R.rel_comp _ _ r h'

def single (h : R.Absorbs X) : Components R X → H.Outcomes X :=
  Quot.lift (fun p : Σ i : X.I, R.obj (X.F.obj i) => H.pack X p.1 {p.2}) (by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨u,r⟩
    exact (H.chosen_iff (X := X) u r).mpr (h u x y r))

theorem single_component (h : R.Absorbs X) (i : X.I) (x : R.obj (X.F.obj i)) :
    H.single h (R.component X i x) = H.pack X i {x} := rfl

theorem single_iff (X : IndDiagram C) : R.Absorbs X ↔
    ∃ f : Components R X → H.Outcomes X, ∀ i x, f (R.component X i x) = H.pack X i {x} := by
  constructor
  · exact fun h => ⟨H.single h,H.single_component h⟩
  · rintro ⟨f,spec⟩ i j u x y r
    rw [← H.chosen_iff u r, ← spec, R.component_step u r, spec]

theorem univalent_absorbs (h : ∀ {i j : X.I} (u : i ⟶ j), R.Univalent (X.F.map u)) :
    R.Absorbs X := by
  intro i j u x y r
  refine ⟨j,𝟙 j,fun z hz => ?_⟩
  rw [Category.comp_id] at hz
  rw [X.F.map_id, h u x z y hz r]
  exact R.rel_id _ y

def classCocone (h : R.Serial X) : Cocone (X.F ⋙ H.sets) where
  pt := Set (Components R X)
  ι :=
    { app := fun i => TypeCat.ofHom fun s => R.component X i '' s
      naturality := by
        intro i j u
        apply ConcreteCategory.hom_ext
        exact (R.class_images_iff X).mp h u }

def members (h : R.Serial X) : H.Outcomes X → Set (Components R X) :=
  colimit.desc (X.F ⋙ H.sets) (H.classCocone h)

theorem members_pack (h : R.Serial X) (i : X.I) (s : Set (R.obj (X.F.obj i))) :
    H.members h (H.pack X i s) = R.component X i '' s :=
  ConcreteCategory.congr_hom (colimit.ι_desc (H.classCocone h) i) s

theorem members_iff (X : IndDiagram C) : R.Serial X ↔
    ∃ f : H.Outcomes X → Set (Components R X),
      ∀ i s, f (H.pack X i s) = R.component X i '' s := by
  constructor
  · exact fun h => ⟨H.members h,H.members_pack h⟩
  · rintro ⟨f,spec⟩
    refine (R.class_images_iff X).mpr ?_
    intro i j u s
    rw [← spec,H.pack_step, spec]

theorem members_single (s : R.Serial X) (a : R.Absorbs X) (x : Components R X) :
    H.members s (H.single a x) = {x} := by
  obtain ⟨i,t,rfl⟩ := R.exists_component x
  rw [H.single_component, H.members_pack, Set.image_singleton]

theorem single_injective (s : R.Serial X) (a : R.Absorbs X) : Function.Injective (H.single a) := by
  intro x y heq
  have key := congrArg (H.members s) heq
  rw [H.members_single, H.members_single, Set.singleton_eq_singleton_iff] at key
  exact key

end

end Strict
end Mettapedia.CategoryTheory.LaxRelFunctor
