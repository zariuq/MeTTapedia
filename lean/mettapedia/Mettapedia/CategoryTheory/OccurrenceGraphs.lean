module

public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Set.Image

/-!
# Ordered observations as indexed sets

The domain of a list graph is an initial segment. A set of observed
values alone does not determine the multiplicity or order. Keeping a
position with each value permits exact reconstruction, including under
a non-injective change of values.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.OccurrenceGraphs

open _root_.CategoryTheory

variable {X Y Z : Type*}

def graph (xs : List X) : Set (ℕ × X) := {e | xs[e.1]? = some e.2}

def push (f : X → Y) (g : Set (ℕ × X)) : Set (ℕ × Y) :=
  Prod.map id f '' g

theorem push_graph (f : X → Y) (xs : List X) :
    push f (graph xs) = graph (xs.map f) := by
  ext ⟨i,y⟩
  simp only [push, Set.mem_image, graph, Set.mem_ofPred, Prod.exists,
    Prod.map_apply, Prod.mk.injEq, id_eq, List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,x,h,rfl,rfl⟩
    exact ⟨x,h,rfl⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨_,x,h,rfl,rfl⟩

theorem injective : Function.Injective (graph (X := X)) := by
  intro xs ys h
  apply List.ext_getElem?
  intro i
  have check (x : X) : xs[i]? = some x ↔ ys[i]? = some x :=
    show (i,x) ∈ graph xs ↔ (i,x) ∈ graph ys by rw [h]
  cases a : xs[i]? with
  | none =>
    cases b : ys[i]? with
    | none => rfl
    | some x => exact a.symm.trans ((check x).mpr b)
  | some x => exact ((check x).mp a).symm

def Segment (g : Set (ℕ × X)) (n : ℕ) : Prop :=
  (∀ i, i < n ↔ ∃ x, (i,x) ∈ g) ∧
  ∀ i x y, (i,x) ∈ g → (i,y) ∈ g → x = y

theorem segment (xs : List X) : Segment (graph xs) xs.length := by
  constructor
  · intro i
    exact ⟨fun h => ⟨xs[i], List.getElem?_eq_getElem h⟩,
      fun ⟨_,h⟩ => (List.getElem?_eq_some_iff.mp h).choose⟩
  · intro i x y a b
    change xs[i]? = some x at a
    change xs[i]? = some y at b
    exact Option.some.inj (a.symm.trans b)

theorem represents (g : Set (ℕ × X)) (n : ℕ) :
    Segment g n ↔ ∃! xs : List X, xs.length = n ∧ graph xs = g := by
  constructor
  · rintro ⟨dom, single⟩
    let has (i : Fin n) := (dom i.val).mp i.isLt
    let f : Fin n → X := fun i => (has i).choose
    have mem (i : Fin n) : (i.val,f i) ∈ g := (has i).choose_spec
    have eq : graph (List.ofFn f) = g := by
      ext ⟨i,x⟩
      change (List.ofFn f)[i]? = some x ↔ _
      rw [List.getElem?_ofFn]
      split
      · rename_i h
        rw [Option.some.injEq]
        exact ⟨fun e => e ▸ mem ⟨i,h⟩, single i _ x (mem ⟨i,h⟩)⟩
      · rename_i h
        exact iff_of_false (by simp) (fun hx => h ((dom i).mpr ⟨x,hx⟩))
    exact ⟨_,⟨List.length_ofFn,eq⟩,fun _ h => injective (h.2.trans eq.symm)⟩
  · rintro ⟨xs, ⟨rfl,rfl⟩, _⟩
    exact segment xs

theorem push_comp (f : X → Y) (k : Y → Z) (g : Set (ℕ × X)) :
    push (k ∘ f) g = push k (push f g) := by
  unfold push
  rw [Set.image_image]
  rfl

theorem push_id (g : Set (ℕ × X)) : push id g = g := by
  change id '' g = g
  exact Set.image_id _

universe u v w

def graphs {C : Type u} [Category.{v} C] (F : C ⥤ Type w) : C ⥤ Type w where
  obj c := Set (ℕ × F.obj c)
  map f := TypeCat.ofHom (push (F.map f))
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro g
    rw [Functor.map_id]
    exact push_id g
  map_comp f k := by
    apply ConcreteCategory.hom_ext
    intro g
    rw [Functor.map_comp]
    exact push_comp (F.map f) (F.map k) g

theorem positions_matter (x : X) :
    Prod.snd '' graph [x] = Prod.snd '' graph [x,x] ∧ graph [x] ≠ graph [x,x] := by
  have values (xs : List X) : Prod.snd '' graph xs = {v | v ∈ xs} := by
    ext v
    simp only [Set.mem_image, graph, Set.mem_ofPred, Prod.exists, List.mem_iff_getElem?]
    exact ⟨fun ⟨i,_,h,rfl⟩ => ⟨i,h⟩, fun ⟨i,h⟩ => ⟨i,v,h,rfl⟩⟩
  rw [values,values]
  exact ⟨by ext; simp, fun e => by cases injective e⟩

end Mettapedia.CategoryTheory.OccurrenceGraphs
