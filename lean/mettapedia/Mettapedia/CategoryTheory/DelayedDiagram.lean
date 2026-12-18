module

public import Mettapedia.CategoryTheory.IndMorphisms
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Delaying a single interpretation in a filtered diagram

An event in a sequence permits passage from the source of a map
to its target. A pair of unequal arrows that this map coequalizes
then represents a single map to the ind-object exactly when an event
occurs. Any finite family of stages can miss the change.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory.DelayedDiagram

open _root_.CategoryTheory

universe u

variable {C : Type u} [Category.{0} C]

/-- At stage zero no symbol has been read. -/
def level (x : ℕ → Bool) (n : ℕ) := if (List.range n).any x then 1 else 0

theorem level_eq (x : ℕ → Bool) (n : ℕ) :
    level x n = if ∃ k ∈ Finset.range n, x k = true then 1 else 0 := by
  simp [level,List.any_eq_true]

theorem monotone (x : ℕ → Bool) : Monotone (level x) := by
  intro i j ij
  rw [level_eq,level_eq]
  split
  · rename_i h
    obtain ⟨k,inside,enabled⟩ := h
    rw [ite_eq_left (show ∃ k ∈ Finset.range j, x k = true from
      ⟨k,Finset.range_mono ij inside,enabled⟩)]
  · exact Nat.zero_le _

abbrev schedule (F : ℕ ⥤ C) (x : ℕ → Bool) : IndDiagram C where
  I := ℕ
  F := (monotone x).functor ⋙ F

def pulse (m : ℕ) (i : ℕ) := decide (i = m)

theorem same_level {i m : ℕ} (h : i ≤ m) :
    level (fun _ => false) i = level (pulse m) i := by
  have none : ¬ ∃ k ∈ Finset.range i, pulse m k = true := by
    rintro ⟨k,hk,hk'⟩
    have eq : k = m := of_decide_eq_true hk'
    exact (Nat.not_lt_of_le h) (eq ▸ Finset.mem_range.mp hk)
  rw [level_eq,level_eq,ite_eq_right none]
  simp

/-- Both the objects and the intervening arrows agree on any given
finite subdiagram if the event occurs late enough. -/
theorem finite_comparison (F : ℕ ⥤ C) (S : Finset ℕ) :
    let X := schedule F (fun _ => false)
    let Y := schedule F (pulse (S.sup id))
    (∀ i ∈ S, X.F.obj i = Y.F.obj i) ∧
    (∀ i ∈ S, ∀ j ∈ S, ∀ f : i ⟶ j, HEq (X.F.map f) (Y.F.map f)) := by
  intro X Y
  have same (i) (hi : i ∈ S) := same_level (m := S.sup id) (i := i) (Finset.le_sup (f := id) hi)
  refine ⟨fun i hi => congrArg F.obj (same i hi),?_⟩
  intro i hi j hj f
  have agree {a b c d : ℕ} (e : a = b) (g : c = d) (r : a ⟶ c) (s : b ⟶ d) :
      HEq (F.map r) (F.map s) := by
    subst b d
    rw [Subsingleton.elim r s]
  exact agree (same i hi) (same j hj) ((monotone _).functor.map f) ((monotone _).functor.map f)

variable {A B D : C} (e : B ⟶ D)

def objects (B D : C) : ℕ → C
  | 0 => B
  | _+1 => D

def arrows : ∀ {i j : ℕ}, (i ⟶ j) → (objects B D i ⟶ objects B D j)
  | 0,0,_ => 𝟙 B
  | 0,_+1,_ => e
  | i+1,0,h => (Nat.not_succ_le_zero i (leOfHom h)).elim
  | _+1,_+1,_ => 𝟙 D

def change : ℕ ⥤ C where
  obj := objects B D
  map := arrows e
  map_id i := by cases i <;> rfl
  map_comp {i j k} f g := by
    cases i <;> cases j <;> cases k <;>
      first | exact (Nat.not_succ_le_zero _ (leOfHom f)).elim
            | exact (Nat.not_succ_le_zero _ (leOfHom g)).elim
            | simp [arrows,objects]

variable (f g : A ⟶ B) (x : ℕ → Bool)

def identified : Prop :=
  let X := schedule (change e) x
  Ind.yoneda.map f ≫ X.ι 0 = Ind.yoneda.map g ≫ X.ι 0

theorem identified_iff :
    identified e f g x ↔ f = g ∨ (f ≫ e = g ≫ e ∧ ∃ k, x k = true) := by
  let X := schedule (change e) x
  refine (X.eq_iff (j := 0) (k := 0) f g).trans ?_
  constructor
  · rintro ⟨i,u,v,same⟩
    by_cases h : ∃ k ∈ Finset.range i, x k = true
    · have after {j : ℕ} (pos : j = 1) (r t : (0 : ℕ) ⟶ j) :
          f ≫ arrows e r = g ≫ arrows e t → f ≫ e = g ≫ e := by
        subst j
        exact id
      have one := (level_eq x i).trans (ite_eq_left h)
      obtain ⟨k,_,positive⟩ := h
      refine .inr ⟨?_,k,positive⟩
      exact after one
        ((monotone x).functor.map u) ((monotone x).functor.map v) same
    · have before {j : ℕ} (zero : j = 0) (r t : (0 : ℕ) ⟶ j) :
          f ≫ arrows e r = g ≫ arrows e t → f = g := by
        subst j
        simp [arrows,objects]
      exact .inl (before ((level_eq x i).trans (ite_eq_right h))
        ((monotone x).functor.map u) ((monotone x).functor.map v) same)
  · rintro (rfl | ⟨merges,k,h⟩)
    · exact ⟨0,𝟙 _,𝟙 _,rfl⟩
    let route : (0 : ℕ) ⟶ k+1 := homOfLE (Nat.zero_le _)
    have one : level x (k+1) = 1 :=
      (level_eq x _).trans (ite_eq_left ⟨k,Finset.mem_range.mpr (Nat.lt_succ_self _),h⟩)
    have equal {j : ℕ} (pos : j = 1) (r : (0 : ℕ) ⟶ j) :
        f ≫ arrows e r = g ≫ arrows e r := by
      subst j
      exact merges
    exact ⟨k+1,route,route,equal one ((monotone x).functor.map route)⟩

#print axioms finite_comparison
#print axioms identified_iff

end Mettapedia.CategoryTheory.DelayedDiagram
