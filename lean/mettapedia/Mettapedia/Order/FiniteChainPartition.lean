module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Antichain
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Logic.Relation

/-!
# Finite chain labels

Dilworth's decomposition theorem in a form for finite messages: two
elements given one label must be comparable. Use Hall's marriage theorem
to assign a distinct predecessor or a free label to each element. The
resulting paths do not split, since the assignment is injective.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Order.FiniteChainPartition

open Finset Relation

variable {P C : Type*} [PartialOrder P] [Fintype C]

def partitions (f : P → C) := ∀ x y, f x = f y → x ≤ y ∨ y ≤ x

def widthLe (P : Type*) [PartialOrder P] (k : ℕ) :=
  ∀ S : Finset P, IsAntichain (· ≤ ·) (S : Set P) → S.card ≤ k

theorem lower {f : P → C} (h : partitions f) : widthLe P (Fintype.card C) := by
  intro S antichain
  rw [← card_univ]
  refine card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
  intro x hx y hy eq
  by_contra diff
  rcases h x y eq with xy|yx
  · exact antichain hx hy diff xy
  exact antichain hy hx (Ne.symm diff) yx

variable [Finite P]

theorem matching (bound : widthLe P (Fintype.card C)) :
    ∃ assign : P → C ⊕ P, Function.Injective assign ∧
      ∀ x y, assign x = .inr y → y < x := by
  classical
  let _ := Fintype.ofFinite P
  let choices (x : P) := (univ : Finset C).disjSum (univ.filter (· < x))
  have hall (S : Finset P) : S.card ≤ (S.biUnion choices).card := by
    rcases S.eq_empty_or_nonempty with rfl|⟨z,hz⟩
    · exact Nat.zero_le _
    let last (x : P) := ∀ y ∈ S, ¬ x < y
    have anti : IsAntichain (· ≤ ·) (S.filter last : Set P) := by
      intro x hx y hy diff le
      exact (mem_filter.mp hx).2 y (mem_filter.mp hy).1 (lt_of_le_of_ne le diff)
    have sub : (univ : Finset C).disjSum (S.filter (fun x => ¬ last x)) ⊆
        S.biUnion choices := by
      intro a ha
      rcases mem_disjSum.mp ha with ⟨c,hc,rfl⟩|⟨x,hx,rfl⟩
      · exact mem_biUnion.mpr ⟨z,hz,inl_mem_disjSum.mpr hc⟩
      have higher := (mem_filter.mp hx).2
      unfold last at higher
      push Not at higher
      obtain ⟨y,hy,lt⟩ := higher
      exact mem_biUnion.mpr ⟨y,hy,inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,lt⟩)⟩
    apply le_trans _ (card_le_card sub)
    rw [card_disjSum,card_univ,← card_filter_add_card_filter_not (s := S) last]
    exact Nat.add_le_add_right (bound _ anti) _
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  refine ⟨f,inj,?_⟩
  intro x y eq
  have e := ok x
  rw [eq] at e
  exact (mem_filter.mp (inr_mem_disjSum.mp e)).2

theorem partition_iff (P C : Type*) [PartialOrder P] [Finite P] [Fintype C] :
    (∃ f : P → C, partitions f) ↔ widthLe P (Fintype.card C) := by
  refine ⟨fun ⟨_,h⟩ => lower h,?_⟩
  intro small
  obtain ⟨f,inj,lt⟩ := matching small
  let edge (x y : P) := f y = .inr x
  have straight : Relator.RightUnique edge :=
    fun _ _ _ a b => inj (a.trans b.symm)
  have above {x y : P} (path : ReflTransGen edge x y) : x ≤ y := by
    induction path with
    | refl => exact le_rfl
    | tail _ e ih => exact ih.trans (lt _ _ e).le
  have start (x : P) : ∃ c : C, ∃ a : P, f a = .inl c ∧ ReflTransGen edge a x := by
    have wf : WellFounded (fun a b : P => a < b) := wellFounded_lt
    induction x using wf.induction with
    | h x ih =>
      cases e : f x with
      | inl c => exact ⟨c,x,e,.refl⟩
      | inr y =>
        obtain ⟨c,a,root,path⟩ := ih y (lt x y e)
        exact ⟨c,a,root,path.tail e⟩
  choose code root initial path using start
  refine ⟨code,?_⟩
  intro x y eq
  have same := inj ((initial x).trans ((congrArg Sum.inl eq).trans (initial y).symm))
  exact (ReflTransGen.total_of_right_unique straight (path x)
    (same.symm ▸ path y : ReflTransGen edge (root x) y)).imp above above

end Mettapedia.Order.FiniteChainPartition
