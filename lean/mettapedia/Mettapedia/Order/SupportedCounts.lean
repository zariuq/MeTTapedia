module

public import Mathlib.Data.Multiset.FinsetOps

/-!
# Finite bags determined by counts on principal downsets

Inversion on the finite support, without a finite or locally finite
ambient poset, subtraction in the coefficient domain, or an enumeration
of the ambient points. At each step cancel one minimal occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Order.SupportedCounts

open Classical

variable {α : Type*} [PartialOrder α]

noncomputable def below (bag : Multiset α) (cut : α) : ℕ := bag.countP (· ≤ cut)

private theorem minimal (xs : Multiset α) (h : xs ≠ 0) :
    ∃ a ∈ xs, ∀ b ∈ xs, b ≤ a → a ≤ b := by
  induction xs using Multiset.induction_on with
  | empty => contradiction
  | cons a xs ih =>
    by_cases empty : xs = 0
    · subst xs
      exact ⟨a, by simp, by simp⟩
    obtain ⟨m,mem,least⟩ := ih empty
    by_cases le : a ≤ m
    · refine ⟨a, by simp, ?_⟩
      intro b hb bl
      rcases Multiset.mem_cons.mp hb with rfl | inXs
      · exact le_rfl
      · exact le.trans (least b inXs (bl.trans le))
    · refine ⟨m, Multiset.mem_cons_of_mem mem, ?_⟩
      intro b hb bl
      rcases Multiset.mem_cons.mp hb with rfl | inXs
      · contradiction
      · exact least b inXs bl

theorem recover (xs ys : Multiset α)
    (test : ∀ a ∈ xs + ys, below xs a = below ys a) : xs = ys := by
  by_cases empty : xs + ys = 0
  · have size := congrArg Multiset.card empty
    rw [Multiset.card_add, Multiset.card_zero, Nat.add_eq_zero_iff,
      Multiset.card_eq_zero, Multiset.card_eq_zero] at size
    obtain ⟨l,r⟩ := size
    exact l.trans r.symm
  obtain ⟨a,inBag,least⟩ := minimal _ empty
  have above (zs : Multiset α) (part : zs ≤ xs + ys) : 0 < below zs a ↔ a ∈ zs := by
    rw [below, Multiset.countP_pos]
    constructor
    · rintro ⟨b,hb,le⟩
      exact le_antisymm le (least b (Multiset.mem_of_le part hb) le) ▸ hb
    · exact fun present => ⟨a,present,le_rfl⟩
  have same : a ∈ xs ↔ a ∈ ys := by
    rw [← above xs (Multiset.le_add_right _ _), ← above ys (Multiset.le_add_left _ _), test a inBag]
  have x : a ∈ xs := (Multiset.mem_add.mp inBag).elim id same.mpr
  have y := same.mp x
  have rest : xs.erase a = ys.erase a := by
    apply recover
    intro b hb
    have mem : b ∈ xs + ys := Multiset.mem_add.mpr ((Multiset.mem_add.mp hb).imp
      (Multiset.mem_of_le (Multiset.erase_le _ _)) (Multiset.mem_of_le (Multiset.erase_le _ _)))
    have eq := test b mem
    rw [← Multiset.cons_erase x, ← Multiset.cons_erase y, below, below,
        Multiset.countP_cons, Multiset.countP_cons] at eq
    exact Nat.add_right_cancel eq
  exact (Multiset.cons_erase x).symm.trans ((congrArg (Multiset.cons a) rest).trans (Multiset.cons_erase y))
termination_by xs.card
decreasing_by exact Multiset.card_lt_card (Multiset.erase_lt.mpr x)

end Mettapedia.Order.SupportedCounts
