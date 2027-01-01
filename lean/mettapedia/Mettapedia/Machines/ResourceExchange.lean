module

public import Mettapedia.Machines.ResourceSelection

/-!
# Necessity of all four placement comparisons

If any one comparison fails, there is a strictly better assignment
obtained by changing just the indicated sets. Thus a price witness
is exact for the additive model, including when either pool is empty.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ResourceSelection

open Finset

variable {I S : Type*} {items : Finset I} {slots : Finset S}
  {gain : I → ℕ} {fee : S → ℕ} {p : Plan I S}

private theorem exchange [DecidableEq I] {all a : Finset I}
    {x y : I} (inside : a ⊆ all) (new : x ∈ all) (absent : x ∉ a)
    (present : y ∈ a) (f : I → ℕ) :
    insert x (a.erase y) ⊆ all ∧ (insert x (a.erase y)).card = a.card ∧
      (∑ i ∈ insert x (a.erase y), (f i : ℤ)) = (∑ i ∈ a, (f i : ℤ)) + f x - f y := by
  have fresh : x ∉ a.erase y := fun h => absent (mem_erase.mp h).2
  refine ⟨insert_subset_iff.mpr ⟨new, (erase_subset _ _).trans inside⟩, ?_, ?_⟩
  · rw [card_insert_of_notMem fresh, card_erase_add_one present]
  · have eq := sum_erase_add a (fun i => (f i : ℤ)) present
    rw [sum_insert fresh]
    omega

theorem Best.balanced (h : Best items slots gain fee p) :
    Balanced items slots gain fee p := by
  classical
  obtain ⟨ok, top⟩ := h
  constructor
  · intro a ha missing b hb
    obtain ⟨subset, size, sum⟩ := exchange ok.values ha missing hb gain
    have le := top ⟨insert a (p.kept.erase b), p.used⟩
      ⟨subset, ok.positions, size.trans ok.count⟩
    simp only [saving, sum] at le
    omega
  · intro a ha missing b hb
    obtain ⟨subset, size, sum⟩ := exchange ok.positions ha missing hb fee
    have le := top ⟨p.kept, insert a (p.used.erase b)⟩
      ⟨ok.values, subset, ok.count.trans size.symm⟩
    simp only [saving, sum] at le
    omega
  · intro i hi j hj
    have le := top ⟨p.kept.erase i, p.used.erase j⟩
      ⟨(erase_subset _ _).trans ok.values, (erase_subset _ _).trans ok.positions,
        by simp only [card_erase_of_mem hi, card_erase_of_mem hj, ok.count]⟩
    have a := sum_erase_add p.kept (fun i => (gain i : ℤ)) hi
    have b := sum_erase_add p.used (fun j => (fee j : ℤ)) hj
    simp only [saving] at le
    omega
  · intro i hi unused j hj spare
    have le := top ⟨insert i p.kept, insert j p.used⟩
      ⟨insert_subset_iff.mpr ⟨hi, ok.values⟩, insert_subset_iff.mpr ⟨hj, ok.positions⟩,
        by simp only [card_insert_of_notMem unused, card_insert_of_notMem spare, ok.count]⟩
    simp only [saving, sum_insert unused, sum_insert spare] at le
    omega

theorem balanced_iff (ok : Feasible items slots p) :
    Balanced items slots gain fee p ↔ Best items slots gain fee p :=
  ⟨fun h => by obtain ⟨_, price⟩ := h.price; exact price.best ok, Best.balanced⟩

theorem best_iff (ok : Feasible items slots p) :
    Best items slots gain fee p ↔ ∃ k, Price items slots gain fee p k :=
  ⟨fun best => best.balanced.price, fun ⟨_, price⟩ => price.best ok⟩

end Mettapedia.Machines.ResourceSelection
