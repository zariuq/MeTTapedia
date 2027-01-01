module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin

/-!
# Retaining reusable values in a pool of storage locations

Each value has a benefit, each free location a charge. After reserved
locations are removed, each remaining value fits in any remaining
location. A plan may leave locations empty. Its net saving is the sum
of the retained benefits less the sum of the charges.

The criterion for optimality permits ties, different charges and
unequal numbers of items and locations. A single price separates
each selected benefit from the excluded ones in one direction, and
each paid charge from the unused ones in the other direction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ResourceSelection

open Finset

structure Plan (Item Slot : Type*) where
  kept : Finset Item
  used : Finset Slot

variable {I S : Type*} {items : Finset I} {slots : Finset S}
  {gain : I → ℕ} {fee : S → ℕ} {p q : Plan I S} {k : ℕ}

def empty : Plan I S := ⟨∅, ∅⟩

structure Feasible (items : Finset I) (slots : Finset S) (p : Plan I S) : Prop where
  values : p.kept ⊆ items
  positions : p.used ⊆ slots
  count : p.kept.card = p.used.card

theorem feasible_empty (items : Finset I) (slots : Finset S) :
    Feasible items slots empty := ⟨empty_subset _, empty_subset _, rfl⟩

theorem Feasible.assignment (h : Feasible items slots p) :
    Nonempty (↥p.kept ≃ ↥p.used) := by
  rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe, h.count]

def saving (gain : I → ℕ) (fee : S → ℕ) (p : Plan I S) : ℤ :=
  (∑ i ∈ p.kept, (gain i : ℤ)) - ∑ j ∈ p.used, (fee j : ℤ)

def Best (items : Finset I) (slots : Finset S) (gain : I → ℕ) (fee : S → ℕ)
    (p : Plan I S) : Prop :=
  Feasible items slots p ∧ ∀ q, Feasible items slots q → saving gain fee q ≤ saving gain fee p

structure Price (items : Finset I) (slots : Finset S) (gain : I → ℕ) (fee : S → ℕ)
    (p : Plan I S) (k : ℕ) : Prop where
  high : ∀ i ∈ p.kept, k ≤ gain i
  low : ∀ i ∈ items, i ∉ p.kept → gain i ≤ k
  cheap : ∀ j ∈ p.used, fee j ≤ k
  dear : ∀ j ∈ slots, j ∉ p.used → k ≤ fee j

/-- At fixed charge per use the choice for each item is independent. -/
private theorem independent {a b all : Finset I} (f : I → ℤ)
    (subset : b ⊆ all) (high : ∀ x ∈ a, 0 ≤ f x)
    (low : ∀ x ∈ all, x ∉ a → f x ≤ 0) : ∑ x ∈ b, f x ≤ ∑ x ∈ a, f x := by
  classical
  calc
    _ ≤ ∑ x ∈ b ∩ a, f x := by
      apply sum_le_sum_of_subset_of_nonpos inter_subset_left
      intro x right missing
      exact low x (subset right) fun h => missing (mem_inter.mpr ⟨right, h⟩)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun x h _ => high x h

theorem split_saving (ok : Feasible items slots p) (gain : I → ℕ) (fee : S → ℕ) (k : ℕ) :
    saving gain fee p =
      (∑ i ∈ p.kept, ((gain i : ℤ) - k)) + ∑ j ∈ p.used, ((k : ℤ) - fee j) := by
  simp only [saving, sum_sub_distrib, sum_const, ok.count]
  omega

theorem Price.best (price : Price items slots gain fee p k) (ok : Feasible items slots p) :
    Best items slots gain fee p := by
  refine ⟨ok, fun q legal => ?_⟩
  rw [split_saving ok gain fee k, split_saving legal gain fee k]
  apply add_le_add
  · exact independent _ legal.values
      (fun i h => sub_nonneg.mpr (Int.ofNat_le.mpr (price.high i h)))
      (fun i h miss => sub_nonpos.mpr (Int.ofNat_le.mpr (price.low i h miss)))
  · exact independent _ legal.positions
      (fun j h => sub_nonneg.mpr (Int.ofNat_le.mpr (price.cheap j h)))
      (fun j h miss => sub_nonpos.mpr (Int.ofNat_le.mpr (price.dear j h miss)))

/-- The four possible improvements are exchanging an item, exchanging
a location, dropping one pair, and adding one pair. Reassignment is
free, so the two ends of a dropped pair need not have been paired. -/
structure Balanced (items : Finset I) (slots : Finset S) (gain : I → ℕ) (fee : S → ℕ)
    (p : Plan I S) : Prop where
  itemsOrdered : ∀ a ∈ items, a ∉ p.kept → ∀ b ∈ p.kept, gain a ≤ gain b
  slotsOrdered : ∀ a ∈ slots, a ∉ p.used → ∀ b ∈ p.used, fee b ≤ fee a
  retain : ∀ i ∈ p.kept, ∀ j ∈ p.used, fee j ≤ gain i
  stop : ∀ i ∈ items, i ∉ p.kept → ∀ j ∈ slots, j ∉ p.used → gain i ≤ fee j

theorem Balanced.price (ok : Balanced items slots gain fee p) :
    ∃ k, Price items slots gain fee p k := by
  classical
  refine ⟨max ((items \ p.kept).sup gain) (p.used.sup fee), ?_, ?_, ?_, ?_⟩
  · intro b picked
    exact max_le (Finset.sup_le fun a h =>
      ok.itemsOrdered a (mem_sdiff.mp h).1 (mem_sdiff.mp h).2 b picked)
      (Finset.sup_le fun j h => ok.retain b picked j h)
  · intro i h miss
    exact (le_sup (f := gain) (mem_sdiff.mpr ⟨h, miss⟩)).trans (le_max_left _ _)
  · intro j h
    exact (le_sup (f := fee) h).trans (le_max_right _ _)
  · intro j h miss
    exact max_le (Finset.sup_le fun i m =>
      ok.stop i (mem_sdiff.mp m).1 (mem_sdiff.mp m).2 j h miss)
      (Finset.sup_le fun b m => ok.slotsOrdered j h miss b m)

end Mettapedia.Machines.ResourceSelection
