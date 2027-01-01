module

public import Mettapedia.Machines.BindingSlotRank

/-!
# Transporting a child support word under binders

A variable to be installed in a field can be outside the word even
when the enclosing support fits. For a child whose *own* support
fits, one word is enough. Extract the outer bits selected by the
parent, move the result back under the binders, and retain every
bound bit. The result is the direct image under slot numbering.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BindingSlot

open SlotRanks GuardBitmap

/-- Parallel bit extraction. Each input position selected by the
mask is sent to the number of preceding selected positions. -/
def gather (width source mask : Nat) : Nat :=
  word width 0 (((List.range width).filter fun i => mask.testBit i && source.testBit i).map
    (below width mask))

/-- The mask below the binders remains unchanged. -/
def field (width live depth child : Nat) : Nat :=
  (gather width (child >>> depth) live <<< depth) ||| (child &&& (2 ^ depth - 1))

variable {width depth i j : Nat} {xs : List Nat}

theorem bit_at (small : i < width) (support : List Nat) :
    (word width 0 support).testBit i = true ↔ i ∈ support := by
  simpa only [Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small] using bit width i support

theorem gather_bit (source mask : Nat) (inside : j < width) :
    (gather width source mask).testBit j = true ↔
      ∃ k < width, mask.testBit k = true ∧ source.testBit k = true ∧ below width mask k = j := by
  rw [gather, bit_at inside, List.mem_map]
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, and_assoc]

/-- Every loose index of the child belongs to the enclosing support.
The parent can have many more live positions because of siblings. -/
def Covered (width live depth child : Nat) :=
  ∀ k, depth ≤ k → k < width → child.testBit k = true → live.testBit (k-depth) = true

/-- Only supported positions are gathered. Padding outside the
child word must be zero. -/
theorem field_bit {child live : Nat} (fits : child < 2 ^ width)
    (contained : Covered width live depth child) (inside : j < width) :
    (field width live depth child).testBit j = true ↔
      ∃ k < width, child.testBit k = true ∧ slot width live depth k = j := by
  rw [field, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, gather_bit _ _ (by omega : j - depth < width)]
  constructor
  · rintro (⟨outer, k, hk, _, set, addr⟩ | ⟨set, bound⟩)
    · rw [Nat.testBit_shiftRight] at set
      have small : depth + k < width := by
        by_contra outside
        have high := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt outside)
        have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits high)
        rw [zero] at set
        contradiction
      exact ⟨depth + k, small, set, by
        rw [slot, ite_eq_right (by omega), Nat.add_sub_cancel_left, addr]
        omega⟩
    · exact ⟨j, inside, set, by rw [slot, ite_eq_left bound]⟩
  · rintro ⟨k, hk, set, eq⟩
    by_cases bound : k < depth
    · rw [slot, ite_eq_left bound] at eq
      subst j
      exact Or.inr ⟨set, bound⟩
    · rw [slot, ite_eq_right bound] at eq
      refine Or.inl ⟨by omega, k-depth, by omega, contained _ (by omega) hk set, ?_, by omega⟩
      rw [Nat.testBit_shiftRight, Nat.add_sub_of_le (Nat.le_of_not_gt bound)]
      exact set

/-- A sibling may influence the numerical position but cannot turn
a live child bit into an absent one, or an absent one into a live one. -/
theorem field_read {child : Nat} (small : child < 2 ^ width)
    (order : xs.Pairwise (· < ·)) (fits : Fits width xs)
    (contained : Covered width (encode width xs 0) depth child)
    (here : Occurs xs depth i) (inside : i < width) :
    (field width (encode width xs 0) depth child).testBit
        (slot width (encode width xs 0) depth i) = child.testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [field_bit small contained (Nat.lt_of_le_of_lt (only_down _ _ _ _) inside)]
  constructor
  · rintro ⟨k, hk, set, eq⟩
    have occ : Occurs xs depth k := by
      by_cases inner : k < depth
      · exact Or.inl inner
      · exact Or.inr ((bit_at (by omega : k - depth < width) xs).mp
          (contained _ (Nat.le_of_not_gt inner) hk set))
    rw [← (slot_inj order fits occ here).mp eq]
    exact set
  · exact fun set => ⟨i, inside, set, rfl⟩

/-- Equality of compressed child masks is equivalent to equality of
the original masks for a fixed parent. -/
theorem field_injective {a b : Nat} (ha : a < 2 ^ width) (hb : b < 2 ^ width)
    (order : xs.Pairwise (· < ·)) (fits : Fits width xs)
    (ca : Covered width (encode width xs 0) depth a)
    (cb : Covered width (encode width xs 0) depth b) :
    field width (encode width xs 0) depth a = field width (encode width xs 0) depth b ↔ a = b := by
  refine ⟨fun eq => ?_, fun h => h ▸ rfl⟩
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < width
  · by_cases used : Occurs xs depth i
    · rw [← field_read ha order fits ca used inside, ← field_read hb order fits cb used inside, eq]
    have outer : depth ≤ i := Nat.le_of_not_gt fun h => used (Or.inl h)
    have absent : ¬ (encode width xs 0).testBit (i-depth) = true :=
      fun h => used (Or.inr ((bit_at (by omega : i-depth < width) xs).mp h))
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun yes => False.elim (absent (ca i outer inside yes)),
           fun yes => False.elim (absent (cb i outer inside yes))⟩
  · have high := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt inside)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha high),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb high)]

end Mettapedia.Machines.BindingSlot
