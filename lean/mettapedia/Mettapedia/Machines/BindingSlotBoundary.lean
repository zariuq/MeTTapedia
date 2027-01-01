module

public import Mettapedia.Machines.BindingSlotRank

/-!
# When a truncated singleton bit determines a binder slot

A slot at or beyond the word width produces zero. One such slot can
still be identified by elimination. Two give an ambiguity. The boundary
depends on the *number* of live outer variables and the binder depth,
rather than on the index of the last variable in the original term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BindingSlot

open SlotRanks

def oneBit (width pos : Nat) := (2 : Nat)^pos % 2^width

theorem bit_test (width pos j : Nat) :
    (oneBit width pos).testBit j = true ↔ j < width ∧ pos = j := by
  simp [oneBit, Nat.testBit_mod_two_pow, Nat.testBit_two_pow, and_comm]

theorem oneBit_eq {width i j : Nat} :
    oneBit width i = oneBit width j ↔ i = j ∨ width ≤ i ∧ width ≤ j := by
  constructor
  · intro eq
    by_cases small : i < width
    · have h := (bit_test width i i).mpr ⟨small, rfl⟩
      rw [eq] at h
      exact Or.inl ((bit_test _ _ _).mp h).2.symm
    by_cases small' : j < width
    · have h := (bit_test width j j).mpr ⟨small', rfl⟩
      rw [← eq] at h
      exact Or.inl ((bit_test _ _ _).mp h).2
    exact Or.inr ⟨Nat.le_of_not_gt small, Nat.le_of_not_gt small'⟩
  · rintro (rfl | ⟨large, large'⟩)
    · rfl
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [bit_test, bit_test]
    omega

/-- The widest uniform region for a one-bit encoding of a single
variable. It includes a child directly under a single binder with
a completely full parent word. -/
theorem oneBit_injective_iff {xs : List Nat} {depth width : Nat}
    (order : xs.Pairwise (· < ·)) (fits : Fits width xs) :
    (∀ i j, Occurs xs depth i → Occurs xs depth j →
      oneBit width (slot width (encode width xs 0) depth i) =
      oneBit width (slot width (encode width xs 0) depth j) → i = j) ↔
      depth + xs.length ≤ width + 1 := by
  constructor
  · intro inj
    by_contra impossible
    obtain ⟨i, hi, left⟩ := (range_iff (j := width) (depth := depth) order fits).mpr (by omega)
    obtain ⟨j, hj, right⟩ := (range_iff (j := width+1) (depth := depth) order fits).mpr (by omega)
    have bad : i = j := inj i j hi hj (by rw [left, right, oneBit_eq]; omega)
    subst j
    omega
  · intro size i j hi hj eq
    apply (slot_inj order fits hi hj).mp
    have li := (range_iff (depth := depth) order fits).mp ⟨i, hi, rfl⟩
    have lj := (range_iff (depth := depth) order fits).mp ⟨j, hj, rfl⟩
    rw [oneBit_eq] at eq
    omega

/-- On a full parent the dense number of every available slot
coincides with its original number, even above the word boundary. -/
theorem full {width depth i : Nat} (live : i < depth + width) :
    slot width (encode width (List.range width) 0) depth i = i := by
  have fits : Fits width (List.range width) := fun _ h => List.mem_range.mp h
  by_cases bound : i < depth
  · simp [slot, bound]
  have present : i - depth < width := by omega
  have found : Occurs (List.range width) depth i := Or.inr (List.mem_range.mpr present)
  rw [address List.pairwise_lt_range fits found, names, ite_eq_right bound]
  have ix := List.Nodup.idxOf_getElem (List.nodup_range (n := width)) (i-depth)
    (by simpa using present)
  simp only [List.getElem_range] at ix
  omega

theorem two_binders :
    let parent := encode 64 (List.range 64) 0
    slot 64 parent 2 64 = 64 ∧ slot 64 parent 2 65 = 65 ∧
    oneBit 64 (slot 64 parent 2 64) = oneBit 64 (slot 64 parent 2 65) := by
  dsimp only
  rw [full (by decide : 64 < 2+64), full (by decide : 65 < 2+64), oneBit_eq]
  decide

theorem sparse_renumbering :
    slot 64 (encode 64 [0,63] 0) 2 65 = slot 64 (encode 64 [0,1] 0) 2 3 ∧
    slot 64 (encode 64 [0,63] 0) 2 65 ≠ slot 64 (encode 64 [0,1] 0) 2 2 := by
  decide +kernel

/-- Rank alone cannot tell an unused position from its next live neighbor. -/
theorem missing :
    slot 8 (encode 8 [0,4] 0) 2 5 = slot 8 (encode 8 [0,4] 0) 2 6 ∧
    ¬ Occurs [0,4] 2 5 ∧ Occurs [0,4] 2 6 := by
  simp only [Occurs]
  decide +kernel

end Mettapedia.Machines.BindingSlot
