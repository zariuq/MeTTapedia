module

public import Mettapedia.Machines.BindingRepresentativeMoves
public import Mettapedia.Machines.BindingSlotMask

/-!
# Displacing a representative's live bits

Keep the bits below the cutoff. Clear them from the other copy, move
the higher bits up, and keep only the low word. In this direction no
discarded position can return. The multiword case uses one membership
test per live input position.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Representative

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
open Thinnings.ContextualPatterns

abbrev mask (width : Nat) (xs : List Nat) := GuardBitmap.word width 0 xs

/-- Clear low bits by a right/left shift pair. Using natural numbers
keeps every intermediate well defined for shifts of a full word or more. -/
def movedBits (width first extra data : Nat) :=
  ((data &&& (2 ^ first - 1)) ||| (((data >>> first) <<< first) <<< extra)) &&& (2 ^ width - 1)

variable {width d first byCount rest extra : Nat} {xs ys : List Nat}

theorem bit_insert (positive : 0 < width) (first extra : Nat) (xs : List Nat) :
    movedBits width first extra (mask width xs) = mask width (xs.map (insertAt first extra)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [movedBits, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases inside : i < width
  · apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    simp only [inside, decide_true, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, BindingSlot.bit_at inside, List.mem_map]
    constructor
    · rintro (⟨mem, low⟩ | ⟨le, above, set⟩)
      · exact ⟨i, mem, by simp [insertAt, low]⟩
      · have idx : first + (i - extra - first) = i - extra := by omega
        rw [idx, BindingSlot.bit_at (by omega : i - extra < width)] at set
        exact ⟨i - extra, set, by unfold insertAt; split <;> omega⟩
    · rintro ⟨j, mem, eq⟩
      unfold insertAt at eq
      split at eq
      · subst i
        exact .inl ⟨mem, by assumption⟩
      · refine .inr ⟨by omega, by omega, ?_⟩
        rw [show first + (i - extra - first) = j by omega,
          BindingSlot.bit_at (by omega : j < width)]
        exact mem
  · have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt inside)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (GuardBitmap.word_fits positive 0 _) bound)]
    simp [inside]

theorem twice (positive : 0 < width) (ordered : first ≤ rest ∨ extra = 0) (xs : List Nat) :
    movedBits width first byCount (movedBits width rest extra (mask width xs)) =
      mask width (xs.map (move first byCount rest extra)) := by
  rw [bit_insert positive, bit_insert positive, List.map_map, move_decomposition ordered]

theorem mask_equal (positive : 0 < width) (sorted : xs.Pairwise (· < ·))
    (other : ys.Pairwise (· < ·)) (fits : ∀ i ∈ ys, i < width) :
    mask width xs = mask width ys ↔ word width xs = ys := by
  have membership (i) (small : i < width) :
      (mask width xs).testBit i = (mask width ys).testBit i ↔ (i ∈ xs ↔ i ∈ ys) := by
    rw [Bool.eq_iff_iff, BindingSlot.bit_at small, BindingSlot.bit_at small]
  constructor
  · intro eq
    apply (sorted.filter _).eq_of_mem_iff other
    intro i
    by_cases small : i < width
    · simpa only [List.mem_filter, decide_eq_true_eq, and_iff_left small] using
        (membership i small).mp (congrArg (fun w : Nat => w.testBit i) eq)
    · simp [small, show i ∉ ys from fun h => small (fits i h)]
  · intro eq
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases small : i < width
    · apply (membership i small).mpr
      rw [← eq, word]
      simp [small]
    · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt small)
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (GuardBitmap.word_fits positive 0 _) h)).trans
        (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (GuardBitmap.word_fits positive 0 _) h)).symm

variable {H : Type} {t u : Term H}

theorem one_word (left : Exact d t xs) (right : Exact d u ys)
    (positive : 0 < width) (fits : ∀ i ∈ ys, i < width)
    (ordered : first ≤ rest ∨ extra = 0) :
    read d (fun i => .idx (move first byCount rest extra i)) t = u ↔
      compress xs d t = compress ys d u ∧
        movedBits width first byCount (movedBits width rest extra (mask width xs)) = mask width ys := by
  have order : Increasing xs (move first byCount rest extra) :=
    fun _ _ _ _ lt => move_strict _ _ _ _ lt
  rw [twice positive ordered, mask_equal positive ((increasing_iff left.1).mp order) right.1 fits]
  exact word_placement left right order fits

theorem many_words (left : Exact d t xs) (right : Exact d u ys) (width : Nat)
    (first byCount rest extra : Nat) :
    read d (fun i => .idx (move first byCount rest extra i)) t = u ↔
      compress xs d t = compress ys d u ∧ ∀ i ∈ xs,
        let pos := move first byCount rest extra i
        (GuardBitmap.word width (pos / width) ys).testBit (pos % width) = true := by
  simp only [GuardBitmap.bit]
  exact placement_by_membership left right (fun _ _ _ _ h => move_strict _ _ _ _ h)

end Mettapedia.Machines.Delayed.BindingTrees.Representative
