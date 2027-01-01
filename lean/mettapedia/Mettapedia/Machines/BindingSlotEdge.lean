module

public import Mettapedia.Machines.BindingSlotMask
public import Mettapedia.Machines.Places.SupportShape

/-!
# Packed support edges are thinnings

The position of a variable and the mask of a composite child follow the
same edge in a binding tree. A composite child needs its own support
to fit in one word. An individual variable can cross that boundary.
Both require the loose positions of the enclosing node to fit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BindingSlot

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Thin SlotRanks

def positions (θ : Thin) := (List.range (ones θ)).map (sel θ)
def bits (width : Nat) (θ : Thin) := encode width (positions θ) 0

theorem order_positions (θ : Thin) : (positions θ).Pairwise (· < ·) := by
  rw [positions, List.pairwise_map]
  exact List.pairwise_lt_range.imp (sel_lt_sel θ)

theorem position_mem {θ : Thin} {i : Nat} : i ∈ positions θ ↔ bit θ i = true := by
  simp only [positions, List.mem_map, List.mem_range, bit_iff_exists_sel]

variable {U θ : Thin} {d width i j : Nat}

theorem bit_position (lt : i < width) :
    (bits width θ).testBit i = true ↔ bit θ i = true :=
  (bit_at lt (positions θ)).trans position_mem

theorem slot_keep (fits : Fits width (positions U)) (live : j < d + ones U) :
    slot width (bits width U) d (sel (keepN d U) j) = j := by
  rw [sel_keepN]
  by_cases bound : j < d
  · simp [bound, slot]
  rw [ite_eq_right bound]
  have sub : j - d < ones U := by omega
  have item : sel U (j - d) ∈ positions U := position_mem.mpr (bit_sel sub).1
  have used : Occurs (positions U) d (d + sel U (j-d)) :=
    Or.inr (by rwa [Nat.add_sub_cancel_left])
  have ix := List.Nodup.idxOf_getElem
    ((order_positions U).imp (fun {_ _} a => Nat.ne_of_lt a)) (j-d)
    (by simpa only [positions, List.length_map, List.length_range] using sub)
  simp only [positions, List.getElem_map, List.getElem_range] at ix
  rw [bits, address (order_positions U) fits used, names,
    ite_eq_right (by omega), Nat.add_sub_cancel_left, positions, ix]
  omega

/-- This covers an index at or beyond the highest bit of the word. -/
theorem slot_edge (fits : Fits width (positions U))
    (sub : Sub (back d θ) U) (live : j < ones θ) :
    slot width (bits width U) d (sel θ j) = sel (edge d U θ) j := by
  rw [← sel_edge sub live]
  apply slot_keep fits
  have hit : j < ones (edge d U θ) := by rwa [ones_edge sub]
  simpa only [length_edge] using (bit_sel hit).2

theorem contained_of_sub (sub : Sub (back d θ) U) :
    Covered width (bits width U) d (bits width θ) := by
  intro k outer small present
  apply (bit_position (by omega : k - d < width)).mpr
  apply sub
  rw [bit_back, Nat.add_sub_of_le outer]
  exact (bit_position small).mp present

/-- The selected positions of the new word are exactly the relative
child positions used to reconstruct the binding tree. -/
theorem field_edge_bit (parent : Fits width (positions U)) (child : Fits width (positions θ))
    (sub : Sub (back d θ) U) (inside : i < width) :
    (field width (bits width U) d (bits width θ)).testBit i = true ↔
      bit (edge d U θ) i = true := by
  have small : bits width θ < 2 ^ width :=
    GuardBitmap.word_fits (Nat.zero_lt_of_lt inside) 0 (positions θ)
  rw [field_bit small (contained_of_sub sub) inside, bit_iff_exists_sel, ones_edge sub]
  constructor
  · rintro ⟨k, hk, set, eq⟩
    obtain ⟨j, hj, rfl⟩ := exists_sel_of_bit ((bit_position hk).mp set)
    exact ⟨j, hj, (slot_edge parent sub hj).symm.trans eq⟩
  · rintro ⟨j, hj, rfl⟩
    have marked := (bit_sel hj).1
    have belowWidth := child _ (position_mem.mpr marked)
    exact ⟨sel θ j, belowWidth, (bit_position belowWidth).mpr marked, slot_edge parent sub hj⟩

/-- Equality as packed words, including unused bits above the last slot. -/
theorem field_edge (positive : 0 < width)
    (parent : Fits width (positions U)) (child : Fits width (positions θ))
    (sub : Sub (back d θ) U) :
    field width (bits width U) d (bits width θ) % 2 ^ width = bits width (edge d U θ) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases inside : i < width
  · apply Bool.eq_iff_iff.mpr
    simp only [inside, decide_true, Bool.true_and]
    exact (field_edge_bit parent child sub inside).trans (bit_position inside).symm
  · have high := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt inside)
    have small : bits width (edge d U θ) < 2 ^ width := GuardBitmap.word_fits positive _ _
    simp [inside, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small high)]

end Mettapedia.Machines.BindingSlot
