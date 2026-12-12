module

public import Mathlib.Data.UInt
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-! Arithmetic of 32-bit words read as natural numbers: round trips below the word size, masking
after addition, nonzero ordinals, the high bit, and an increment without overflow. -/

set_option autoImplicit false

namespace UInt32

/-- **Words below the word size round-trip**: reading back a list of natural numbers stored as words
gives the list. -/
theorem map_toNat_map_ofNat {values : List Nat} (fits : ∀ word ∈ values, word < UInt32.size) :
    (values.map UInt32.ofNat).map UInt32.toNat = values := by
  induction values with
  | nil => rfl
  | cons word tail ih =>
    have head := UInt32.toNat_ofNat_of_lt' (fits word List.mem_cons_self)
    have rest := ih (fun next found => fits next (List.mem_cons_of_mem _ found))
    simp only [List.map_cons, head, rest]

/-- **Masking after a word addition**: taking the low `bits` bits of a sum of words gives the sum of
their natural values reduced modulo `2 ^ bits`, for at most 32 bits. -/
theorem toNat_add_and_mask (home offset : UInt32) (bits : Nat) (width : bits ≤ 32) :
    ((home + offset) &&& UInt32.ofNat (2 ^ bits - 1)).toNat =
      (home.toNat + offset.toNat) % 2 ^ bits := by
  have fits : 2 ^ bits - 1 < 2 ^ 32 := by
    have bound : 2 ^ bits ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) width
    have positive : 0 < 2 ^ bits := Nat.two_pow_pos bits
    omega
  simp only [UInt32.toNat_and, UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt fits,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 width)

/-- **A positive number below the word size is a nonzero word.** -/
theorem ofNat_ne_zero_of_pos_of_lt {ordinal : Nat} (fits : 0 < ordinal ∧ ordinal < 2 ^ 32) :
    UInt32.ofNat ordinal ≠ 0 := by
  intro same
  have exactWord : (UInt32.ofNat ordinal).toNat = ordinal := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt fits.2]
  rw [same] at exactWord
  change 0 = ordinal at exactWord
  omega

/-- **The high bit of a word** is set exactly when the word is at least `2 ^ 31`. -/
theorem and_high_bit_ne_zero_iff (word : UInt32) : (word &&& 0x80000000) ≠ 0 ↔ 2 ^ 31 ≤ word.toNat := by
  simp only [ne_eq, ← UInt32.toNat_inj, UInt32.toNat_and]
  change (word.toNat &&& 2 ^ 31) ≠ 0 ↔ 2 ^ 31 ≤ word.toNat
  have residue : (word.toNat &&& 2 ^ 31) % 2 ^ 31 = 0 := by
    rw [Nat.and_mod_two_pow]
    simp
  have quotient : (word.toNat &&& 2 ^ 31) / 2 ^ 31 = word.toNat / 2 ^ 31 := by
    rw [Nat.and_div_two_pow]
    change (word.toNat / 2 ^ 31 &&& (2 ^ 1 - 1)) = _
    apply Nat.and_two_pow_sub_one_of_lt_two_pow
    have bound : word.toNat < 2 ^ 32 := word.toNat_lt
    omega
  have reconstructed := Nat.div_add_mod (word.toNat &&& 2 ^ 31) (2 ^ 31)
  omega

/-- **An increment that does not overflow**: a word below a representable length increments as a
natural number. -/
theorem toNat_add_one_of_lt (index : UInt32) (length : Nat) (inside : index.toNat < length)
    (representable : length < 2 ^ 32) : (index + 1).toNat = index.toNat + 1 := by
  rw [UInt32.toNat_add]
  change (index.toNat + 1) % 2 ^ 32 = _
  exact Nat.mod_eq_of_lt (by omega)

end UInt32
