module

public import Mettapedia.Machines.TIsa.EquationCompiler.IndexFacts

/-!
# Choosing the range comparison

An index scaled by 2^s must leave room for k bytes. With no width
information subtract first, testing for borrow. A narrow index
permits using the scaled sum. When both the scale and the extent
are in whole words, divide the byte count once at entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.IndexFacts

namespace Scale

variable {bytes x : Word} {k s b n : Nat}

/-- Subtraction and a logical shift implement the test for an
arbitrary index. In the zero-borrow branch subtraction is exact. -/
theorem subtract (literal : k < 2^64) :
    (BitVec.ofNat 64 k ≤ bytes ∧ x ≤ ((bytes - BitVec.ofNat 64 k) >>> s)) ↔
      x.toNat * 2^s + k ≤ bytes.toNat := by
  have exactLit : (BitVec.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt literal
  have difference (le : BitVec.ofNat 64 k ≤ bytes) :
      ((bytes - BitVec.ofNat 64 k) >>> s).toNat = (bytes.toNat-k) / 2^s := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_sub_of_le le,exactLit]
  constructor
  · rintro ⟨le,fit⟩
    change x.toNat ≤ ((bytes - BitVec.ofNat 64 k) >>> s).toNat at fit
    rw [difference le,Nat.le_div_iff_mul_le (Nat.two_pow_pos s)] at fit
    change (BitVec.ofNat 64 k).toNat ≤ bytes.toNat at le
    omega
  · intro inside
    have le : BitVec.ofNat 64 k ≤ bytes := exactLit.le.trans (by omega)
    refine ⟨le,?_⟩
    change x.toNat ≤ ((bytes - BitVec.ofNat 64 k) >>> s).toNat
    rw [difference le,Nat.le_div_iff_mul_le (Nat.two_pow_pos s)]
    omega

/-- Sufficient width for a single scale-and-add without losing bits. -/
theorem scaled (magnitude : x.toNat < 2^b) (scale : b+s ≤ 62) (offset : k < 2^31) :
    ((x <<< s) + BitVec.ofNat 64 k).toNat = x.toNat * 2^s + k := by
  have bound : x.toNat * 2^s < 2^62 := by
    have less := Nat.mul_lt_mul_of_pos_right magnitude (Nat.two_pow_pos s)
    rw [← Nat.pow_add] at less
    exact less.trans_le (Nat.pow_le_pow_right (by decide) scale)
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : x.toNat * 2^s < 2^64),
    Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt (by omega)]

theorem bytes_iff (magnitude : x.toNat < 2^b) (scale : b+s ≤ 62) (offset : k < 2^31) :
    (x <<< s) + BitVec.ofNat 64 k ≤ bytes ↔ x.toNat * 2^s + k ≤ bytes.toNat := by
  change ((x <<< s) + BitVec.ofNat 64 k).toNat ≤ bytes.toNat ↔ _
  rw [scaled magnitude scale offset]

/-- A single complete word needs no width premise on the input. -/
theorem single : x < limit bytes ↔ x.toNat * 8 + 8 ≤ bytes.toNat := by
  change x.toNat < (limit bytes).toNat ↔ _
  rw [count,words]
  omega

/-- Several words use a small addition, before scaling. Two spare
high bits in the index are sufficient. -/
theorem many (index : x.toNat < 2^62) (size : 8*n < 2^31) :
    plus x n ≤ limit bytes ↔ x.toNat * 8 + 8*n ≤ bytes.toNat := by
  change (plus x n).toNat ≤ (limit bytes).toNat ↔ _
  rw [count,words,plus,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2^64),Nat.mod_eq_of_lt (by omega)]
  omega

/-- The subtracted limit can wrap to an enormous value if the
borrow check is dropped. -/
theorem borrow :
    let bytes : Word := 7
    let x : Word := 0
    x ≤ ((bytes - 8) >>> 3) ∧ ¬ Room bytes x 1 := by
  simp only [Room,words]
  decide +kernel

/-- Scaling an unbounded index before comparing drops high bits. -/
theorem lost_bits :
    let x : Word := BitVec.ofNat 64 (2^61)
    (x <<< 3) + 8 ≤ (8 : Word) ∧ ¬ x < limit 8 := by decide +kernel

end Scale

end Mettapedia.Machines.TIsa.EquationCompiler.IndexFacts
