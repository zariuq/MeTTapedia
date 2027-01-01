module

public import Mettapedia.Machines.TIsa.SignedDivision.Product
public import Mettapedia.Machines.TIsa.PreparedLiteralRemainder

/-!
# Signed powers of two

A shift rounds toward minus infinity. Adding the low-bit mask to a
negative dividend changes the rounding direction to truncation. The
remainder is the low part of that biased input minus the bias. Both
paths work for a magnitude of 2^63 as well as small constants.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.SignedDivision

open SignedArithmetic

def bias (x m : ℤ) := if x < 0 then m - 1 else 0

theorem towards_zero (x : ℤ) {m : ℤ} (pos : 0 < m) :
    (x + bias x m) / m = x.tdiv m := by
  by_cases neg : x < 0
  · have bounds := (Int.ediv_eq_iff_of_pos pos).mp (rfl : (-x)/m = (-x)/m)
    have sign : x.tdiv m = -((-x)/m) := by
      rw [← Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ -x),Int.neg_tdiv,Int.neg_neg]
    rw [bias,ite_eq_left neg,sign,Int.ediv_eq_iff_of_pos pos,Int.neg_mul]
    omega
  · rw [bias,ite_eq_right neg,Int.add_zero,Int.tdiv_eq_ediv_of_nonneg (by omega)]

theorem remainder_bias (x : ℤ) {m : ℤ} (pos : 0 < m) :
    (x + bias x m) % m - bias x m = x.tmod m := by
  rw [Int.emod_def,towards_zero x pos,Int.tmod_def]
  omega

theorem word_sub (x y : ℤ) :
    BitVec.ofInt 64 (x-y) = BitVec.ofInt 64 x - BitVec.ofInt 64 y := by
  rw [Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg]

/-- At each supported width the low bits give the Euclidean remainder
of the signed interpretation as well as the unsigned interpretation. -/
theorem mask (w : Word) (i : ℕ) (fits : i ≤ 64) :
    PreparedLiteralRemainder.mask i w = BitVec.ofInt 64 (w.toInt % ((2^i : ℕ) : ℤ)) := by
  have eq : w.toInt % ((2^i : ℕ) : ℤ) = ((w.toNat % 2^i : ℕ) : ℤ) := by
    rw [Int.natCast_emod, BitVec.toInt_eq_toNat_cond]
    split
    · rfl
    · have shift : ((2^64 : ℕ) : ℤ) = ((2^(64-i) : ℕ) : ℤ) * ((2^i : ℕ) : ℤ) := by
        rw [← Int.natCast_mul,← Nat.pow_add,Nat.sub_add_cancel fits]
      rw [shift,Int.sub_mul_emod_self_right]
  rw [eq,BitVec.ofInt_natCast,BitVec.toNat_eq,PreparedLiteralRemainder.mask_exact i w fits,
    BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos i))
    (Nat.pow_le_pow_right (by decide) fits))).symm

def bump (x : Word) (i : ℕ) := BitVec.ofInt 64 (bias x.toInt (↑(2^i : ℕ)))

def biased (x : Word) (i : ℕ) := x + bump x i

theorem biased_int (x : Word) (i : ℕ) (fits : i ≤ 63) :
    (biased x i).toInt = x.toInt + bias x.toInt ((2^i : ℕ) : ℤ) := by
  have upper := Nat.pow_le_pow_right (n := 2) (by decide) fits
  have positive := Nat.two_pow_pos i
  obtain ⟨lo,hi⟩ := range x
  unfold top half at lo hi
  have repr : biased x i = BitVec.ofInt 64
      (x.toInt + bias x.toInt ((2^i : ℕ) : ℤ)) := by
    rw [BitVec.ofInt_add,BitVec.ofInt_toInt]; rfl
  rw [repr]
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> unfold bias <;> split <;> omega

def shift (x y : Word) (i : ℕ) : Word × Word :=
  let v := biased x i
  let q := v.sshiftRight i
  (if y.toInt < 0 then -q else q, PreparedLiteralRemainder.mask i v - bump x i)

theorem shift_result (x y : Word) (i : ℕ) (large : 2 ≤ y.toInt.natAbs)
    (power : y.toInt.natAbs = 2^i) : shift x y i = divide x y := by
  have pos : (0 : ℤ) < ((2^i : ℕ) : ℤ) := Int.ofNat_lt.mpr (Nat.two_pow_pos _)
  have fits : i ≤ 63 := by
    obtain ⟨lo,hi⟩ := range y
    unfold top half at lo hi
    by_contra! h
    have := Nat.pow_le_pow_right (n := 2) (show 0 < 2 by decide) h
    omega
  have q : (biased x i).sshiftRight i = BitVec.ofInt 64 (x.toInt.tdiv (↑(2^i : ℕ))) := by
    rw [← towards_zero _ pos,← biased_int x i fits,← Int.shiftRight_eq_div_pow,
      ← BitVec.toInt_sshiftRight,BitVec.ofInt_toInt]
  have r : PreparedLiteralRemainder.mask i (biased x i) - bump x i =
      BitVec.ofInt 64 (x.toInt.tmod (↑(2^i : ℕ))) := by
    rw [mask _ i (by omega),biased_int x i fits,bump,← word_sub,remainder_bias _ pos]
  have orig := ordinary (x := x) (y := y) (by rintro rfl; contradiction)
    (.inr (by rintro rfl; contradiction))
  have quo := congrArg (BitVec.ofInt 64) orig.1
  have rem := congrArg (BitVec.ofInt 64) orig.2
  rw [BitVec.ofInt_toInt] at quo rem
  apply Prod.ext
  · change (if y.toInt < 0 then -((biased x i).sshiftRight i) else (biased x i).sshiftRight i) = _
    rw [q,quo]
    split
    · rw [show ((2^i : ℕ) : ℤ) = -y.toInt by omega,Int.tdiv_neg,BitVec.ofInt_neg,BitVec.neg_neg]
    · rw [show ((2^i : ℕ) : ℤ) = y.toInt by omega]
  · change PreparedLiteralRemainder.mask i (biased x i) - bump x i = _
    rw [r,rem]
    by_cases h : y.toInt < 0
    · rw [show ((2^i : ℕ) : ℤ) = -y.toInt by omega,Int.tmod_neg]
    · rw [show ((2^i : ℕ) : ℤ) = y.toInt by omega]

end Mettapedia.Machines.TIsa.SignedDivision
