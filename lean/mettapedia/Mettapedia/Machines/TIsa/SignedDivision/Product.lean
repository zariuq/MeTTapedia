module

public import Mettapedia.Machines.TIsa.SignedDivision.Quotient
public import Mettapedia.Machines.TIsa.SignedArithmetic

/-!
# Constant signed division with a double-width product

The multiplier fits in one word. Sign extend the two machine operands
before multiplication, take the upper word, correct for the sign of the
multiplier, shift and subtract the sign mask of the dividend. Correction
for the divisor sign comes last. The remainder uses the low product.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.SignedDivision

open SignedArithmetic

theorem wide (x y : Word) :
    (x.signExtend 128 * y.signExtend 128).toInt = x.toInt * y.toInt := by
  rw [BitVec.toInt_mul,BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 128),
    BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 128)]
  have lo := BitVec.le_toInt_mul_toInt (x := x) (y := y)
  have hi := BitVec.toInt_mul_toInt_le (x := x) (y := y)
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Extract the high word of the signed double-width product. -/
def mulHigh (x y : Word) : Word :=
  BitVec.ofInt 64 ((x.signExtend 128 * y.signExtend 128).toInt / 2^64)

def adjusted (x y : Word) := mulHigh x y + if y.msb then x else 0

def corrected (x y : Word) (i : ℕ) :=
  (adjusted x y).sshiftRight i - x.sshiftRight 63

abbrev top := half 62

theorem range (x : Word) : -(top : ℤ) ≤ x.toInt ∧ x.toInt < top :=
  ⟨BitVec.le_toInt x,BitVec.toInt_lt⟩

theorem word_multiplier {k : ℕ} (size : k < 2*top) :
    (BitVec.ofNat 64 k).toInt = signedMultiplier top k ∧
    ((BitVec.ofNat 64 k).msb = true ↔ top ≤ k) := by
  have mod : k % 2^64 = k := Nat.mod_eq_of_lt size
  simp only [BitVec.toInt_eq_toNat_cond,BitVec.msb_eq_decide,BitVec.toNat_ofNat,mod,
    decide_eq_true_eq,signedMultiplier]
  unfold top half at *
  split_ifs <;> omega

theorem adjusted_high (x : Word) {k : ℕ} (size : k < 2*top) :
    adjusted x (BitVec.ofNat 64 k) = BitVec.ofInt 64 (high x.toInt top k) := by
  obtain ⟨signed,bit⟩ := word_multiplier size
  rw [adjusted,mulHigh,wide,signed,high,BitVec.ofInt_add]
  by_cases small : k < top
  · rw [ite_eq_right (mt bit.mp (Nat.not_le_of_lt small)),ite_eq_left small]
    rfl
  · rw [ite_eq_left (bit.mpr (Nat.le_of_not_gt small)),ite_eq_right small,BitVec.ofInt_toInt]
    rfl

theorem adjusted_int (x : Word) {k : ℕ} (size : k < 2*top) :
    (adjusted x (BitVec.ofNat 64 k)).toInt = high x.toInt top k := by
  have bound := high_fits (range x).1 (range x).2 size
  rw [adjusted_high x size]
  exact BitVec.toInt_ofInt_eq_self (by decide) bound.1 bound.2

theorem sign_mask (x : Word) :
    -(x.sshiftRight 63).toInt = if x.toInt < 0 then 1 else 0 := by
  obtain ⟨lo,hi⟩ := range x
  rw [BitVec.toInt_sshiftRight,Int.shiftRight_eq_div_pow]
  unfold top half at lo hi
  split <;> omega

theorem corrected_int (x : Word) (i : ℕ) {m : ℕ}
    (size : factor (scale top i) m < 2*top) :
    corrected x (BitVec.ofNat 64 (factor (scale top i) m)) i =
      BitVec.ofInt 64 (quotient x.toInt top m i) := by
  rw [corrected,quotient,← sign_mask, ← adjusted_int x size,
    ← Int.shiftRight_eq_div_pow,← BitVec.toInt_sshiftRight,
    BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.ofInt_toInt,BitVec.ofInt_toInt,
    BitVec.sub_eq_add_neg]

/-- Wrapping reconstruction also holds at the unrepresentable
quotient of the least word by minus one, and at divisor zero. -/
theorem remainder (x y : Word) : x - y * (divide x y).1 = (divide x y).2 := by
  by_cases bad : x = minimum ∧ y = -1
  · obtain ⟨rfl,rfl⟩ := bad
    decide +kernel
  · have eq := reconstruct x y (by tauto)
    have h := congrArg (BitVec.ofInt 64) eq
    rw [BitVec.ofInt_add,BitVec.ofInt_mul,BitVec.ofInt_toInt,BitVec.ofInt_toInt,
      BitVec.ofInt_toInt,BitVec.ofInt_toInt] at h
    rw [BitVec.sub_eq_iff_eq_add,BitVec.add_comm]
    exact h.symm

def multiplier (m : ℕ) := BitVec.ofNat 64 (factor (scale top (choose 62 m)) m)

def multiply (x y : Word) : Word × Word :=
  let m := y.toInt.natAbs
  let q := corrected x (multiplier m) (choose 62 m)
  let result := if y.toInt < 0 then -q else q
  (result,x-y*result)

theorem signed_result (x y : Word) (large : 2 ≤ y.toInt.natAbs) :
    multiply x y = divide x y := by
  let m := y.toInt.natAbs
  have fits : m ≤ half 62 := by
    obtain ⟨lo,hi⟩ := range y
    unfold m
    change y.toInt.natAbs ≤ top
    omega
  have size := (chosen large fits).2.2.1
  have body : corrected x (multiplier m) (choose 62 m) =
      BitVec.ofInt 64 (x.toInt.tdiv m) := by
    rw [multiplier,corrected_int x _ size,quotient_exact large fits (range x).1 (range x).2]
  have d := (ordinary (x := x) (y := y) (by rintro rfl; contradiction)
    (.inr (by rintro rfl; contradiction))).1
  have finish : (if y.toInt < 0 then -corrected x (multiplier m) (choose 62 m)
      else corrected x (multiplier m) (choose 62 m)) = (divide x y).1 := by
    rw [body,← BitVec.ofInt_toInt (x := (divide x y).1),d]
    by_cases neg : y.toInt < 0
    · have h : (m : ℤ) = -y.toInt := by unfold m; omega
      rw [ite_eq_left neg,h,Int.tdiv_neg,BitVec.ofInt_neg,BitVec.neg_neg]
    · have h : (m : ℤ) = y.toInt := by unfold m; omega
      rw [ite_eq_right neg,h]
  unfold multiply
  dsimp only
  rw [finish,remainder]

end Mettapedia.Machines.TIsa.SignedDivision
