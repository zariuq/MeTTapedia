module

public import Mettapedia.Machines.TIsa.PreparedWordGuards

/-!
# Signed overflow of word addition and subtraction

For two's-complement words of width `w + 1`, signed overflow of a sum or a
difference has four equivalent readings: the core predicate
`saddOverflow`/`ssubOverflow` holds; the integer result lies outside
`[-2^w, 2^w)`; the wrapped result differs from the integer result; and the
sign bit of an exclusive-or test word is set. The test word is
`(a ^^^ r) &&& (b ^^^ r)` for `r = a + b` and `(a ^^^ b) &&& (a ^^^ r)` for
`r = a - b`; its sign bit is the signed comparison with zero.

At width 64 the test words are the guards `addOverflows`/`subOverflows`
computed with the machine's own operations, and `checkedAdd`/`checkedSub`
return the wrapped result exactly when no signed overflow occurs. The
controls fix the endpoints, separate unsigned wrap from signed overflow, and
show that the difference test misclassifies sums.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.SignedOverflow

open PreparedWordGuards (Fits word_fits addOverflows subOverflows checkedAdd checkedSub)

section Width

variable {w : Nat}

/-- The exclusive-or test word of a sum. -/
def addTest (a b : BitVec w) : BitVec w := (a ^^^ (a + b)) &&& (b ^^^ (a + b))

/-- The exclusive-or test word of a difference. -/
def subTest (a b : BitVec w) : BitVec w := (a ^^^ b) &&& (a ^^^ (a - b))

theorem toInt_fits (a : BitVec (w + 1)) : Fits (2 ^ w) a.toInt := by
  have lower := BitVec.le_toInt a
  have upper := BitVec.toInt_lt (x := a)
  simp only [Nat.add_one_sub_one] at lower upper
  exact ⟨lower, upper⟩

theorem saddOverflow_iff_not_fits (a b : BitVec (w + 1)) :
    a.saddOverflow b = true ↔ ¬Fits (2 ^ w) (a.toInt + b.toInt) := by
  simp only [BitVec.saddOverflow, Nat.add_one_sub_one, Fits, Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem ssubOverflow_iff_not_fits (a b : BitVec (w + 1)) :
    a.ssubOverflow b = true ↔ ¬Fits (2 ^ w) (a.toInt - b.toInt) := by
  simp only [BitVec.ssubOverflow, Nat.add_one_sub_one, Fits, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- Overflow is exactly the failure of the wrapped sum to be the integer sum. -/
theorem saddOverflow_iff_wraps (a b : BitVec (w + 1)) :
    a.saddOverflow b = true ↔ (a + b).toInt ≠ a.toInt + b.toInt := by
  constructor
  · intro overflow same
    exact (saddOverflow_iff_not_fits a b).mp overflow (same ▸ toInt_fits (a + b))
  · intro wraps
    by_contra quiet
    exact wraps (BitVec.toInt_add_of_not_saddOverflow quiet)

/-- Overflow is exactly the failure of the wrapped difference to be the integer difference. -/
theorem ssubOverflow_iff_wraps (a b : BitVec (w + 1)) :
    a.ssubOverflow b = true ↔ (a - b).toInt ≠ a.toInt - b.toInt := by
  constructor
  · intro overflow same
    exact (ssubOverflow_iff_not_fits a b).mp overflow (same ▸ toInt_fits (a - b))
  · intro wraps
    by_contra quiet
    exact wraps (BitVec.toInt_sub_of_not_ssubOverflow quiet)

private theorem add_signs (x y z : Bool) : (x == y && !(z == x)) = ((x ^^ z) && (y ^^ z)) := by
  cases x <;> cases y <;> cases z <;> rfl

private theorem sub_signs (x y z : Bool) :
    ((!x && y && z) || (x && !y && !z)) = ((x ^^ y) && (x ^^ z)) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem saddOverflow_eq_addTest (a b : BitVec w) : a.saddOverflow b = (addTest a b).msb := by
  rw [BitVec.saddOverflow_eq, addTest, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor, add_signs]

theorem ssubOverflow_eq_subTest (a b : BitVec w) : a.ssubOverflow b = (subTest a b).msb := by
  rw [BitVec.ssubOverflow_eq, subTest, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor, sub_signs]

/-- The sign test of a test word is the signed comparison with zero. -/
theorem saddOverflow_eq_slt (a b : BitVec w) : a.saddOverflow b = (addTest a b).slt 0#w := by
  rw [saddOverflow_eq_addTest, BitVec.slt_zero_eq_msb]

theorem ssubOverflow_eq_slt (a b : BitVec w) : a.ssubOverflow b = (subTest a b).slt 0#w := by
  rw [ssubOverflow_eq_subTest, BitVec.slt_zero_eq_msb]

end Width

/-! ## Machine words -/

theorem addOverflows_eq (left right : Word) : addOverflows left right = left.saddOverflow right := by
  rw [saddOverflow_eq_slt]
  rfl

theorem subOverflows_eq (left right : Word) : subOverflows left right = left.ssubOverflow right := by
  rw [ssubOverflow_eq_slt]
  rfl

/-- Signed overflow of a 64-bit sum: the wrapped sum differs from the integer
sum, the core predicate holds, the integer sum leaves `[-2^63, 2^63)`, and the
emitted test is set, all at once. -/
theorem add_overflow_characterized (left right : Word) :
    ((Binary.add.evaluate left right).toInt ≠ left.toInt + right.toInt ↔
        left.saddOverflow right = true) ∧
      (left.saddOverflow right = true ↔ ¬Fits (2 ^ 63) (left.toInt + right.toInt)) ∧
      (left.saddOverflow right = true ↔ addOverflows left right = true) :=
  ⟨(saddOverflow_iff_wraps left right).symm, saddOverflow_iff_not_fits left right,
    by rw [addOverflows_eq]⟩

/-- Signed overflow of a 64-bit difference, in the same four readings. -/
theorem sub_overflow_characterized (left right : Word) :
    ((Binary.sub.evaluate left right).toInt ≠ left.toInt - right.toInt ↔
        left.ssubOverflow right = true) ∧
      (left.ssubOverflow right = true ↔ ¬Fits (2 ^ 63) (left.toInt - right.toInt)) ∧
      (left.ssubOverflow right = true ↔ subOverflows left right = true) :=
  ⟨(ssubOverflow_iff_wraps left right).symm, ssubOverflow_iff_not_fits left right,
    by rw [subOverflows_eq]⟩

/-- The checked sum writes the wrapped sum exactly when the core predicate is clear. -/
theorem checkedAdd_eq (left right : Word) :
    checkedAdd left right = if left.saddOverflow right then none else some (left + right) := by
  rw [PreparedWordGuards.checkedAdd, addOverflows_eq]
  rfl

theorem checkedSub_eq (left right : Word) :
    checkedSub left right = if left.ssubOverflow right then none else some (left - right) := by
  rw [PreparedWordGuards.checkedSub, subOverflows_eq]
  rfl

/-- Without overflow the written word is the integer sum. -/
theorem add_exact_of_clear (left right : Word) (clear : left.saddOverflow right = false) :
    (left + right).toInt = left.toInt + right.toInt :=
  BitVec.toInt_add_of_not_saddOverflow (by simp [clear])

theorem sub_exact_of_clear (left right : Word) (clear : left.ssubOverflow right = false) :
    (left - right).toInt = left.toInt - right.toInt :=
  BitVec.toInt_sub_of_not_ssubOverflow (by simp [clear])

namespace Controls

abbrev maximum : Word := 0x7fffffffffffffff#64
abbrev minimum : Word := 0x8000000000000000#64
abbrev minusOne : Word := 0xffffffffffffffff#64

theorem maximum_plus_one :
    maximum.saddOverflow 1 = true ∧ addOverflows maximum 1 = true ∧ maximum + 1 = minimum := by
  decide

theorem minimum_minus_one :
    minimum.ssubOverflow 1 = true ∧ subOverflows minimum 1 = true ∧ minimum - 1 = maximum := by
  decide

/-- `-1 + 1` wraps as an unsigned sum and fits as a signed sum. -/
theorem unsigned_wrap_fits_signed :
    minusOne.uaddOverflow 1 = true ∧ minusOne.saddOverflow 1 = false ∧
      addOverflows minusOne 1 = false ∧ minusOne + 1 = 0 := by
  decide

theorem minimum_plus_minimum :
    minimum.saddOverflow minimum = true ∧ addOverflows minimum minimum = true ∧
      minimum + minimum = 0 := by
  decide

theorem fitting_endpoints :
    minimum.saddOverflow maximum = false ∧ (maximum - 1).saddOverflow 1 = false ∧
      (minimum + 1).ssubOverflow 1 = false ∧ maximum.ssubOverflow maximum = false := by
  decide

/-- The difference test word, `(a ^^^ b) &&& (a ^^^ r)`, computed on a sum. -/
def differenceTestOfSum (a b : Word) : Word := (a ^^^ b) &&& (a ^^^ (a + b))

/-- The sum test word, `(a ^^^ r) &&& (b ^^^ r)`, computed on a difference. -/
def sumTestOfDifference (a b : Word) : Word := (a ^^^ (a - b)) &&& (b ^^^ (a - b))

/-- The difference test on a sum reports an overflow of `0 + (-1)`, which does
not occur, and misses the overflow of `INT64_MAX + INT64_MAX`. -/
theorem difference_test_misclassifies_sums :
    (differenceTestOfSum 0 minusOne).msb = true ∧ (0 : Word).saddOverflow minusOne = false ∧
      (differenceTestOfSum maximum maximum).msb = false ∧
      maximum.saddOverflow maximum = true := by
  decide

/-- The sum test on a difference reports an overflow of `0 - 1` and misses the
overflow of `INT64_MIN - INT64_MAX`. -/
theorem sum_test_misclassifies_differences :
    (sumTestOfDifference 0 1).msb = true ∧ (0 : Word).ssubOverflow 1 = false ∧
      (sumTestOfDifference minimum maximum).msb = false ∧
      minimum.ssubOverflow maximum = true := by
  decide

end Controls

end Mettapedia.Machines.TIsa.SignedOverflow
