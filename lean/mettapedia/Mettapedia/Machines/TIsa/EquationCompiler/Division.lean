module

public import Mettapedia.Machines.TIsa.SignedDivision.Selection

/-!
# Quotient and remainder lowering for register programs

Language-level signed integer quotient and remainder differ from the processor's
total `SDiv` and `SRem` operations at three boundaries:

1. Divisor zero hands the turn back to the language (`elsewhere`) rather than
   returning `-1` or the dividend.
2. Quotient `(-2^63) / (-1) = +2^63` leaves the signed 64-bit word range and
   must report `overflow`, whereas `SDiv` wraps to `-2^63`. Remainder
   `(-2^63) % (-1) = 0` stays in range with no overflow.
3. Dialects distinguish truncated division/remainder (toward zero), floored
   division/remainder (toward minus infinity), and exact integer quotient
   (handing inexact quotients back to the language).

This file proves that the guarded lowering expressed in `Division.module` over
total `SignedArithmetic.divide` and checked signed addition/subtraction agrees
exactly with mathematical integer semantics on all 64-bit signed words, and
that every constant-divisor specialization (`0`, `1`, `-1`, `k ≥ 2`, `k ≤ -2`)
agrees with the dynamic lowering without spurious overflow.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Division

open SignedArithmetic

/-- Exact outcome of one arithmetic step on signed 64-bit words. -/
inductive Outcome where
  | value (w : Word)
  | overflow
  | elsewhere
  deriving DecidableEq, Repr

/-- The five language-level integer division and remainder operations. -/
inductive DivKind where
  | truncQuot
  | exactQuot
  | truncRem
  | floorRem
  | floorQuot
  deriving DecidableEq, Repr

/-- Compile-time classification of a divisor word. -/
inductive Divisor where
  | divZero
  | divOne
  | divNegOne
  | divPos (k : Word)
  | divNeg (k : Word)
  | divWord (b : Word)
  deriving DecidableEq, Repr

/-- Checked signed addition as executed by `TISA_BIN_SADD_CHK`. -/
def checkedAdd (x y : Word) : Outcome :=
  if x.saddOverflow y then .overflow else .value (x + y)

/-- Checked signed subtraction as executed by `TISA_BIN_SSUB_CHK`. -/
def checkedSub (x y : Word) : Outcome :=
  if x.ssubOverflow y then .overflow else .value (x - y)

/-- Encode an exact mathematical integer into a 64-bit signed word or overflow. -/
def ofExactInt (z : ℤ) : Outcome :=
  if -(2^63 : ℤ) ≤ z ∧ z < 2^63 then .value (BitVec.ofInt 64 z) else .overflow

/-- Mathematical integer specification of each operation on 64-bit signed inputs. -/
def spec (op : DivKind) (a b : Word) : Outcome :=
  if b = 0 then .elsewhere
  else match op with
    | .truncQuot => ofExactInt (a.toInt.tdiv b.toInt)
    | .exactQuot =>
      if a.toInt.tmod b.toInt = 0 then ofExactInt (a.toInt.tdiv b.toInt) else .elsewhere
    | .truncRem => ofExactInt (a.toInt.tmod b.toInt)
    | .floorRem => ofExactInt (a.toInt.fmod b.toInt)
    | .floorQuot => ofExactInt (a.toInt.fdiv b.toInt)

/-- Strict opposite-sign test on `(r, b)` (automatically false when `r = 0`). -/
def oppositeSigns (r b : Word) : Bool :=
  (r.slt 0 && (0 : Word).slt b) || ((0 : Word).slt r && b.slt 0)

/-- Semantics of the guarded lowering in `Division.module` for each divisor shape. -/
def lowered (op : DivKind) (a : Word) : Divisor → Outcome
  | .divZero => .elsewhere
  | .divOne =>
    match op with
    | .truncQuot | .exactQuot | .floorQuot => .value a
    | .truncRem | .floorRem => .value 0
  | .divNegOne =>
    match op with
    | .truncQuot | .exactQuot | .floorQuot => checkedSub 0 a
    | .truncRem | .floorRem => .value 0
  | .divPos k =>
    let q := (divide a k).1
    let r := (divide a k).2
    match op with
    | .truncQuot => .value q
    | .exactQuot => if r = 0 then .value q else .elsewhere
    | .truncRem => .value r
    | .floorRem => if r.slt 0 then checkedAdd r k else .value r
    | .floorQuot => if r.slt 0 then checkedSub q 1 else .value q
  | .divNeg k =>
    let q := (divide a k).1
    let r := (divide a k).2
    match op with
    | .truncQuot => .value q
    | .exactQuot => if r = 0 then .value q else .elsewhere
    | .truncRem => .value r
    | .floorRem => if (0 : Word).slt r then checkedAdd r k else .value r
    | .floorQuot => if (0 : Word).slt r then checkedSub q 1 else .value q
  | .divWord b =>
    if b = 0 then .elsewhere
    else match op with
      | .truncQuot =>
        if a = minimum ∧ b = -1 then checkedSub 0 a else .value (divide a b).1
      | .exactQuot =>
        if (divide a b).2 = 0 then
          if a = minimum ∧ b = -1 then checkedSub 0 a else .value (divide a b).1
        else .elsewhere
      | .truncRem => .value (divide a b).2
      | .floorRem =>
        let r := (divide a b).2
        if oppositeSigns r b then checkedAdd r b else .value r
      | .floorQuot =>
        if a = minimum ∧ b = -1 then checkedSub 0 a
        else
          let r := (divide a b).2
          let q := (divide a b).1
          if oppositeSigns r b then checkedSub q 1 else .value q

/-- Classify any compile-time literal divisor `k`. -/
def classify (k : Word) : Divisor :=
  if k = 0 then .divZero
  else if k = 1 then .divOne
  else if k = -1 then .divNegOne
  else if (0 : Word).slt k then .divPos k
  else .divNeg k

private theorem toInt_bounds (x : Word) : -(2^63 : ℤ) ≤ x.toInt ∧ x.toInt < 2^63 :=
  ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

private theorem minimum_toInt : minimum.toInt = -(2^63 : ℤ) := by decide

private theorem zero_toInt : (0 : Word).toInt = 0 := by decide

private theorem one_toInt : (1 : Word).toInt = 1 := by decide

private theorem negOne_toInt : (-1 : Word).toInt = -1 := by decide

private theorem eq_minimum_iff (x : Word) : x = minimum ↔ x.toInt = -(2^63 : ℤ) := by
  constructor
  · intro h; subst h; exact minimum_toInt
  · intro h; exact BitVec.eq_of_toInt_eq (h.trans minimum_toInt.symm)

private theorem eq_zero_iff (x : Word) : x = 0 ↔ x.toInt = 0 := by
  constructor
  · intro h; subst h; exact zero_toInt
  · intro h; exact BitVec.eq_of_toInt_eq (h.trans zero_toInt.symm)

private theorem eq_one_iff (x : Word) : x = 1 ↔ x.toInt = 1 := by
  constructor
  · intro h; subst h; exact one_toInt
  · intro h; exact BitVec.eq_of_toInt_eq (h.trans one_toInt.symm)

private theorem eq_negOne_iff (x : Word) : x = -1 ↔ x.toInt = -1 := by
  constructor
  · intro h; subst h; exact negOne_toInt
  · intro h; exact BitVec.eq_of_toInt_eq (h.trans negOne_toInt.symm)

private theorem slt_iff_toInt (x y : Word) : x.slt y = true ↔ x.toInt < y.toInt := by
  simp [BitVec.slt]

/-- Checked `0 - a` reports `.overflow` precisely at `a = -2^63`, and `.value (-a)` otherwise. -/
theorem checkedSub_zero (a : Word) :
    checkedSub 0 a = ofExactInt (-a.toInt) := by
  have hb := toInt_bounds a
  unfold checkedSub ofExactInt
  simp only [BitVec.ssubOverflow, zero_toInt, Int.zero_sub, Bool.or_eq_true, decide_eq_true_eq]
  by_cases hmin : a.toInt = -(2^63 : ℤ)
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1
    apply BitVec.eq_of_toInt_eq
    have hne : a ≠ minimum := fun h => hmin ((eq_minimum_iff a).mp h)
    have h0sub : (0 : Word) - a = -a := by simp
    rw [h0sub, BitVec.toInt_neg_of_ne_intMin hne, BitVec.toInt_ofInt]
    exact (Int.bmod_eq_of_le (by omega) (by omega)).symm

/-- Checked addition succeeds whenever the exact integer sum fits in 64 signed bits. -/
theorem checkedAdd_of_fits {x y : Word} (h : -(2^63 : ℤ) ≤ x.toInt + y.toInt ∧ x.toInt + y.toInt < 2^63) :
    checkedAdd x y = .value (BitVec.ofInt 64 (x.toInt + y.toInt)) := by
  unfold checkedAdd
  have hno : x.saddOverflow y = false := by
    simp only [BitVec.saddOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  rw [hno]; simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_add_of_not_saddOverflow (by simp [hno]), BitVec.toInt_ofInt]
  exact (Int.bmod_eq_of_le (by omega) (by omega)).symm

/-- Checked subtraction succeeds whenever the exact integer difference fits in 64 signed bits. -/
theorem checkedSub_of_fits {x y : Word} (h : -(2^63 : ℤ) ≤ x.toInt - y.toInt ∧ x.toInt - y.toInt < 2^63) :
    checkedSub x y = .value (BitVec.ofInt 64 (x.toInt - y.toInt)) := by
  unfold checkedSub
  have hno : x.ssubOverflow y = false := by
    simp only [BitVec.ssubOverflow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  rw [hno]; simp only [Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub_of_not_ssubOverflow (by simp [hno]), BitVec.toInt_ofInt]
  exact (Int.bmod_eq_of_le (by omega) (by omega)).symm

/-- For integers with `b ≠ 0`, `tmod` and `fmod` agree unless `r = a.tmod b` and `b`
have strictly opposite signs, in which case `a.fmod b = r + b` and `a.fdiv b = a.tdiv b - 1`. -/
private theorem fdiv_fmod_of_tdiv_tmod (a b : ℤ) (hb : b ≠ 0) :
    (if (a.tmod b < 0 ∧ 0 < b) ∨ (0 < a.tmod b ∧ b < 0) then a.tmod b + b else a.tmod b) = a.fmod b ∧
    (if (a.tmod b < 0 ∧ 0 < b) ∨ (0 < a.tmod b ∧ b < 0) then a.tdiv b - 1 else a.tdiv b) = a.fdiv b := by
  have hmul : b * a.tdiv b + a.tmod b = a := Int.mul_tdiv_add_tmod a b
  have hfmul : b * a.fdiv b + a.fmod b = a := Int.mul_fdiv_add_fmod a b
  by_cases hpos : 0 < b
  · have hlt : a.tmod b < b := by
      have := Int.tmod_lt_of_pos a hpos; omega
    have hgt : -b < a.tmod b := by
      have := Int.lt_tmod_of_pos a hpos; omega
    have hf0 : 0 ≤ a.fmod b := Int.fmod_nonneg_of_pos a hpos
    have hfb : a.fmod b < b := Int.fmod_lt_of_pos a hpos
    by_cases hr : a.tmod b < 0
    · have hcond : (a.tmod b < 0 ∧ 0 < b) ∨ (0 < a.tmod b ∧ b < 0) := .inl ⟨hr, hpos⟩
      rw [ite_eq_left hcond, ite_eq_left hcond]
      have hq : a.fdiv b = a.tdiv b - 1 := by nlinarith
      constructor <;> nlinarith
    · have hcond : ¬ ((a.tmod b < 0 ∧ 0 < b) ∨ (0 < a.tmod b ∧ b < 0)) := by omega
      rw [ite_eq_right hcond, ite_eq_right hcond]
      have hq : a.fdiv b = a.tdiv b := by nlinarith
      constructor <;> nlinarith
  · have hneg : b < 0 := by omega
    have hpos' : 0 < -b := by omega
    have hlt : a.tmod b < -b := by
      have h1 := Int.tmod_lt_of_pos a hpos'
      rw [Int.tmod_neg] at h1; exact h1
    have hgt : b < a.tmod b := by
      have h1 := Int.lt_tmod_of_pos a hpos'
      rw [Int.tmod_neg] at h1; omega
    have hneg_fmod : (-a).fmod (-b) = -(a.fmod b) := by
      have h1 := Int.mul_fdiv_add_fmod a b
      have h2 := Int.mul_fdiv_add_fmod (-a) (-b)
      have h3 : (-a).fdiv (-b) = a.fdiv b := by
        rw [Int.neg_fdiv_neg]
      nlinarith
    have hf0 : a.fmod b ≤ 0 := by
      have := Int.fmod_nonneg_of_pos (-a) hpos'
      omega
    have hfb : b < a.fmod b := by
      have := Int.fmod_lt_of_pos (-a) hpos'
      omega
    by_cases hr : 0 < a.tmod b
    · have hcond : (a.tmod b < 0 ∧ 0 < b) ∨ (0 < a.tmod b ∧ b < 0) := .inr ⟨hr, hneg⟩
      rw [ite_eq_left hcond, ite_eq_left hcond]
      have hq : a.fdiv b = a.tdiv b - 1 := by nlinarith
      constructor <;> nlinarith
    · have hcond : ¬ ((a.tmod b < 0 ∧ 0 < b) ∨ (0 < a.tmod b ∧ b < 0)) := by omega
      rw [ite_eq_right hcond, ite_eq_right hcond]
      have hq : a.fdiv b = a.tdiv b := by nlinarith
      constructor <;> nlinarith

/-- Floored-remainder adjustment `r + b` never overflows signed 64-bit arithmetic
when `r = (divide a b).2` and `b` have strictly opposite signs. -/
theorem floored_rem_add_no_overflow (a b : Word) (hb : b ≠ 0)
    (hopp : oppositeSigns (divide a b).2 b = true) :
    -(2^63 : ℤ) ≤ (divide a b).2.toInt + b.toInt ∧ (divide a b).2.toInt + b.toInt < 2^63 := by
  have ha := toInt_bounds a
  have hbb := toInt_bounds b
  have hbnz : b.toInt ≠ 0 := fun h => hb ((eq_zero_iff b).mpr h)
  have hrem : (divide a b).2.toInt = a.toInt.tmod b.toInt := by
    rw [divide]; exact BitVec.toInt_srem a b
  simp only [oppositeSigns, Bool.or_eq_true, Bool.and_eq_true, slt_iff_toInt, zero_toInt] at hopp
  rw [hrem] at hopp ⊢
  rcases hopp with ⟨hrneg, hbpos⟩ | ⟨hrpos, hbneg⟩
  · have hgt := Int.lt_tmod_of_pos a.toInt hbpos
    omega
  · have hlt : a.toInt.tmod b.toInt < -b.toInt := by
      have h1 := Int.tmod_lt_of_pos a.toInt (by omega : 0 < -b.toInt)
      rw [Int.tmod_neg] at h1; exact h1
    omega

/-- Floored-quotient adjustment `q - 1` never overflows signed 64-bit arithmetic
when `b ≠ 0`, `¬(a = -2^63 ∧ b = -1)`, and `r = (divide a b).2` has opposite sign to `b`. -/
theorem floored_quot_sub_no_overflow (a b : Word) (hb : b ≠ 0)
    (hposs : a ≠ minimum ∨ b ≠ -1)
    (hopp : oppositeSigns (divide a b).2 b = true) :
    -(2^63 : ℤ) ≤ (divide a b).1.toInt - 1 ∧ (divide a b).1.toInt - 1 < 2^63 := by
  have ha := toInt_bounds a
  have hbb := toInt_bounds b
  have hord := ordinary hb hposs
  simp only [oppositeSigns, Bool.or_eq_true, Bool.and_eq_true, slt_iff_toInt, zero_toInt] at hopp
  rw [hord.2] at hopp
  rw [hord.1]
  have hmul := Int.mul_tdiv_add_tmod a.toInt b.toInt
  have hqbounds : -(2^63 : ℤ) ≤ a.toInt.tdiv b.toInt ∧ a.toInt.tdiv b.toInt < 2^63 := by
    have := toInt_bounds (divide a b).1
    rwa [hord.1] at this
  -- If `tdiv = -2^63`, then `|b| ≥ 2` is impossible and `|b| = 1` implies `tmod = 0`.
  have hne : a.toInt.tdiv b.toInt ≠ -(2^63 : ℤ) := by
    intro hqmin
    have hrm : a.toInt.tmod b.toInt ≠ 0 := by omega
    have hbabs : b.toInt ≠ 1 ∧ b.toInt ≠ -1 := by
      refine ⟨fun h1 => ?_, fun h1 => ?_⟩
      · rw [h1, Int.tmod_one] at hrm; exact hrm rfl
      · rw [h1] at hrm; simp at hrm
    rcases hopp with ⟨hrneg, hbpos⟩ | ⟨hrpos, hbneg⟩
    · have hb2 : 2 ≤ b.toInt := by omega
      have hgt := Int.lt_tmod_of_pos a.toInt hbpos
      nlinarith
    · have hb2 : b.toInt ≤ -2 := by omega
      have hlt : a.toInt.tmod b.toInt < -b.toInt := by
        have h1 := Int.tmod_lt_of_pos a.toInt (by omega : 0 < -b.toInt)
        rw [Int.tmod_neg] at h1; exact h1
      nlinarith
  omega

/-- Main dynamic soundness theorem: for all 5 operations and all 64-bit signed words `a, b`,
the dynamic lowering in `Division.module` matches mathematical integer semantics exactly. -/
theorem lowered_dynamic_exact (op : DivKind) (a b : Word) :
    lowered op a (.divWord b) = spec op a b := by
  by_cases hb0 : b = 0
  · subst hb0; simp [lowered, spec]
  have hbnz : b.toInt ≠ 0 := fun h => hb0 ((eq_zero_iff b).mpr h)
  have hof : ∀ w : Word, ofExactInt w.toInt = .value w := fun w => by
    unfold ofExactInt
    rw [ite_eq_left (toInt_bounds w), BitVec.ofInt_toInt]
  cases op with
  | truncQuot =>
    simp only [lowered, spec, ite_eq_right hb0]
    by_cases hmin : a = minimum ∧ b = -1
    · rcases hmin with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, checkedSub_zero, minimum_toInt, negOne_toInt]
      rfl
    · have hposs : a ≠ minimum ∨ b ≠ -1 := not_and_or.mp hmin
      rw [ite_eq_right hmin]
      have hord := ordinary hb0 hposs
      rw [← hord.1, hof]
  | exactQuot =>
    simp only [lowered, spec, ite_eq_right hb0]
    have hrem : (divide a b).2.toInt = a.toInt.tmod b.toInt := by
      rw [divide]; exact BitVec.toInt_srem a b
    have hrem0 : ((divide a b).2 = 0) ↔ (a.toInt.tmod b.toInt = 0) := by
      rw [eq_zero_iff, hrem]
    by_cases hr : a.toInt.tmod b.toInt = 0
    · rw [ite_eq_left (hrem0.mpr hr), ite_eq_left hr]
      by_cases hmin : a = minimum ∧ b = -1
      · rcases hmin with ⟨rfl, rfl⟩
        rw [ite_eq_left ⟨rfl, rfl⟩, checkedSub_zero, minimum_toInt, negOne_toInt]
        rfl
      · have hposs : a ≠ minimum ∨ b ≠ -1 := not_and_or.mp hmin
        rw [ite_eq_right hmin]
        have hord := ordinary hb0 hposs
        rw [← hord.1, hof]
    · rw [ite_eq_right (mt hrem0.mp hr), ite_eq_right hr]
  | truncRem =>
    simp only [lowered, spec, ite_eq_right hb0]
    have hrem : (divide a b).2.toInt = a.toInt.tmod b.toInt := by
      rw [divide]; exact BitVec.toInt_srem a b
    rw [← hrem, hof]
  | floorRem =>
    simp only [lowered, spec, ite_eq_right hb0]
    have hrem : (divide a b).2.toInt = a.toInt.tmod b.toInt := by
      rw [divide]; exact BitVec.toInt_srem a b
    have hfm := (fdiv_fmod_of_tdiv_tmod a.toInt b.toInt hbnz).1
    have hopp_iff : oppositeSigns (divide a b).2 b = true ↔
        (a.toInt.tmod b.toInt < 0 ∧ 0 < b.toInt) ∨ (0 < a.toInt.tmod b.toInt ∧ b.toInt < 0) := by
      simp only [oppositeSigns, Bool.or_eq_true, Bool.and_eq_true, slt_iff_toInt, zero_toInt, hrem]
    by_cases hopp : oppositeSigns (divide a b).2 b = true
    · rw [ite_eq_left hopp]
      have hfits := floored_rem_add_no_overflow a b hb0 hopp
      rw [checkedAdd_of_fits hfits]
      rw [← hfm, ite_eq_left (hopp_iff.mp hopp), ← hrem]
      unfold ofExactInt
      rw [ite_eq_left hfits]
    · rw [ite_eq_right hopp]
      rw [← hfm, ite_eq_right (mt hopp_iff.mpr hopp), ← hrem, hof]
  | floorQuot =>
    simp only [lowered, spec, ite_eq_right hb0]
    by_cases hmin : a = minimum ∧ b = -1
    · rcases hmin with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, checkedSub_zero, minimum_toInt, negOne_toInt]
      rfl
    · have hposs : a ≠ minimum ∨ b ≠ -1 := not_and_or.mp hmin
      rw [ite_eq_right hmin]
      have hord := ordinary hb0 hposs
      have hfq := (fdiv_fmod_of_tdiv_tmod a.toInt b.toInt hbnz).2
      have hopp_iff : oppositeSigns (divide a b).2 b = true ↔
          (a.toInt.tmod b.toInt < 0 ∧ 0 < b.toInt) ∨ (0 < a.toInt.tmod b.toInt ∧ b.toInt < 0) := by
        simp only [oppositeSigns, Bool.or_eq_true, Bool.and_eq_true, slt_iff_toInt, zero_toInt, hord.2]
      by_cases hopp : oppositeSigns (divide a b).2 b = true
      · rw [ite_eq_left hopp]
        have hfits := floored_quot_sub_no_overflow a b hb0 hposs hopp
        have hfits1 : -(2^63 : ℤ) ≤ (divide a b).1.toInt - (1 : Word).toInt ∧
            (divide a b).1.toInt - (1 : Word).toInt < 2^63 := by
          rw [one_toInt]; exact hfits
        rw [checkedSub_of_fits hfits1, one_toInt]
        rw [← hfq, ite_eq_left (hopp_iff.mp hopp), ← hord.1]
        unfold ofExactInt
        rw [ite_eq_left hfits]
      · rw [ite_eq_right hopp]
        rw [← hfq, ite_eq_right (mt hopp_iff.mpr hopp), ← hord.1, hof]

/-- Constant-divisor specialization soundness: classifying any literal divisor `k`
into `{0, 1, -1, k ≥ 2, k ≤ -2}` preserves the exact mathematical outcome. -/
theorem lowered_constant_exact (op : DivKind) (a k : Word) :
    lowered op a (classify k) = spec op a k := by
  rw [← lowered_dynamic_exact op a k]
  unfold classify
  by_cases h0 : k = 0
  · subst h0; simp only [↓reduceIte, lowered]
  rw [ite_eq_right h0]
  by_cases h1 : k = 1
  · subst h1
    rw [ite_eq_left rfl]
    have h1nz : (1 : Word) ≠ 0 := by decide
    have h1nm : (1 : Word) ≠ -1 := by decide
    have hord := ordinary (x := a) h1nz (.inr h1nm)
    have hq1 : (divide a 1).1 = a :=
      BitVec.eq_of_toInt_eq (by rw [hord.1, one_toInt, Int.tdiv_one])
    have hr1 : (divide a 1).2 = 0 :=
      (eq_zero_iff _).mpr (by rw [hord.2, one_toInt, Int.tmod_one])
    have hnotm : ¬ (a = minimum ∧ (1 : Word) = -1) := fun h => h1nm h.2
    have hopp0 : oppositeSigns 0 1 = false := by decide
    cases op with
    | truncQuot => simp only [lowered, ite_eq_right h1nz, ite_eq_right hnotm, hq1]
    | exactQuot => simp only [lowered, ite_eq_right h1nz, hr1, ↓reduceIte, ite_eq_right hnotm, hq1]
    | truncRem => simp only [lowered, ite_eq_right h1nz, hr1]
    | floorRem => simp only [lowered, ite_eq_right h1nz, hr1, hopp0, Bool.false_eq_true, ↓reduceIte]
    | floorQuot => simp only [lowered, ite_eq_right h1nz, ite_eq_right hnotm, hr1, hq1, hopp0, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right h1]
  by_cases hm1 : k = -1
  · subst hm1
    rw [ite_eq_left rfl]
    have hm1nz : (-1 : Word) ≠ 0 := by decide
    have hopp0 : oppositeSigns 0 (-1) = false := by decide
    have hneg_eq : ∀ hne : a ≠ minimum, checkedSub 0 a = .value (-a) := fun hne => by
      rw [checkedSub_zero]
      unfold ofExactInt
      have ha := toInt_bounds a
      have hneInt : a.toInt ≠ -(2^63 : ℤ) := fun h => hne ((eq_minimum_iff a).mpr h)
      rw [ite_eq_left (by omega)]
      congr 1; apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_ofInt, BitVec.toInt_neg_of_ne_intMin hne]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    cases op with
    | truncQuot =>
      simp only [lowered, ite_eq_right hm1nz, minus_one]
      by_cases hmin : a = minimum
      · subst hmin; simp only [and_self, ↓reduceIte]
      · simp only [hmin, false_and, ↓reduceIte, hneg_eq hmin]
    | exactQuot =>
      simp only [lowered, ite_eq_right hm1nz, minus_one, ↓reduceIte]
      by_cases hmin : a = minimum
      · subst hmin; simp only [and_self, ↓reduceIte]
      · simp only [hmin, false_and, ↓reduceIte, hneg_eq hmin]
    | truncRem =>
      simp only [lowered, ite_eq_right hm1nz, minus_one]
    | floorRem =>
      simp only [lowered, ite_eq_right hm1nz, minus_one, hopp0, Bool.false_eq_true, ↓reduceIte]
    | floorQuot =>
      simp only [lowered, ite_eq_right hm1nz, minus_one]
      by_cases hmin : a = minimum
      · subst hmin; simp only [and_self, ↓reduceIte]
      · simp only [hmin, false_and, ↓reduceIte, hneg_eq hmin, hopp0, Bool.false_eq_true]
  rw [ite_eq_right hm1]
  by_cases hpos : (0 : Word).slt k = true
  · rw [ite_eq_left hpos]
    have hnotneg : k.slt 0 = false := by
      rw [Bool.eq_false_iff]; intro hlt
      rw [slt_iff_toInt] at hpos hlt; omega
    have hnm1 : ¬ (a = minimum ∧ k = -1) := fun h => hm1 h.2
    have hopp : ∀ r : Word, oppositeSigns r k = r.slt 0 := fun r => by
      simp only [oppositeSigns, hpos, hnotneg, Bool.and_true, Bool.and_false, Bool.or_false]
    cases op with
    | truncQuot => simp only [lowered, ite_eq_right h0, ite_eq_right hnm1]
    | exactQuot => simp only [lowered, ite_eq_right h0, ite_eq_right hnm1]
    | truncRem => simp only [lowered, ite_eq_right h0]
    | floorRem => simp only [lowered, ite_eq_right h0, hopp]
    | floorQuot => simp only [lowered, ite_eq_right h0, ite_eq_right hnm1, hopp]
  · rw [ite_eq_right hpos]
    have hkneg : k.slt 0 = true := by
      rw [slt_iff_toInt, zero_toInt]
      have hknz : k.toInt ≠ 0 := fun h => h0 ((eq_zero_iff k).mpr h)
      have hnotpos : ¬ (0 < k.toInt) := fun h => hpos ((slt_iff_toInt 0 k).mpr (by rw [zero_toInt]; exact h))
      omega
    have hnotpos : (0 : Word).slt k = false := Bool.eq_false_iff.mpr hpos
    have hnm1 : ¬ (a = minimum ∧ k = -1) := fun h => hm1 h.2
    have hopp : ∀ r : Word, oppositeSigns r k = (0 : Word).slt r := fun r => by
      simp only [oppositeSigns, hkneg, hnotpos, Bool.and_true, Bool.and_false, Bool.false_or]
    cases op with
    | truncQuot => simp only [lowered, ite_eq_right h0, ite_eq_right hnm1]
    | exactQuot => simp only [lowered, ite_eq_right h0, ite_eq_right hnm1]
    | truncRem => simp only [lowered, ite_eq_right h0]
    | floorRem => simp only [lowered, ite_eq_right h0, hopp]
    | floorQuot => simp only [lowered, ite_eq_right h0, ite_eq_right hnm1, hopp]

/-- Observe a division outcome only through equality with zero, preserving
overflow and language handoff identically. -/
def observeZero {α : Type} (f : Bool → α) : Outcome → Option α
  | .value w => some (f (w == 0))
  | .overflow | .elsewhere => none

/-- Law 1 (zero-only remainder equivalence): for all 64-bit signed words `a, b`,
floored remainder and truncated remainder agree on whether they fail and on
whether their result is zero. -/
theorem floorRem_eq_zero_iff_truncRem_eq_zero (a b : Word) :
    spec .floorRem a b = .value 0 ↔ spec .truncRem a b = .value 0 := by
  by_cases hb0 : b = 0
  · subst hb0; simp [spec]
  have hbnz : b.toInt ≠ 0 := fun h => hb0 ((eq_zero_iff b).mpr h)
  have hfm := (fdiv_fmod_of_tdiv_tmod a.toInt b.toInt hbnz).1
  have hrem_bounds : -(2^63 : ℤ) ≤ a.toInt.tmod b.toInt ∧ a.toInt.tmod b.toInt < 2^63 := by
    have h := toInt_bounds (divide a b).2
    rw [divide, BitVec.toInt_srem] at h
    exact h
  have hfrem_bounds : -(2^63 : ℤ) ≤ a.toInt.fmod b.toInt ∧ a.toInt.fmod b.toInt < 2^63 := by
    have hb := toInt_bounds b
    by_cases hpos : 0 < b.toInt
    · have h0 := Int.fmod_nonneg_of_pos a.toInt hpos
      have h1 := Int.fmod_lt_of_pos a.toInt hpos
      omega
    · have hneg : b.toInt < 0 := by omega
      have hpos' : 0 < -b.toInt := by omega
      have hmul1 := Int.mul_fdiv_add_fmod a.toInt b.toInt
      have hmul2 := Int.mul_fdiv_add_fmod (-a.toInt) (-b.toInt)
      have hfd : (-a.toInt).fdiv (-b.toInt) = a.toInt.fdiv b.toInt := Int.neg_fdiv_neg _ _
      have hfneg : (-a.toInt).fmod (-b.toInt) = -(a.toInt.fmod b.toInt) := by nlinarith
      have h0 := Int.fmod_nonneg_of_pos (-a.toInt) hpos'
      have h1 := Int.fmod_lt_of_pos (-a.toInt) hpos'
      omega
  have hzero_iff : a.toInt.fmod b.toInt = 0 ↔ a.toInt.tmod b.toInt = 0 := by
    rw [← hfm]
    by_cases hpos : 0 < b.toInt
    · have hgt := Int.lt_tmod_of_pos a.toInt hpos
      split_ifs <;> omega
    · have hneg : b.toInt < 0 := by omega
      have hlt : a.toInt.tmod b.toInt < -b.toInt := by
        have h1 := Int.tmod_lt_of_pos a.toInt (by omega : 0 < -b.toInt)
        rw [Int.tmod_neg] at h1; exact h1
      split_ifs <;> omega
  simp only [spec, ite_eq_right hb0, ofExactInt, ite_eq_left hrem_bounds, ite_eq_left hfrem_bounds,
    Outcome.value.injEq]
  constructor
  · intro h
    have hf0 : a.toInt.fmod b.toInt = 0 := by
      have h1 := congrArg BitVec.toInt h
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le hfrem_bounds.1 hfrem_bounds.2, zero_toInt] at h1
      exact h1
    rw [hzero_iff.mp hf0]; rfl
  · intro h
    have ht0 : a.toInt.tmod b.toInt = 0 := by
      have h1 := congrArg BitVec.toInt h
      rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le hrem_bounds.1 hrem_bounds.2, zero_toInt] at h1
      exact h1
    rw [hzero_iff.mpr ht0]; rfl

/-- Any zero-only observer receives the exact same result from `floorRem` and `truncRem`,
including on divisor zero. -/
theorem floorRem_observeZero {α : Type} (f : Bool → α) (a b : Word) :
    observeZero f (spec .floorRem a b) = observeZero f (spec .truncRem a b) := by
  by_cases hb0 : b = 0
  · subst hb0; simp [spec, observeZero]
  have h1 := floorRem_eq_zero_iff_truncRem_eq_zero a b
  have hrem_bounds : -(2^63 : ℤ) ≤ a.toInt.tmod b.toInt ∧ a.toInt.tmod b.toInt < 2^63 := by
    have h := toInt_bounds (divide a b).2
    rw [divide, BitVec.toInt_srem] at h
    exact h
  have hfrem_bounds : -(2^63 : ℤ) ≤ a.toInt.fmod b.toInt ∧ a.toInt.fmod b.toInt < 2^63 := by
    have hb := toInt_bounds b
    have hbnz : b.toInt ≠ 0 := fun h => hb0 ((eq_zero_iff b).mpr h)
    by_cases hpos : 0 < b.toInt
    · exact ⟨by have := Int.fmod_nonneg_of_pos a.toInt hpos; omega,
             by have := Int.fmod_lt_of_pos a.toInt hpos; omega⟩
    · have hpos' : 0 < -b.toInt := by omega
      have hmul1 := Int.mul_fdiv_add_fmod a.toInt b.toInt
      have hmul2 := Int.mul_fdiv_add_fmod (-a.toInt) (-b.toInt)
      have hfd : (-a.toInt).fdiv (-b.toInt) = a.toInt.fdiv b.toInt := Int.neg_fdiv_neg _ _
      have hfneg : (-a.toInt).fmod (-b.toInt) = -(a.toInt.fmod b.toInt) := by nlinarith
      have h0 := Int.fmod_nonneg_of_pos (-a.toInt) hpos'
      have h1 := Int.fmod_lt_of_pos (-a.toInt) hpos'
      omega
  simp only [spec, ite_eq_right hb0, ofExactInt, ite_eq_left hrem_bounds, ite_eq_left hfrem_bounds,
    observeZero] at h1 ⊢
  congr 1; congr 1
  rw [Bool.eq_iff_iff]
  simpa [beq_iff_eq] using h1

/-- Semantics of `dividedKnownOp` in `Division.module` when `rem(a, d) = 0` is
already established in context: omits both divisor-zero and remainder checks,
while keeping the signed-minimum overflow guard for `-2^63 / -1`. -/
def loweredKnown (a : Word) : Divisor → Outcome
  | .divZero => .elsewhere
  | .divOne => .value a
  | .divNegOne => checkedSub 0 a
  | .divPos k => .value (divide a k).1
  | .divNeg k => .value (divide a k).1
  | .divWord b =>
    if a = minimum ∧ b = -1 then checkedSub 0 a else .value (divide a b).1

/-- A zero remainder (floored or truncated) guarantees the divisor is nonzero
and the truncated mathematical remainder is zero. -/
theorem rem_zero_implies_nonzero (a b : Word)
    (hz : spec .floorRem a b = .value 0 ∨ spec .truncRem a b = .value 0) :
    b ≠ 0 ∧ a.toInt.tmod b.toInt = 0 := by
  have ht : spec .truncRem a b = .value 0 := by
    rcases hz with hf | ht
    · exact (floorRem_eq_zero_iff_truncRem_eq_zero a b).mp hf
    · exact ht
  have hb0 : b ≠ 0 := by
    intro h; subst h; simp [spec] at ht
  refine ⟨hb0, ?_⟩
  have hrem_bounds : -(2^63 : ℤ) ≤ a.toInt.tmod b.toInt ∧ a.toInt.tmod b.toInt < 2^63 := by
    have h := toInt_bounds (divide a b).2
    rw [divide, BitVec.toInt_srem] at h
    exact h
  simp only [spec, ite_eq_right hb0, ofExactInt, ite_eq_left hrem_bounds,
    Outcome.value.injEq] at ht
  have h1 := congrArg BitVec.toInt ht
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le hrem_bounds.1 hrem_bounds.2, zero_toInt] at h1
  exact h1

/-- Law 2 (exact quotient behind a zero-remainder test): when either floored or
truncated remainder of `(a, b)` is `0`, `exactQuot` agrees with `truncQuot`. -/
theorem exactQuot_eq_truncQuot_of_rem_zero (a b : Word)
    (hz : spec .floorRem a b = .value 0 ∨ spec .truncRem a b = .value 0) :
    spec .exactQuot a b = spec .truncQuot a b := by
  rcases rem_zero_implies_nonzero a b hz with ⟨hb0, ht0⟩
  simp only [spec, ite_eq_right hb0, ht0, ↓reduceIte]

/-- Dynamic soundness of `dividedKnownOp` behind a zero-remainder test. -/
theorem loweredKnown_dynamic_exact (a b : Word)
    (hz : spec .floorRem a b = .value 0 ∨ spec .truncRem a b = .value 0) :
    loweredKnown a (.divWord b) = spec .exactQuot a b := by
  rcases rem_zero_implies_nonzero a b hz with ⟨hb0, _⟩
  rw [exactQuot_eq_truncQuot_of_rem_zero a b hz, ← lowered_dynamic_exact .truncQuot a b]
  simp only [loweredKnown, lowered, ite_eq_right hb0]

/-- Constant-divisor soundness of `dividedKnownOp` behind a zero-remainder test. -/
theorem loweredKnown_constant_exact (a k : Word)
    (hz : spec .floorRem a k = .value 0 ∨ spec .truncRem a k = .value 0) :
    loweredKnown a (classify k) = spec .exactQuot a k := by
  rw [exactQuot_eq_truncQuot_of_rem_zero a k hz, ← lowered_constant_exact .truncQuot a k]
  unfold classify
  by_cases h0 : k = 0
  · subst h0; simp [loweredKnown, lowered]
  rw [ite_eq_right h0]
  by_cases h1 : k = 1
  · subst h1; simp [loweredKnown, lowered]
  rw [ite_eq_right h1]
  by_cases hm1 : k = -1
  · subst hm1; simp [loweredKnown, lowered]
  rw [ite_eq_right hm1]
  by_cases hpos : (0 : Word).slt k = true
  · rw [ite_eq_left hpos]; rfl
  · rw [ite_eq_right hpos]; rfl

/-- Power-of-two divisibility law for t-ISA selection: for any `1 ≤ n ≤ 63` and
any signed power-of-two divisor `k` with `|k| = 2^n`, total `SRem a k = 0` holds
iff the low `n` bits of `a` are zero (`a &&& (2^n - 1) = 0`). -/
theorem srem_pow2_eq_zero_iff_mask_eq_zero (a k : Word) (n : Nat)
    (hn1 : 1 ≤ n) (hn63 : n ≤ 63) (hk : k.toInt.natAbs = 2 ^ n) :
    (divide a k).2 = 0 ↔ (a &&& ((1#64 <<< n) - 1#64)) = 0 := by
  have hpow_lt : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hmask_nat : (((1#64 <<< n) - 1#64 : Word).toNat) = 2 ^ n - 1 := by
    have hshift : (1#64 <<< n : Word).toNat = 2 ^ n := by
      rw [BitVec.toNat_shiftLeft, show (1#64 : Word).toNat = 1 by decide, Nat.shiftLeft_eq,
        Nat.one_mul]
      exact Nat.mod_eq_of_lt hpow_lt
    rw [BitVec.toNat_sub, hshift]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    have h1 : (1#64 : Word).toNat = 1 := by decide
    rw [h1]
    have hlt : 2 ^ n - 1 < 2 ^ 64 := by omega
    have heq : 2 ^ 64 - 1 + 2 ^ n = 2 ^ 64 + (2 ^ n - 1) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  have hand_zero : (a &&& ((1#64 <<< n) - 1#64)) = 0 ↔ a.toNat % 2 ^ n = 0 := by
    rw [BitVec.toNat_eq, BitVec.toNat_and, hmask_nat, Nat.and_two_pow_sub_one_eq_mod]
    rfl
  have hrem_zero : (divide a k).2 = 0 ↔ (2 ^ n : ℤ) ∣ a.toInt := by
    rw [eq_zero_iff, divide, BitVec.toInt_srem]
    have hdvd : a.toInt.tmod k.toInt = 0 ↔ k.toInt ∣ a.toInt := by
      constructor
      · intro hm
        have hmul := Int.mul_tdiv_add_tmod a.toInt k.toInt
        exact ⟨a.toInt.tdiv k.toInt, by omega⟩
      · rintro ⟨q, hq⟩
        rw [hq, Int.mul_tmod_right]
    rw [hdvd, ← Int.natAbs_dvd, hk]
    push_cast
    rfl
  have hdvd_nat : (2 ^ n : ℤ) ∣ a.toInt ↔ a.toNat % 2 ^ n = 0 := by
    have hpow64 : (2 ^ n : ℤ) ∣ (2 ^ 64 : ℤ) := by
      refine ⟨(2 ^ (64 - n) : ℤ), ?_⟩
      rw [← pow_add, show n + (64 - n) = 64 by omega]
    have htoInt := BitVec.toInt_eq_toNat_cond a
    split_ifs at htoInt with hlt
    · rw [htoInt]
      constructor
      · rintro ⟨q, hq⟩
        have hq0 : 0 ≤ q := by
          have hpos : (0 : ℤ) < 2 ^ n := by positivity
          nlinarith
        lift q to ℕ using hq0
        have hnat : a.toNat = 2 ^ n * q := by exact_mod_cast hq
        rw [hnat, Nat.mul_mod_right]
      · intro hm
        refine ⟨(a.toNat / 2 ^ n : ℕ), ?_⟩
        have hnat : a.toNat = 2 ^ n * (a.toNat / 2 ^ n) := by
          have := Nat.div_add_mod a.toNat (2 ^ n); omega
        exact_mod_cast hnat
    · rw [htoInt]
      constructor
      · intro hd
        have hd2 : (2 ^ n : ℤ) ∣ (a.toNat : ℤ) := by
          have hadd := Int.dvd_add hd hpow64
          simpa using hadd
        rcases hd2 with ⟨q, hq⟩
        have hq0 : 0 ≤ q := by
          have hpos : (0 : ℤ) < 2 ^ n := by positivity
          nlinarith
        lift q to ℕ using hq0
        have hnat : a.toNat = 2 ^ n * q := by exact_mod_cast hq
        rw [hnat, Nat.mul_mod_right]
      · intro hm
        have hd2 : (2 ^ n : ℤ) ∣ (a.toNat : ℤ) := by
          refine ⟨(a.toNat / 2 ^ n : ℕ), ?_⟩
          have hnat : a.toNat = 2 ^ n * (a.toNat / 2 ^ n) := by
            have := Nat.div_add_mod a.toNat (2 ^ n); omega
          exact_mod_cast hnat
        exact Int.dvd_sub hd2 hpow64
  rw [hrem_zero, hdvd_nat, ← hand_zero]

/-- Power-of-two exact quotient law for t-ISA selection: when the low `n` bits
of `a` are known to be zero (`1 ≤ n ≤ 62`), signed quotient `SDiv a (2^n)` is
simply arithmetic right shift `a.sshiftRight n` with no sign bias. -/
theorem sdiv_pos_pow2_eq_sar_of_mask_eq_zero (a : Word) (n : Nat)
    (hn1 : 1 ≤ n) (hn62 : n ≤ 62)
    (hmask : (a &&& ((1#64 <<< n) - 1#64)) = 0) :
    (divide a (1#64 <<< n)).1 = a.sshiftRight n := by
  have hk_lt : 2 ^ n < 2 ^ 63 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hk_lt64 : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hk_nat : (1#64 <<< n : Word).toNat = 2 ^ n := by
    rw [BitVec.toNat_shiftLeft, show (1#64 : Word).toNat = 1 by decide, Nat.shiftLeft_eq,
      Nat.one_mul]
    exact Nat.mod_eq_of_lt hk_lt64
  have hk_toInt : (1#64 <<< n : Word).toInt = (2 ^ n : ℤ) := by
    rw [BitVec.toInt_eq_toNat_cond, hk_nat, ite_eq_left (by omega)]
    push_cast; rfl
  have hk_abs : (1#64 <<< n : Word).toInt.natAbs = 2 ^ n := by
    rw [hk_toInt]; exact_mod_cast Int.natAbs_natCast (2 ^ n)
  have hk_nz : (1#64 <<< n : Word) ≠ 0 := by
    intro h0; rw [h0] at hk_nat
    have h0nat : (0 : Word).toNat = 0 := by decide
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  have hk_nm1 : (1#64 <<< n : Word) ≠ -1 := by
    intro hm1
    have h1 : (1#64 <<< n : Word).toInt = -1 := by rw [hm1]; exact negOne_toInt
    rw [hk_toInt] at h1
    have hpos : (0 : ℤ) < 2 ^ n := by positivity
    omega
  have hrem0 : (divide a (1#64 <<< n)).2 = 0 :=
    (srem_pow2_eq_zero_iff_mask_eq_zero a (1#64 <<< n) n hn1 (by omega) hk_abs).mpr hmask
  have hord := ordinary (x := a) hk_nz (.inr hk_nm1)
  have htmod0 : a.toInt.tmod (2 ^ n : ℤ) = 0 := by
    have h1 := hord.2
    rw [hrem0, zero_toInt, hk_toInt] at h1
    exact h1.symm
  have hpos : (0 : ℤ) < 2 ^ n := by positivity
  have hfq := (fdiv_fmod_of_tdiv_tmod a.toInt (2 ^ n : ℤ) (by omega)).2
  have hdiv_eq : a.toInt.tdiv (2 ^ n : ℤ) = a.toInt.fdiv (2 ^ n : ℤ) := by
    rw [← hfq, htmod0]; simp
  have hfdiv_ediv : a.toInt.fdiv (2 ^ n : ℤ) = a.toInt / ↑(2 ^ n : ℕ) := by
    have h1 := Int.mul_fdiv_add_fmod a.toInt (2 ^ n : ℤ)
    have h2 := Int.mul_ediv_add_emod a.toInt (2 ^ n : ℤ)
    have hf0 := Int.fmod_nonneg_of_pos a.toInt hpos
    have hfb := Int.fmod_lt_of_pos a.toInt hpos
    have he0 := Int.emod_nonneg a.toInt (by omega : (2 ^ n : ℤ) ≠ 0)
    have heb := Int.emod_lt_of_pos a.toInt hpos
    have hcast : ((2 ^ n : ℕ) : ℤ) = (2 ^ n : ℤ) := by push_cast; rfl
    rw [hcast]
    nlinarith
  apply BitVec.eq_of_toInt_eq
  rw [hord.1, hk_toInt, hdiv_eq, hfdiv_ediv, BitVec.toInt_sshiftRight]
  exact (Int.shiftRight_eq_div_pow a.toInt n).symm

/-- Negative power-of-two exact quotient law for t-ISA selection: for any `1 ≤ n ≤ 63`
(including `k = -2^63` when `n = 63`), when the low `n` bits of `a` are zero,
`SDiv a (-(2^n))` is `-(a.sshiftRight n)` with no sign bias. -/
theorem sdiv_neg_pow2_eq_neg_sar_of_mask_eq_zero (a : Word) (n : Nat)
    (hn1 : 1 ≤ n) (hn63 : n ≤ 63)
    (hmask : (a &&& ((1#64 <<< n) - 1#64)) = 0) :
    (divide a (-(1#64 <<< n))).1 = -(a.sshiftRight n) := by
  by_cases hn63eq : n = 63
  · subst hn63eq
    have hpow : (-(1#64 <<< 63) : Word) = minimum := by decide
    have hmask' : (a &&& 0x7FFFFFFFFFFFFFFF#64) = 0 := by
      simpa [show ((1#64 <<< 63) - 1#64 : Word) = 0x7FFFFFFFFFFFFFFF#64 by decide] using hmask
    have ha_cases : a = 0 ∨ a = minimum := by
      have hnat : a.toNat % 2 ^ 63 = 0 := by
        have h := congrArg BitVec.toNat hmask'
        rw [BitVec.toNat_and, show (0x7FFFFFFFFFFFFFFF#64 : Word).toNat = 2 ^ 63 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, show (0 : Word).toNat = 0 by decide] at h
        exact h
      have hlt := a.isLt
      have hq : a.toNat = 0 ∨ a.toNat = 2 ^ 63 := by omega
      rcases hq with h0 | hm
      · left; exact BitVec.eq_of_toNat_eq (by simpa using h0)
      · right; exact BitVec.eq_of_toNat_eq (by rw [hm]; decide)
    rw [hpow]
    rcases ha_cases with rfl | rfl <;> decide
  · have hn62 : n ≤ 62 := by omega
    have hk_lt : 2 ^ n < 2 ^ 63 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hk_lt64 : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hpos_word : (1#64 <<< n : Word).toNat = 2 ^ n := by
      rw [BitVec.toNat_shiftLeft, show (1#64 : Word).toNat = 1 by decide, Nat.shiftLeft_eq,
        Nat.one_mul]
      exact Nat.mod_eq_of_lt hk_lt64
    have hpos_toInt : (1#64 <<< n : Word).toInt = (2 ^ n : ℤ) := by
      rw [BitVec.toInt_eq_toNat_cond, hpos_word, ite_eq_left (by omega)]
      push_cast; rfl
    have hpos_ne_min : (1#64 <<< n : Word) ≠ minimum := by
      intro h; have h1 := congrArg BitVec.toInt h
      rw [hpos_toInt, minimum_toInt] at h1
      have : (0 : ℤ) < 2 ^ n := by positivity
      omega
    have hk_toInt : (-(1#64 <<< n) : Word).toInt = -(2 ^ n : ℤ) := by
      rw [BitVec.toInt_neg_of_ne_intMin hpos_ne_min, hpos_toInt]
    have hk_nz : (-(1#64 <<< n) : Word) ≠ 0 := by
      intro h; have h1 := congrArg BitVec.toInt h
      rw [hk_toInt, zero_toInt] at h1
      have : (0 : ℤ) < 2 ^ n := by positivity
      omega
    have hk_nm1 : (-(1#64 <<< n) : Word) ≠ -1 := by
      intro h; have h1 := congrArg BitVec.toInt h
      rw [hk_toInt, negOne_toInt] at h1
      have h2 : (2 : ℤ) ≤ 2 ^ n := by
        have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn1
        exact_mod_cast this
      omega
    have hpos_eq := sdiv_pos_pow2_eq_sar_of_mask_eq_zero a n hn1 hn62 hmask
    have hpos_nz : (1#64 <<< n : Word) ≠ 0 := by
      intro h; have h1 := congrArg BitVec.toInt h
      rw [hpos_toInt, zero_toInt] at h1
      have : (0 : ℤ) < 2 ^ n := by positivity
      omega
    have hpos_nm1 : (1#64 <<< n : Word) ≠ -1 := by
      intro h; have h1 := congrArg BitVec.toInt h
      rw [hpos_toInt, negOne_toInt] at h1
      have : (0 : ℤ) < 2 ^ n := by positivity
      omega
    have hord_pos := ordinary (x := a) hpos_nz (.inr hpos_nm1)
    have hord_neg := ordinary (x := a) hk_nz (.inr hk_nm1)
    have hsar_ne_min : a.sshiftRight n ≠ minimum := by
      intro hmin
      have h1 := congrArg BitVec.toInt hmin
      rw [← hpos_eq, hord_pos.1, hpos_toInt, minimum_toInt] at h1
      have ha := toInt_bounds a
      have h2 : (2 : ℤ) ≤ 2 ^ n := by
        have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn1
        exact_mod_cast this
      have hmul := Int.mul_tdiv_add_tmod a.toInt (2 ^ n : ℤ)
      have hrem : a.toInt.tmod (2 ^ n : ℤ) < 2 ^ n :=
        Int.tmod_lt_of_pos a.toInt (by positivity)
      nlinarith
    apply BitVec.eq_of_toInt_eq
    rw [hord_neg.1, hk_toInt, Int.tdiv_neg, BitVec.toInt_neg_of_ne_intMin hsar_ne_min,
      ← hpos_eq, hord_pos.1, hpos_toInt]

/-- For a nonnegative word `a` (`a.slt 0 = false`, i.e., `natural` in `tisa_code.c`),
`SRem a k` for any signed power-of-two `k` (`|k| = 2^n`, `1 ≤ n ≤ 63`) is exactly
`a &&& (2^n - 1)` for every value observation, not only comparison with zero. -/
theorem srem_natural_pow2_eq_and (a k : Word) (n : Nat)
    (hnat : a.slt 0 = false) (hn1 : 1 ≤ n) (hn63 : n ≤ 63) (hk : k.toInt.natAbs = 2 ^ n) :
    (divide a k).2 = a &&& ((1#64 <<< n) - 1#64) := by
  have ha0 : 0 ≤ a.toInt := by
    have hnot : ¬ (a.toInt < 0) := by
      intro hlt
      have ht := (slt_iff_toInt a 0).mpr (by rw [zero_toInt]; exact hlt)
      rw [hnat] at ht; exact Bool.false_ne_true ht
    omega
  have ha_nat : a.toInt = (a.toNat : ℤ) := by
    have htoInt := BitVec.toInt_eq_toNat_cond a
    have ha := toInt_bounds a
    split_ifs at htoInt with hlt
    · exact htoInt
    · have hlt64 := a.isLt; omega
  have hpow_lt : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hmask_nat : (((1#64 <<< n) - 1#64 : Word).toNat) = 2 ^ n - 1 := by
    have hshift : (1#64 <<< n : Word).toNat = 2 ^ n := by
      rw [BitVec.toNat_shiftLeft, show (1#64 : Word).toNat = 1 by decide, Nat.shiftLeft_eq,
        Nat.one_mul]
      exact Nat.mod_eq_of_lt hpow_lt
    rw [BitVec.toNat_sub, hshift]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    have h1 : (1#64 : Word).toNat = 1 := by decide
    rw [h1]
    have hlt : 2 ^ n - 1 < 2 ^ 64 := by omega
    have heq : 2 ^ 64 - 1 + 2 ^ n = 2 ^ 64 + (2 ^ n - 1) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  have hand_toNat : (a &&& ((1#64 <<< n) - 1#64)).toNat = a.toNat % 2 ^ n := by
    rw [BitVec.toNat_and, hmask_nat, Nat.and_two_pow_sub_one_eq_mod]
  have hrem_toInt : (divide a k).2.toInt = (a.toNat % 2 ^ n : ℤ) := by
    rw [divide, BitVec.toInt_srem]
    have hk_cases : k.toInt = (2 ^ n : ℤ) ∨ k.toInt = -(2 ^ n : ℤ) := by
      have habs : k.toInt.natAbs = 2 ^ n := hk
      rcases Int.natAbs_eq k.toInt with h | h <;> rw [habs] at h
      · left; exact_mod_cast h
      · right; push_cast at h; exact h
    have htmod : a.toInt.tmod k.toInt = a.toInt.tmod (2 ^ n : ℤ) := by
      rcases hk_cases with h | h
      · rw [h]
      · rw [h, Int.tmod_neg]
    rw [htmod, ha_nat]
    have hcast : (2 ^ n : ℤ) = ((2 ^ n : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod]
  have hmod_lt63 : a.toNat % 2 ^ n < 2 ^ 63 := by
    have ha_lt63 : a.toNat < 2 ^ 63 := by
      have := BitVec.toInt_lt (x := a); omega
    exact lt_of_le_of_lt (Nat.mod_le _ _) ha_lt63
  apply BitVec.eq_of_toInt_eq
  rw [hrem_toInt, BitVec.toInt_eq_toNat_cond, hand_toNat, ite_eq_left (by omega), Int.natCast_emod]
  push_cast; rfl

/-- Soundness of the known-zero-bits abstract domain (`(x &&& z) = 0`) under branch
refinement, join, bitwise AND, and left/right shifts. -/
theorem zeros_domain_sound (x y z z1 z2 m : Word) (n : Nat) :
    ((x &&& z1 = 0) → (x &&& z2 = 0) → x &&& (z1 ||| z2) = 0) ∧
    ((x &&& z1 = 0) → (y &&& z2 = 0) → (x &&& y) &&& (z1 ||| z2) = 0) ∧
    ((x &&& z1 = 0 ∨ x &&& z2 = 0) → x &&& (z1 &&& z2) = 0) ∧
    ((x &&& z = 0) → (x &&& m = 0) → x &&& (z ||| m) = 0) ∧
    ((x &&& z = 0) → n < 64 → (x <<< n) &&& ((z <<< n) ||| ((1#64 <<< n) - 1#64)) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2; ext i; simp [BitVec.getElem_and, BitVec.getElem_or] at h1 h2 ⊢; have := congrArg (·[i]) h1; have := congrArg (·[i]) h2; simp at *; tauto
  · intro h1 h2; ext i; have := congrArg (·[i]) h1; have := congrArg (·[i]) h2; simp at *; tauto
  · intro h; ext i; rcases h with h1 | h2
    · have := congrArg (·[i]) h1; simp at *; cases hx : x[i] <;> simp_all
    · have := congrArg (·[i]) h2; simp at *; cases hx : x[i] <;> simp_all
  · intro h1 h2; ext i; have := congrArg (·[i]) h1; have := congrArg (·[i]) h2; simp at *; tauto
  · intro hz hn
    have hpow_lt : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) hn
    have hmask_nat : (((1#64 <<< n) - 1#64 : Word).toNat) = 2 ^ n - 1 := by
      have hshift : (1#64 <<< n : Word).toNat = 2 ^ n := by
        rw [BitVec.toNat_shiftLeft, show (1#64 : Word).toNat = 1 by decide, Nat.shiftLeft_eq,
          Nat.one_mul]
        exact Nat.mod_eq_of_lt hpow_lt
      rw [BitVec.toNat_sub, hshift, show (1#64 : Word).toNat = 1 by decide]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
      have hlt : 2 ^ n - 1 < 2 ^ 64 := by omega
      have heq : 2 ^ 64 - 1 + 2 ^ n = 2 ^ 64 + (2 ^ n - 1) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
    ext i
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft]
    by_cases hi : (i : Nat) < n
    · simp [hi]
    · have hge : ¬ (i : Nat) < n := hi
      have hmask_bit : (((1#64 <<< n) - 1#64 : Word)[i]) = false := by
        rw [BitVec.getElem_eq_testBit_toNat, hmask_nat, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt
            (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos n) (by decide))
              (Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl
      have hz_bit := congrArg (·[(i : Nat) - n]'(by omega)) hz
      simp only [BitVec.getElem_and] at hz_bit
      simp [hge, hmask_bit, hz_bit]

/-- Positive and negative controls: dialect differences, boundary overflow,
divisor zero, Law 1 & Law 2 specialization, power-of-two exactness (signed and
natural), and the raw machine traps that unguarded code hits. -/
theorem controls :
    -- Positive: truncated vs floored vs exact on signed inputs
    lowered .truncQuot (-7) (classify 4) = .value (-1) ∧
    lowered .floorQuot (-7) (classify 4) = .value (-2) ∧
    lowered .exactQuot (-7) (classify 4) = .elsewhere ∧
    lowered .exactQuot (-8) (classify 4) = .value (-2) ∧
    lowered .truncRem (-7) (classify 4) = .value (-3) ∧
    lowered .floorRem (-7) (classify 4) = .value 1 ∧
    lowered .floorRem 7 (classify (-4)) = .value (-1) ∧
    lowered .floorRem (-7) (classify (-4)) = .value (-3) ∧
    -- Positive: signed minimum boundary and divisor zero
    lowered .truncQuot minimum (.divWord (-1)) = .overflow ∧
    lowered .exactQuot minimum (.divWord (-1)) = .overflow ∧
    lowered .floorQuot minimum (.divWord (-1)) = .overflow ∧
    lowered .truncRem minimum (.divWord (-1)) = .value 0 ∧
    lowered .floorRem minimum (.divWord (-1)) = .value 0 ∧
    lowered .floorRem (BitVec.intMax 64) (.divWord minimum) = .value (-1) ∧
    lowered .truncQuot 17 (.divWord 0) = .elsewhere ∧
    lowered .floorRem 17 (.divWord 0) = .elsewhere ∧
    -- Positive & negative: Law 1, Law 2, and power-of-two selection boundaries
    loweredKnown minimum (.divWord (-1)) = .overflow ∧
    loweredKnown (-8) (classify 4) = .value (-2) ∧
    loweredKnown (-7) (classify 2) ≠ spec .exactQuot (-7) 2 ∧
    lowered .floorRem (-7) (classify 4) ≠ lowered .truncRem (-7) (classify 4) ∧
    (divide (-6) 2).1 = (-6 : Word).sshiftRight 1 ∧
    (divide minimum 2).1 = minimum.sshiftRight 1 ∧
    (divide (-6) (-2)).1 = -((-6 : Word).sshiftRight 1) ∧
    (divide minimum minimum).1 = -(minimum.sshiftRight 63) ∧
    (divide 15 (-4)).2 = (15#64 &&& 3#64) ∧
    (divide (-7) 2).1 ≠ (-7 : Word).sshiftRight 1 ∧
    (divide (-7) 4).2 ≠ ((-7 : Word) &&& 3#64) ∧
    -- Negative: unguarded machine division wraps instead of overflowing or deferring
    divide minimum (-1) = (minimum, 0) ∧
    divide 17 0 = (-1, 17) ∧
    (divide (-7) 2).2 ≠ (1 : Word) := by
  decide +kernel

end Mettapedia.Machines.TIsa.EquationCompiler.Division
