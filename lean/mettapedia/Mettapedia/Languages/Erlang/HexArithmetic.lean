module

public import Mathlib

/-!
# Radix-16 digit-vector arithmetic

Integers in this presentation of Core Erlang are computed over little-endian radix-16 digit
vectors. A natural number `n` is represented by `Nat.digits 16 n`: least significant digit first,
every digit below 16, no trailing zero, and `0` represented by `[]`. An integer is represented in
sign–magnitude form by `enc`, the pair of its sign bit and the digits of its absolute value, so
zero is always `(false, [])`.

The functions `addD`, `cmpD`, `trimCons`, `subD`, `shiftD`, `mulCountD` and `mulD` compute on digit
vectors with one equation per rewrite rule. This file proves that on canonical inputs they compute
natural-number addition with a carry, comparison, subtraction with a borrow, multiplication by 16,
multiplication by a count and multiplication. It also records the facts used by division by
repeated subtraction and by long division one digit at a time, the sign–magnitude laws for
integer addition, multiplication, truncated division, remainder, negation and order, and the
nibble encoding of strings, whose lexicographic order is the order of strings.

Canonical inputs matter: the controls at the end show non-canonical or out-of-range inputs for
which the laws fail.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang.Hex

/-! ## Digit vectors and the digit functions -/

/-- Little-endian radix-16 digit vectors. -/
abbrev Digits := List Nat

/-- Split a number into a radix-16 digit and a carry: `(n % 16, n / 16)`. -/
def split16 (n : Nat) : Nat × Nat := (n % 16, n / 16)

/-- Add two digits and a carry; returns `(digit, carry)`. -/
def digitAdd (x y c : Nat) : Nat × Nat := split16 (x + y + c)

/-- Subtract digit `y` from digit `x` with keep flag `k`: `k = 1` means no borrow is pending.
Returns `(digit, new keep flag)`. -/
def digitSub (x y k : Nat) : Nat × Nat := split16 (x + 15 + k - y)

/-- Addition of digit vectors with an incoming carry. -/
def addD : Digits → Digits → Nat → Digits
  | [], [], 0 => []
  | [], [], _ + 1 => [1]
  | x :: xs, [], c => (digitAdd x 0 c).1 :: addD xs [] (digitAdd x 0 c).2
  | [], y :: ys, c => (digitAdd 0 y c).1 :: addD [] ys (digitAdd 0 y c).2
  | x :: xs, y :: ys, c => (digitAdd x y c).1 :: addD xs ys (digitAdd x y c).2

/-- Comparison of digit vectors: the most significant difference decides. -/
def cmpD : Digits → Digits → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => match cmpD xs ys with
    | .eq => compare x y
    | o => o

/-- Prepend a digit, dropping a zero that would become a trailing zero. -/
def trimCons (d : Nat) : Digits → Digits
  | [] => if d = 0 then [] else [d]
  | e :: es => d :: e :: es

/-- Subtraction of digit vectors with keep flag `k` (`k = 1`: no borrow pending). -/
def subD : Digits → Digits → Nat → Digits
  | [], [], _ => []
  | [], _ :: _, _ => []
  | x :: xs, [], k => trimCons (digitSub x 0 k).1 (subD xs [] (digitSub x 0 k).2)
  | x :: xs, y :: ys, k => trimCons (digitSub x y k).1 (subD xs ys (digitSub x y k).2)

/-- Multiplication by 16. -/
def shiftD : Digits → Digits
  | [] => []
  | d :: ds => 0 :: d :: ds

/-- Multiplication by a count, by repeated addition. -/
def mulCountD (xs : Digits) : Nat → Digits
  | 0 => []
  | n + 1 => addD xs (mulCountD xs n) 0

/-- Multiplication of digit vectors, one digit of the second factor at a time. -/
def mulD (xs : Digits) : Digits → Digits
  | [] => []
  | y :: ys => addD (mulCountD xs y) (shiftD (mulD xs ys)) 0

/-! ## Canonical digits -/

theorem digits_of_pos {n : ℕ} (hn : 0 < n) :
    Nat.digits 16 n = n % 16 :: Nat.digits 16 (n / 16) :=
  Nat.digits_def' (by norm_num) hn

theorem digits_headD (n : ℕ) : (Nat.digits 16 n).headD 0 = n % 16 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [digits_of_pos hn]; rfl

theorem digits_tail (n : ℕ) : (Nat.digits 16 n).tail = Nat.digits 16 (n / 16) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [digits_of_pos hn]; rfl

/-- Two orders agree when they agree on `<` and `=`. -/
theorem compare_eq_compare_of_iff {α β : Type*} [LinearOrder α] [LinearOrder β] {a b : α}
    {c d : β} (hlt : a < b ↔ c < d) (heq : a = b ↔ c = d) : compare a b = compare c d := by
  rcases lt_trichotomy c d with h | h | h
  · rw [compare_lt_iff_lt.2 (hlt.2 h), compare_lt_iff_lt.2 h]
  · rw [compare_eq_iff_eq.2 (heq.2 h), compare_eq_iff_eq.2 h]
  · rw [compare_gt_iff_gt.2 h, compare_gt_iff_gt.2]
    exact lt_of_le_of_ne (not_lt.1 fun h' => lt_asymm h (hlt.1 h'))
      fun e => (ne_of_gt h) (heq.1 e.symm)

/-- Comparison of natural numbers splits at the lowest radix-16 digit. -/
theorem compare_hex (a b : ℕ) :
    compare a b = (compare (a / 16) (b / 16)).then (compare (a % 16) (b % 16)) := by
  rcases lt_trichotomy (a / 16) (b / 16) with h | h | h
  · rw [compare_lt_iff_lt.2 h, compare_lt_iff_lt.2 (by omega)]; rfl
  · rw [compare_eq_iff_eq.2 h, Ordering.eq_then]
    exact compare_eq_compare_of_iff (by omega) (by omega)
  · rw [compare_gt_iff_gt.2 h, compare_gt_iff_gt.2 (by omega)]; rfl

/-! ## Addition -/

theorem addD_of_ne_nil (xs ys : Digits) (c : ℕ) (h : xs ≠ [] ∨ ys ≠ []) :
    addD xs ys c = (xs.headD 0 + ys.headD 0 + c) % 16 ::
      addD xs.tail ys.tail ((xs.headD 0 + ys.headD 0 + c) / 16) := by
  rcases xs with _ | ⟨x, xs⟩ <;> rcases ys with _ | ⟨y, ys⟩
  · simp at h
  all_goals simp [addD, digitAdd, split16]

theorem addD_digits (a b c : ℕ) (hc : c ≤ 1) :
    addD (Nat.digits 16 a) (Nat.digits 16 b) c = Nat.digits 16 (a + b + c) := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b c with
  | _ n ih =>
  subst hn
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    interval_cases c <;> simp [addD]
  · have hne : Nat.digits 16 a ≠ [] ∨ Nat.digits 16 b ≠ [] := by
      simp only [ne_eq, Nat.digits_eq_nil_iff_eq_zero]; omega
    rw [addD_of_ne_nil _ _ _ hne, digits_headD, digits_headD, digits_tail, digits_tail,
      ih (a / 16 + b / 16) (by omega) (a / 16) (b / 16) _ (by omega) rfl,
      digits_of_pos (by omega : 0 < a + b + c)]
    congr 1
    · omega
    · congr 1; omega

/-! ## Comparison -/

theorem cmpD_cons_cons (x y : ℕ) (xs ys : Digits) :
    cmpD (x :: xs) (y :: ys) = (cmpD xs ys).then (compare x y) := by
  simp only [cmpD]
  cases cmpD xs ys <;> rfl

theorem cmpD_digits (a b : ℕ) : cmpD (Nat.digits 16 a) (Nat.digits 16 b) = compare a b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
  rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [cmpD]
  · rw [digits_of_pos hb, Nat.digits_zero, compare_lt_iff_lt.2 hb]; rfl
  · rw [digits_of_pos ha, Nat.digits_zero, compare_gt_iff_gt.2 ha]; rfl
  · rw [digits_of_pos ha, digits_of_pos hb, cmpD_cons_cons,
      ih _ (Nat.div_lt_self ha (by norm_num)), compare_hex a b]

/-! ## Subtraction -/

theorem trimCons_digits (d n : ℕ) (hd : d < 16) :
    trimCons d (Nat.digits 16 n) = Nat.digits 16 (d + 16 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp [trimCons]
    · simp [trimCons, hd0.ne', Nat.digits_of_lt 16 d hd0.ne' hd]
  · rw [digits_of_pos hn, trimCons, ← digits_of_pos hn,
      Nat.digits_add 16 (by norm_num) d n hd (Or.inr hn.ne')]

theorem subD_cons (x : ℕ) (xs ys : Digits) (k : ℕ) :
    subD (x :: xs) ys k = trimCons ((x + 15 + k - ys.headD 0) % 16)
      (subD xs ys.tail ((x + 15 + k - ys.headD 0) / 16)) := by
  cases ys <;> rfl

/-- Subtraction with a keep flag: `k = 1` means no borrow is pending, `k = 0` that one is. -/
theorem subD_digits_keep (a b k : ℕ) (hk : k ≤ 1) (h : b + 1 ≤ a + k) :
    subD (Nat.digits 16 a) (Nat.digits 16 b) k = Nat.digits 16 (a + k - 1 - b) := by
  induction a using Nat.strong_induction_on generalizing b k with
  | _ a ih =>
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain rfl : b = 0 := by omega
    obtain rfl : k = 1 := by omega
    simp [subD]
  · rw [digits_of_pos ha, subD_cons, digits_headD, digits_tail,
      ih (a / 16) (Nat.div_lt_self ha (by norm_num)) (b / 16) _ (by omega) (by omega),
      trimCons_digits _ _ (Nat.mod_lt _ (by norm_num))]
    congr 1
    omega

theorem subD_digits (a b : ℕ) (h : b ≤ a) :
    subD (Nat.digits 16 a) (Nat.digits 16 b) 1 = Nat.digits 16 (a - b) := by
  simpa using subD_digits_keep a b 1 le_rfl (by omega)

/-! ## Multiplication -/

theorem shiftD_digits (n : ℕ) : shiftD (Nat.digits 16 n) = Nat.digits 16 (16 * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [shiftD]
  · rw [digits_of_pos hn, shiftD, ← digits_of_pos hn]
    simpa using (Nat.digits_add 16 (by norm_num) 0 n (by norm_num) (Or.inr hn.ne')).symm

theorem mulCountD_digits (a n : ℕ) : mulCountD (Nat.digits 16 a) n = Nat.digits 16 (a * n) := by
  induction n with
  | zero => simp [mulCountD]
  | succ n ih =>
    rw [mulCountD, ih, addD_digits _ _ _ (Nat.zero_le 1)]
    congr 1
    ring

theorem mulD_digits (a b : ℕ) :
    mulD (Nat.digits 16 a) (Nat.digits 16 b) = Nat.digits 16 (a * b) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [mulD]
  · rw [digits_of_pos hb, mulD, ih _ (Nat.div_lt_self hb (by norm_num)), mulCountD_digits,
      shiftD_digits, addD_digits _ _ _ (Nat.zero_le 1)]
    congr 1
    conv_rhs => rw [← Nat.mod_add_div b 16]
    ring

/-! ## Division -/

theorem div_mod_of_lt {r w : ℕ} (h : r < w) : r / w = 0 ∧ r % w = r :=
  ⟨Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h⟩

theorem div_mod_of_le {r w : ℕ} (hw : 0 < w) (h : w ≤ r) :
    r / w = (r - w) / w + 1 ∧ r % w = (r - w) % w :=
  ⟨Nat.div_eq_sub_div hw h, Nat.mod_eq_sub_mod h⟩

/-- Division by repeated subtraction: `SubDiv w r q m` holds when subtracting `w` from `r` while
the remainder is at least `w` takes `q` steps and leaves `m`. -/
inductive SubDiv (w : ℕ) : ℕ → ℕ → ℕ → Prop
  | done {r : ℕ} : r < w → SubDiv w r 0 r
  | step {r q m : ℕ} : w ≤ r → SubDiv w (r - w) q m → SubDiv w r (q + 1) m

theorem subDiv_iff {w : ℕ} (hw : 0 < w) {r q m : ℕ} :
    SubDiv w r q m ↔ q = r / w ∧ m = r % w := by
  constructor
  · intro h
    induction h with
    | done h => exact ⟨(div_mod_of_lt h).1.symm, (div_mod_of_lt h).2.symm⟩
    | step h _ ih =>
      obtain ⟨rfl, rfl⟩ := ih
      exact ⟨(div_mod_of_le hw h).1.symm, (div_mod_of_le hw h).2.symm⟩
  · rintro ⟨rfl, rfl⟩
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    rcases lt_or_ge r w with h | h
    · rw [(div_mod_of_lt h).1, (div_mod_of_lt h).2]
      exact .done h
    · rw [(div_mod_of_le hw h).1, (div_mod_of_le hw h).2]
      exact .step h (ih _ (by omega))

/-- One digit of long division: with `n = x + 16 * m`, the quotient and remainder of `n` by `w`
come from those of `m` and one digit-sized division. -/
theorem div_digit_step {x m w : ℕ} (hx : x < 16) (hw : 0 < w) :
    (x + 16 * m) / w = (x + 16 * (m % w)) / w + 16 * (m / w) ∧
      (x + 16 * m) % w = (x + 16 * (m % w)) % w ∧
      (x + 16 * (m % w)) / w < 16 := by
  have e : x + 16 * m = (x + 16 * (m % w)) + w * (16 * (m / w)) := by
    conv_lhs => rw [← Nat.mod_add_div m w]
    ring
  have hm := Nat.mod_lt m hw
  refine ⟨?_, ?_, ?_⟩
  · rw [e, Nat.add_mul_div_left _ _ hw]
  · rw [e, Nat.add_mul_mod_self_left]
  · rw [Nat.div_lt_iff_lt_mul hw]
    nlinarith

/-! ## Integers in sign–magnitude form -/

/-- Sign–magnitude encoding of an integer: the sign bit and the digits of the absolute value. -/
def enc (i : ℤ) : Bool × Digits := (decide (i < 0), Nat.digits 16 i.natAbs)

/-- Decoding of a sign–magnitude pair. -/
def dec (p : Bool × Digits) : ℤ :=
  if p.1 then -((Nat.ofDigits 16 p.2 : ℕ) : ℤ) else ((Nat.ofDigits 16 p.2 : ℕ) : ℤ)

theorem dec_enc (i : ℤ) : dec (enc i) = i := by
  simp only [dec, enc, Nat.ofDigits_digits]
  split_ifs with h <;> simp at h <;> omega

theorem enc_injective : Function.Injective enc :=
  Function.LeftInverse.injective dec_enc

theorem enc_zero : enc 0 = (false, []) := by simp [enc]

/-- There is no negative zero: a negative sign comes with a nonempty magnitude. -/
theorem enc_snd_ne_nil_of_fst (i : ℤ) (h : (enc i).1 = true) : (enc i).2 ≠ [] := by
  simp only [enc, decide_eq_true_eq] at h
  simp only [enc, ne_eq, Nat.digits_eq_nil_iff_eq_zero]
  omega

namespace SignMag

theorem add_nonneg_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a + b ∧ (a + b).natAbs = a.natAbs + b.natAbs := by
  omega

theorem add_neg_neg {a b : ℤ} (ha : a < 0) (hb : b < 0) :
    a + b < 0 ∧ (a + b).natAbs = a.natAbs + b.natAbs := by
  omega

/-- `0 ≤ a`, `b < 0`, and `a` has the larger magnitude: the sum is nonnegative. -/
theorem add_nonneg_neg_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : b < 0)
    (h : b.natAbs < a.natAbs) : 0 ≤ a + b ∧ (a + b).natAbs = a.natAbs - b.natAbs := by
  omega

/-- `0 ≤ a`, `b < 0`, and `b` has the larger magnitude: the sum is negative. -/
theorem add_nonneg_neg_neg {a b : ℤ} (ha : 0 ≤ a) (hb : b < 0)
    (h : a.natAbs < b.natAbs) : a + b < 0 ∧ (a + b).natAbs = b.natAbs - a.natAbs := by
  omega

/-- `0 ≤ a`, `b < 0`, equal magnitudes: the sum is zero. -/
theorem add_nonneg_neg_zero {a b : ℤ} (ha : 0 ≤ a) (hb : b < 0)
    (h : a.natAbs = b.natAbs) : a + b = 0 := by
  omega

/-- `a < 0`, `0 ≤ b`, and `b` has the larger magnitude: the sum is nonnegative. -/
theorem add_neg_nonneg_nonneg {a b : ℤ} (ha : a < 0) (hb : 0 ≤ b)
    (h : a.natAbs < b.natAbs) : 0 ≤ a + b ∧ (a + b).natAbs = b.natAbs - a.natAbs := by
  omega

/-- `a < 0`, `0 ≤ b`, and `a` has the larger magnitude: the sum is negative. -/
theorem add_neg_nonneg_neg {a b : ℤ} (ha : a < 0) (hb : 0 ≤ b)
    (h : b.natAbs < a.natAbs) : a + b < 0 ∧ (a + b).natAbs = a.natAbs - b.natAbs := by
  omega

/-- `a < 0`, `0 ≤ b`, equal magnitudes: the sum is zero. -/
theorem add_neg_nonneg_zero {a b : ℤ} (ha : a < 0) (hb : 0 ≤ b)
    (h : a.natAbs = b.natAbs) : a + b = 0 := by
  omega

theorem mul_natAbs (a b : ℤ) : (a * b).natAbs = a.natAbs * b.natAbs :=
  Int.natAbs_mul a b

theorem mul_sign (a b : ℤ) :
    a * b < 0 ↔ decide (a < 0) ≠ decide (b < 0) ∧ a ≠ 0 ∧ b ≠ 0 := by
  rw [mul_neg_iff]
  simp only [ne_eq, decide_eq_decide]
  omega

theorem tdiv_natAbs (a b : ℤ) : (Int.tdiv a b).natAbs = a.natAbs / b.natAbs :=
  Int.natAbs_tdiv a b

theorem tmod_natAbs (a b : ℤ) : (Int.tmod a b).natAbs = a.natAbs % b.natAbs :=
  Int.natAbs_tmod a b

/-- The sign of a truncated quotient; this holds for `b = 0` as well. -/
theorem tdiv_sign (a b : ℤ) :
    Int.tdiv a b < 0 ↔ decide (a < 0) ≠ decide (b < 0) ∧ a.natAbs / b.natAbs ≠ 0 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a <;>
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg b <;>
    simp only [Int.tdiv_neg, Int.neg_tdiv, neg_neg, ← Int.ofNat_tdiv, Int.natAbs_neg,
      Int.natAbs_natCast, ne_eq, decide_eq_decide] <;>
    have h0 : m = 0 ∨ n = 0 → m / n = 0 := by rintro (rfl | rfl) <;> simp
  all_goals generalize m / n = q at h0 ⊢; omega

/-- The sign of a truncated remainder follows the dividend; this holds for `b = 0` as well. -/
theorem tmod_sign (a b : ℤ) :
    Int.tmod a b < 0 ↔ a < 0 ∧ a.natAbs % b.natAbs ≠ 0 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a <;>
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg b <;>
    simp only [Int.tmod_neg, Int.neg_tmod, ← Int.ofNat_tmod, Int.natAbs_neg,
      Int.natAbs_natCast] <;>
    have h0 : m = 0 → m % n = 0 := by rintro rfl; simp
  all_goals generalize m % n = q at h0 ⊢; omega

theorem neg_natAbs (a : ℤ) : (-a).natAbs = a.natAbs := Int.natAbs_neg a

theorem neg_sign (a : ℤ) : -a < 0 ↔ 0 < a := neg_lt_zero

theorem compare_nonneg_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    compare a b = compare a.natAbs b.natAbs :=
  compare_eq_compare_of_iff (by omega) (by omega)

theorem compare_neg_neg {a b : ℤ} (ha : a < 0) (hb : b < 0) :
    compare a b = compare b.natAbs a.natAbs :=
  compare_eq_compare_of_iff (by omega) (by omega)

theorem compare_nonneg_neg {a b : ℤ} (ha : 0 ≤ a) (hb : b < 0) : compare a b = .gt :=
  compare_gt_iff_gt.2 (by omega)

theorem compare_neg_nonneg {a b : ℤ} (ha : a < 0) (hb : 0 ≤ b) : compare a b = .lt :=
  compare_lt_iff_lt.2 (by omega)

end SignMag

/-! ## Strings as nibble vectors -/

/-- Lexicographic comparison of digit vectors: the first difference decides. -/
def lexD : Digits → Digits → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => match compare x y with
    | .eq => lexD xs ys
    | o => o

/-- The nibbles of a byte, high nibble first. -/
def byteNibbles (b : UInt8) : Digits := [b.toNat / 16, b.toNat % 16]

/-- A string as the nibbles of its UTF-8 bytes, high nibble first in each byte. -/
def nibbles (s : String) : Digits := s.toUTF8.toList.flatMap byteNibbles

theorem lexD_cons_cons (x y : ℕ) (xs ys : Digits) :
    lexD (x :: xs) (y :: ys) = (compare x y).then (lexD xs ys) := by
  simp only [lexD]
  cases compare x y <;> rfl

theorem lexD_eq_eq_iff (xs ys : Digits) : lexD xs ys = .eq ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [lexD]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lexD]
    | cons y ys =>
      rw [lexD_cons_cons, Ordering.then_eq_eq, compare_eq_iff_eq, ih, List.cons.injEq]

theorem byteArray_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  have key : ∀ i r, i ≤ bs.size →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro i r hi
    induction hk : bs.size - i generalizing i r with
    | zero =>
      have hlt : ¬ i < bs.size := by omega
      have hdrop : bs.data.toList.drop i = [] :=
        List.drop_eq_nil_iff.2 (by simp only [Array.length_toList, ByteArray.size_data]; omega)
      rw [ByteArray.toList.loop]
      simp [hlt, hdrop]
    | succ k ih =>
      have hlt : i < bs.size := by omega
      have hi' : i < bs.data.toList.length := by
        simp only [Array.length_toList, ByteArray.size_data]; omega
      rw [ByteArray.toList.loop, ih (i + 1) _ (by omega) (by omega),
        List.drop_eq_getElem_cons hi']
      have hget : bs.get! i = bs.data.toList[i] := by
        rcases bs with ⟨data⟩
        simp only [ByteArray.get!, Array.getElem_toList]
        exact getElem!_pos data i hlt
      simp [hlt, hget]
  unfold ByteArray.toList
  simpa using key 0 [] (Nat.zero_le _)

theorem compare_uint8 (x y : UInt8) : compare x y = compare x.toNat y.toNat := by
  show compareOfLessAndEq x y = compareOfLessAndEq x.toNat y.toNat
  simp only [compareOfLessAndEq, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj]

theorem compare_bytes (l₁ l₂ : List UInt8) :
    compare l₁ l₂ = lexD (l₁.flatMap byteNibbles) (l₂.flatMap byteNibbles) := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> rfl
  | cons x xs ih =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      simp only [List.flatMap_cons, byteNibbles, List.cons_append, List.nil_append,
        lexD_cons_cons, List.compare_cons_cons, ← ih, compare_uint8, compare_hex x.toNat,
        Ordering.then_assoc]

theorem compare_eq_lexD (s t : String) : compare s t = lexD (nibbles s) (nibbles t) := by
  rw [nibbles, nibbles, String.toUTF8_eq_toByteArray, String.toUTF8_eq_toByteArray,
    byteArray_toList, byteArray_toList, ← compare_bytes, ← Array.compare_eq_compare_toList]
  rfl

theorem nibbles_eq_iff (s t : String) : nibbles s = nibbles t ↔ s = t := by
  rw [← lexD_eq_eq_iff, ← compare_eq_lexD, Std.compare_eq_iff_eq]

theorem nibbles_lt_16 (s : String) : ∀ d ∈ nibbles s, d < 16 := by
  simp only [nibbles, byteNibbles, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  rintro d ⟨b, -, rfl | rfl⟩
  · have := b.toNat_lt; omega
  · omega

/-! ## Controls -/

example : addD [15] [1] 0 = [0, 1] := by simp [addD, digitAdd, split16]
example : subD [0, 1] [1] 1 = [15] := by decide
example : subD [1] [1] 1 = [] := by decide
example : mulD [2] [8] = [0, 1] := by simp [mulD, mulCountD, addD, digitAdd, split16, shiftD]
example : mulCountD [15] 2 = [14, 1] := by simp [mulCountD, addD, digitAdd, split16]
example : shiftD [1] = [0, 1] := rfl
example : trimCons 0 [] = [] := rfl
example : cmpD [1, 2] [3] = .gt := by decide
example : lexD [6, 1] [6, 2] = .lt := by decide
example : nibbles "a" = [6, 1] := by decide +kernel
example : nibbles "é" = [12, 3, 10, 9] := by decide +kernel
example : compare "ab" "b" = .lt := by decide
example : lexD (nibbles "ab") (nibbles "b") = .lt := by rw [← compare_eq_lexD]; decide

/-- A non-canonical zero `[0]` breaks the comparison law. -/
example : cmpD [0] [] ≠ compare 0 0 := by decide

/-- A carry of 2 is out of range: `addD [] [] 2` is not the digits of 2. -/
example : addD [] [] 2 ≠ Nat.digits 16 (0 + 0 + 2) := by simp [addD]

/-- A non-canonical zero `[0]` makes `addD` return a non-canonical result. -/
example : addD [0] [] 0 ≠ Nat.digits 16 (0 + 0 + 0) := by simp [addD, digitAdd, split16]

/-- `lexD` reads most significant first, `cmpD` least significant first: they disagree. -/
example : lexD [1, 2] [3] = .lt ∧ cmpD [1, 2] [3] = .gt := by decide

/-- Subtracting a larger number does not give the truncated difference. -/
example : subD [1] [2] 1 ≠ Nat.digits 16 (1 - 2) := by decide

end Mettapedia.Languages.Erlang.Hex

#print axioms Mettapedia.Languages.Erlang.Hex.addD_digits
#print axioms Mettapedia.Languages.Erlang.Hex.cmpD_digits
#print axioms Mettapedia.Languages.Erlang.Hex.trimCons_digits
#print axioms Mettapedia.Languages.Erlang.Hex.subD_digits
#print axioms Mettapedia.Languages.Erlang.Hex.shiftD_digits
#print axioms Mettapedia.Languages.Erlang.Hex.mulCountD_digits
#print axioms Mettapedia.Languages.Erlang.Hex.mulD_digits
#print axioms Mettapedia.Languages.Erlang.Hex.subDiv_iff
#print axioms Mettapedia.Languages.Erlang.Hex.div_digit_step
#print axioms Mettapedia.Languages.Erlang.Hex.dec_enc
#print axioms Mettapedia.Languages.Erlang.Hex.enc_injective
#print axioms Mettapedia.Languages.Erlang.Hex.SignMag.add_nonneg_neg_neg
#print axioms Mettapedia.Languages.Erlang.Hex.SignMag.mul_sign
#print axioms Mettapedia.Languages.Erlang.Hex.SignMag.tdiv_sign
#print axioms Mettapedia.Languages.Erlang.Hex.SignMag.tmod_sign
#print axioms Mettapedia.Languages.Erlang.Hex.SignMag.compare_neg_neg
#print axioms Mettapedia.Languages.Erlang.Hex.compare_eq_lexD
#print axioms Mettapedia.Languages.Erlang.Hex.nibbles_eq_iff
#print axioms Mettapedia.Languages.Erlang.Hex.lexD_eq_eq_iff
