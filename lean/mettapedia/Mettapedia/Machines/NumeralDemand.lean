module

public import Mathlib.Data.Nat.Size

/-!
# Resource checks before computing a numeral

A literal occupies an integral number of words, with at least one
word even at zero. A requested result has a bound in bytes. These
are different sizes: an operation may budget the significant bits
without budgeting the padding of the final word.

The count and output bounds are independent. In particular shifting
zero needs no count, while the power instruction takes a count even
on zero and one. The guards use division and subtraction, so they
never form the large candidate product or sum to decide a check.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.NumeralDemand

/-- Bytes in a word, largest representable count and bytes allowed. -/
structure Policy where
  word : Nat
  positive : 0 < word
  count : Nat
  budget : Nat

def words (w bits : Nat) : Nat := (bits - 1) / (8 * w) + 1

/-- Even the representation of zero has a first word. -/
theorem words_le {w bits k : Nat} (hw : 0 < w) :
    words w bits ≤ k ↔ 0 < k ∧ bits ≤ k * (8 * w) := by
  have pos : 0 < 8 * w := Nat.mul_pos (by decide) hw
  change (bits - 1) / (8 * w) < k ↔ _
  rw [Nat.div_lt_iff_lt_mul pos]
  constructor
  · intro h
    refine ⟨?_, by omega⟩
    cases k with
    | zero => simp at h
    | succ k => exact Nat.succ_pos k
  · rintro ⟨kpos, fits⟩
    have := Nat.mul_pos kpos pos
    omega

def bytes (p : Policy) (x : Nat) : Nat := words p.word x.size * p.word

theorem word_aligned {p : Policy} {x k : Nat} :
    bytes p x ≤ k * p.word ↔ 0 < k ∧ x < 2 ^ (k * (8 * p.word)) := by
  unfold bytes
  rw [Nat.mul_le_mul_right_iff p.positive, words_le p.positive, Nat.size_le]

theorem payload (p : Policy) (x : Nat) : x.size ≤ 8 * bytes p x := by
  have h := ((words_le (bits := x.size) p.positive).mp (Nat.le_refl _)).2
  simpa only [bytes, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

/-- A fixed size of input, independent of the requested count. -/
inductive Operation where
  | power | shift
  deriving DecidableEq

def Operation.value (op : Operation) (x n : Nat) : Nat :=
  match op with
  | .power => x ^ n
  | .shift => x <<< n

/-- A count stop and a size stop both leave the result undetermined. -/
inductive Stop where
  | count | size
  deriving DecidableEq, Repr

def guard (p : Policy) (op : Operation) (x n : Nat) : Option Stop :=
  if op = .shift ∧ x = 0 then none
  else if p.count < n then some .count
  else match op with
    | .power =>
      if n = 0 ∨ x ≤ 1 then none
      else if bytes p x ≤ p.budget / n then none else some .size
    | .shift =>
      let extra := n / 8 + 1
      if extra ≤ p.budget ∧ bytes p x ≤ p.budget - extra then none else some .size

/-- The arithmetic specification uses unbounded products and sums. -/
def Allowed (p : Policy) (op : Operation) (x n : Nat) : Prop :=
  match op with
  | .power => n ≤ p.count ∧ (n = 0 ∨ x ≤ 1 ∨ bytes p x * n ≤ p.budget)
  | .shift => x = 0 ∨ n ≤ p.count ∧ bytes p x + (n / 8 + 1) ≤ p.budget

variable {p q : Policy} {op : Operation} {x n : Nat}

theorem passes : guard p op x n = none ↔ Allowed p op x n := by
  cases op with
  | power =>
    simp only [guard, Allowed, reduceCtorEq, false_and, ite_false]
    by_cases large : p.count < n
    · simp [large, Nat.not_le.mpr large]
    by_cases z : n = 0
    · simp [z]
    rw [ite_eq_right large]
    by_cases small : x ≤ 1
    · simp [Nat.le_of_not_gt large, small]
    simp [Nat.le_of_not_gt large, small, z, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero z)]
  | shift =>
    simp only [guard, Allowed, true_and]
    split
    · simp_all
    split
    · simp_all; omega
    split <;> simp_all <;> omega

theorem count_stop : guard p op x n = some .count ↔
    p.count < n ∧ (op = .power ∨ x ≠ 0) := by
  cases op <;> simp only [guard, reduceCtorEq, false_and, ite_false, true_and]
  all_goals
    repeat' split
    all_goals simp_all

theorem size_stop : guard p op x n = some .size ↔
    n ≤ p.count ∧ ¬ Allowed p op x n := by
  have hs := @passes p op x n
  have hc := @count_stop p op x n
  cases g : guard p op x n with
  | none => simp [hs.mp g]
  | some stop =>
    have bad : ¬ Allowed p op x n := by simp [← hs, g]
    have reads : op = .power ∨ x ≠ 0 := by
      cases op <;> simp_all [Allowed]
    cases stop <;> simp_all

theorem more (word : q.word = p.word) (count : p.count ≤ q.count)
    (budget : p.budget ≤ q.budget) (ok : guard p op x n = none) :
    guard q op x n = none := by
  rw [passes] at *
  cases op <;> simp only [Allowed, bytes, word] at * <;> omega

/-- The size check is an upper bound on the payload. Zero and one
need just one bit between them, independent of the budget. -/
theorem size_bound (ok : guard p op x n = none) :
    (op.value x n).size ≤ max 1 (8 * p.budget) := by
  have h := passes.mp ok
  have bits := payload p x
  cases op with
  | power =>
    change (x ^ n).size ≤ _
    rcases h.2 with rfl | small | space
    · simp only [Nat.pow_zero, Nat.size_one]; omega
    · have hsmall : x ^ n ≤ 1 := by
        simpa using Nat.pow_le_pow_left small n
      have := Nat.size_le_size hsmall
      simp only [Nat.size_one] at this
      omega
    by_cases zero : n = 0
    · simp only [zero, Nat.pow_zero, Nat.size_one]; omega
    have strict := Nat.pow_lt_pow_left (Nat.size_le.mp bits) zero
    rw [← Nat.pow_mul, Nat.mul_assoc] at strict
    exact Nat.le_trans (Nat.size_le.mpr strict)
      (Nat.le_trans (Nat.mul_le_mul_left 8 space) (Nat.le_max_right _ _))
  | shift =>
    change (x <<< n).size ≤ _
    by_cases zero : x = 0
    · simp [zero]
    rw [Nat.size_shiftLeft zero]
    have space := (Or.resolve_left h zero).2
    omega

/-- The only case where varying the second operand can never
change admission. This criterion applies even to count zero. -/
theorem skip_count_iff :
    (∀ a b, guard p op x a = guard p op x b) ↔ op = .shift ∧ x = 0 := by
  constructor
  · intro same
    have hs := same 0 (p.count + 1)
    have h := @count_stop p op x (p.count + 1)
    have h0 := @count_stop p op x 0
    cases op <;> simp_all
  · rintro ⟨rfl, rfl⟩
    simp [guard]

/-- Exact admission regions at a fixed base. These upper endpoints
are for the resource policy, not the mathematical operation. -/
theorem power_region (large : 1 < x) :
    guard p .power x n = none ↔
      n ≤ min p.count (p.budget / bytes p x) := by
  have pos : 0 < bytes p x := Nat.mul_pos (Nat.succ_pos _) p.positive
  rw [passes, Nat.le_min, Nat.le_div_iff_mul_le pos, Nat.mul_comm n]
  by_cases z : n = 0
  · simp [Allowed, z]
  simp [Allowed, z, Nat.not_le.mpr large]

theorem shift_region (nonzero : x ≠ 0) :
    guard p .shift x n = none ↔
      n ≤ p.count ∧ n < 8 * (p.budget - bytes p x) := by
  rw [passes]
  simp only [Allowed, nonzero, false_or]
  omega

/-- Count zero still needs room for a shift of a positive base.
The two tests at exactly sixteen bytes distinguish the power guard
from a test of the actual number of output bits. -/
theorem boundaries :
    let p : Policy := ⟨8, by decide, 4294967295, 16⟩
    guard p .shift 0 4294967296 = none ∧
    guard p .power 0 4294967296 = some .count ∧
    guard p .shift 3 63 = none ∧
    guard p .shift 3 64 = some .size ∧
    guard p .power 2 2 = none ∧ guard p .power 2 3 = some .size ∧
    (2^3 : Nat).size ≤ 8 * p.budget ∧
    guard { p with budget := 8 } .shift 1 0 = some .size := by
  decide

end Mettapedia.Machines.NumeralDemand
