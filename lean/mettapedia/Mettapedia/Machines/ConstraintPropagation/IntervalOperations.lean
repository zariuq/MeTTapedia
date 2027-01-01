module

public import Mettapedia.Machines.ConstraintPropagation.IntervalHulls
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# Operations on intervals

For `z = f x y` with `x` from `a` to `b` and `y` from `c` to `d` the least interval that contains
every `z` goes from the least to the greatest value at the four corners (`hull_image2`). What is
special to an operation is its table for infinite ends.

| operation | where | table | interval of `z` |
|---|---|---|---|
| `x * y` | everywhere | `times` | `product_hull` |
| `x div y`, rounded down | `1 ≤ y` | `floorDiv` | `floor_hull` |
| `x // y`, rounded to zero | `1 ≤ y` | `truncDiv` | `quotient_hull` |
| `x ^ y` | `0 ≤ x`, `0 ≤ y` | `power` | `power_hull` |
| `min x y`, `max x y` | everywhere | `⊓`, `⊔` | `min_hull`, `max_hull` |

All of them are exact: a number at an end is reached, and an infinite end means that the values go
on for ever. This is so for sets with gaps as well, if `a`, `b`, `c` and `d` are their ends
(`results_least`). Outside of the given place the corners can be wrong (`Examples.both_signs`,
`Examples.even_power`). Other signs are brought back to it by `sign_rules`, and a box with several
signs is divided (`division_parts`). For the powers of numbers of both signs the exponents are divided
into even and odd ones, which are sets with gaps (`Examples.even_exponents`). The interval around the
parts is `hull_union`, but it is better
to keep the parts, since there may be a gap between them. The remainder is not one-way, and has its
own rules (`remainder_iff`, `remainder_block`, `remainder_all`).

For `min`, `max` and `abs` the strongest propagator can be written down for sets with gaps
(`min_stays`, `max_stays`, `abs_stays`). For a product the corners are not the strongest one
(`Examples.product_gap`).

The arguments are narrowed by the same tables, because `x * y = z` gives `x` as a quotient of `z`
by `y`, and `x div y = z` puts `x` between two products (`product_left`, `floor_left`). The other
rules follow from one inequality each (`floor_iff`, `trunc_iff`, `power_sides`). None of them loses
a solution. The interval of results alone has the right law with both halves (`product_rests`,
`floor_rests`), and by `operation_rests` such rules for the arguments do not change this.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.IntervalOperations

open RestingPoints IntervalHulls Set

variable {a b c d l h : Bound}

/-! ## Product -/

/-- `0` stays `0` against an infinite end. -/
def bySign (n : ℤ) (positive negative : Bound) : Bound :=
  if 0 < n then positive else if n = 0 then num 0 else negative

/-- The product with infinite ends. -/
def times : Bound → Bound → Bound
  | num m, num n => num (m * n)
  | ⊤, num n => bySign n ⊤ ⊥
  | num n, ⊤ => bySign n ⊤ ⊥
  | ⊥, num n => bySign n ⊥ ⊤
  | num n, ⊥ => bySign n ⊥ ⊤
  | ⊤, ⊤ => ⊤
  | ⊥, ⊥ => ⊤
  | ⊤, ⊥ => ⊥
  | ⊥, ⊤ => ⊥

theorem times_comm (x y : Bound) : times x y = times y x := by
  induction x using Bound.cases <;> induction y using Bound.cases <;> simp [times, mul_comm]

theorem times_symm (y : Bound) : (times · y) = times y := funext fun x => times_comm x y

theorem times_rises {y : Bound} (nonneg : num 0 ≤ y) : Monotone (times · y) := by
  intro x x' le
  induction y using Bound.cases with
  | low => exact (bot_lt_num.not_ge nonneg).elim
  | number n =>
    have nonneg := num_le_num.mp nonneg
    induction x using Bound.cases <;> induction x' using Bound.cases <;>
      simp only [times, bySign, num_le_num] at le ⊢ <;>
      first
        | exact mul_le_mul_of_nonneg_right le nonneg
        | (split_ifs <;> first | omega | simp_all)
  | high =>
    induction x using Bound.cases <;> induction x' using Bound.cases <;>
      simp only [times, bySign, num_le_num] at le ⊢ <;>
      first
        | exact bot_le
        | exact le_top
        | exact le
        | (split_ifs <;> first | omega | simp_all)

theorem times_falls {y : Bound} (nonpos : y ≤ num 0) : Antitone (times · y) := by
  intro x x' le
  induction y using Bound.cases with
  | high => exact (num_lt_top.not_ge nonpos).elim
  | number n =>
    have nonpos := num_le_num.mp nonpos
    induction x using Bound.cases <;> induction x' using Bound.cases <;>
      simp only [times, bySign, num_le_num] at le ⊢ <;>
      first
        | exact mul_le_mul_of_nonpos_right le nonpos
        | (split_ifs <;> first | omega | simp_all)
  | low =>
    induction x using Bound.cases <;> induction x' using Bound.cases <;>
      simp only [times, bySign, num_le_num] at le ⊢ <;>
      first
        | exact bot_le
        | exact le_top
        | exact le
        | (split_ifs <;> first | omega | simp_all)

theorem times_oneWay (y : Bound) : OneWay (times · y) a b :=
  (le_total (num 0) y).imp (fun h => (times_rises h).monotoneOn _)
    fun h => (times_falls h).antitoneOn _

theorem times_near {I : Set ℤ} {p : Bound} (toward : Toward I p) (q : Bound) :
    Near (times · q) I p := by
  rcases toward with ⟨n, here, rfl⟩ | ⟨rfl, n, on⟩ | ⟨rfl, n, on⟩
  · exact near_of_eq here rfl
  · have large (N : ℤ) : max n (max N 1) ∈ I := on (mem_Ici.mpr (le_max_left _ _))
    have least (N : ℤ) : N ≤ max n (max N 1) ∧ 1 ≤ max n (max N 1) := by omega
    induction q using Bound.cases with
    | low =>
      refine near_of_bot rfl fun N => ⟨_, large 0, ?_⟩
      simp [times, bySign]
    | number k =>
      rcases lt_trichotomy k 0 with negative | rfl | positive
      · refine near_of_bot (by simp [times, bySign, negative.not_gt, negative.ne]) fun N =>
          ⟨_, large (-N), num_le_num.mpr ?_⟩
        nlinarith [least (-N)]
      · exact near_of_eq (large 0) (by simp [times, bySign])
      · refine near_of_top (by simp [times, bySign, positive]) fun N =>
          ⟨_, large N, num_le_num.mpr ?_⟩
        nlinarith [least N]
    | high =>
      refine near_of_top rfl fun N => ⟨_, large 0, ?_⟩
      simp [times, bySign]
  · have small (N : ℤ) : min n (min N (-1)) ∈ I := on (mem_Iic.mpr (min_le_left _ _))
    have most (N : ℤ) : min n (min N (-1)) ≤ N ∧ min n (min N (-1)) ≤ -1 := by omega
    induction q using Bound.cases with
    | low =>
      refine near_of_top rfl fun N => ⟨_, small 0, ?_⟩
      have := (most 0).2
      simp only [times, bySign, show ¬ 0 < min n (min 0 (-1)) by omega,
        show min n (min 0 (-1)) ≠ 0 by omega, ite_false, le_top]
    | number k =>
      rcases lt_trichotomy k 0 with negative | rfl | positive
      · refine near_of_top (by simp [times, bySign, negative.not_gt, negative.ne]) fun N =>
          ⟨_, small (-N), num_le_num.mpr ?_⟩
        nlinarith [most (-N)]
      · exact near_of_eq (small 0) (by simp [times, bySign])
      · refine near_of_bot (by simp [times, bySign, positive]) fun N =>
          ⟨_, small N, num_le_num.mpr ?_⟩
        nlinarith [most N]
    | high =>
      refine near_of_bot rfl fun N => ⟨_, small 0, ?_⟩
      have := (most 0).2
      simp only [times, bySign, show ¬ 0 < min n (min 0 (-1)) by omega,
        show min n (min 0 (-1)) ≠ 0 by omega, ite_false, bot_le]

theorem times_continues (a b c d : Bound) : Continues (· * ·) times a b c d where
  num_num _ _ _ _ := rfl
  across y _ := times_oneWay (num y)
  along p _ := times_symm p ▸ times_oneWay p
  near_across y _ _ toward := times_near toward (num y)
  near_along p _ _ toward := times_symm p ▸ times_near toward p

/-- The four corners of a product. -/
theorem product_hull (hI : (between a b).Nonempty) (hJ : (between c d).Nonempty) :
    hull (image2 (· * ·) (between a b) (between c d)) =
      between (lowest times a b c d) (highest times a b c d) :=
  hull_image2 (times_continues a b c d) hI hJ

/-! ## Division by a positive number -/

/-- Rounded down. A negative number divided by a very large one is `-1`. -/
def floorDiv : Bound → Bound → Bound
  | num m, num n => num (m / n)
  | num m, _ => if m < 0 then num (-1) else num 0
  | ⊤, _ => ⊤
  | ⊥, _ => ⊥

/-- Rounded to zero. A number divided by a very large one is `0`. -/
def truncDiv : Bound → Bound → Bound
  | num m, num n => num (m.tdiv n)
  | num _, _ => num 0
  | ⊤, _ => ⊤
  | ⊥, _ => ⊥

theorem div_le_div_of_nonneg {m n n' : ℤ} (nonneg : 0 ≤ m) (positive : 0 < n) (le : n ≤ n') :
    m / n' ≤ m / n := by
  have quotient := Int.ediv_nonneg nonneg (positive.le.trans le)
  have small := (Int.le_ediv_iff_mul_le (positive.trans_le le)).mp (le_refl (m / n'))
  exact (Int.le_ediv_iff_mul_le positive).mpr ((mul_le_mul_of_nonneg_left le quotient).trans small)

theorem div_le_div_of_neg {m n n' : ℤ} (negative : m < 0) (positive : 0 < n) (le : n ≤ n') :
    m / n ≤ m / n' := by
  have quotient := Int.ediv_neg_of_neg_of_pos negative positive
  have small := (Int.le_ediv_iff_mul_le positive).mp (le_refl (m / n))
  exact (Int.le_ediv_iff_mul_le (positive.trans_le le)).mpr
    ((mul_le_mul_of_nonpos_left le quotient.le).trans small)

theorem floorDiv_rises {n : ℤ} (positive : 0 < n) : Monotone (floorDiv · (num n)) := by
  intro x x' le
  induction x using Bound.cases <;> induction x' using Bound.cases <;>
    simp_all [floorDiv, Int.ediv_le_ediv]

theorem number_or_top {k : ℤ} {q : Bound} (above : num k ≤ q) :
    (∃ n, k ≤ n ∧ q = num n) ∨ q = ⊤ := by
  induction q using Bound.cases with
  | low => exact (bot_lt_num.not_ge above).elim
  | number n => exact .inl ⟨n, num_le_num.mp above, rfl⟩
  | high => exact .inr rfl

theorem floorDiv_oneWay (above : num 1 ≤ c) (p : Bound) : OneWay (floorDiv p) c d := by
  induction p using Bound.cases with
  | low => exact .inl fun _ _ _ _ _ => le_rfl
  | high => exact .inl fun _ _ _ _ _ => le_rfl
  | number m =>
    rcases lt_or_ge m 0 with negative | nonneg
    · refine .inl fun q hq q' hq' le => ?_
      have first := above.trans hq.1
      induction q using Bound.cases <;> induction q' using Bound.cases <;>
        simp_all [floorDiv, div_le_div_of_neg, Int.lt_of_lt_of_le Int.zero_lt_one]
      exact Int.le_sub_one_of_lt (Int.ediv_neg_of_neg_of_pos negative (by omega))
    · refine .inr fun q hq q' hq' le => ?_
      have first := above.trans hq.1
      have second := above.trans hq'.1
      induction q using Bound.cases <;> induction q' using Bound.cases <;>
        simp_all [floorDiv, div_le_div_of_nonneg, Int.lt_of_lt_of_le Int.zero_lt_one, nonneg.not_gt]
      exact Int.ediv_nonneg nonneg (by omega)

/-- If there is a low end, only the high one can be infinite. -/
theorem Toward.from {k : ℤ} {p : Bound} (above : num k ≤ c) (toward : Toward (between c d) p) :
    (∃ n ∈ between c d, p = num n) ∨ (p = ⊤ ∧ ∃ n, Ici n ⊆ between c d) := by
  rcases toward with number | high | ⟨-, n, on⟩
  · exact .inl number
  · exact .inr high
  · have here := on (mem_Iic.mpr (min_le_left n (k - 1)))
    have := num_le_num.mp (above.trans here.1)
    omega

theorem floorDiv_near {I : Set ℤ} {p : Bound} (toward : Toward I p) {n : ℤ} (positive : 0 < n) :
    Near (floorDiv · (num n)) I p := by
  rcases toward with ⟨m, here, rfl⟩ | ⟨rfl, m, on⟩ | ⟨rfl, m, on⟩
  · exact near_of_eq here rfl
  · refine near_of_top rfl fun N => ⟨max m (N * n), on (mem_Ici.mpr (le_max_left _ _)), ?_⟩
    exact num_le_num.mpr ((Int.le_ediv_iff_mul_le positive).mpr (le_max_right _ _))
  · refine near_of_bot rfl fun N => ⟨min m (N * n), on (mem_Iic.mpr (min_le_left _ _)), ?_⟩
    refine num_le_num.mpr ((Int.ediv_le_ediv positive (min_le_right _ _)).trans ?_)
    rw [Int.mul_ediv_cancel _ positive.ne']

theorem floorDiv_near_along (above : num 1 ≤ c) (p : Bound) {q : Bound}
    (toward : Toward (between c d) q) : Near (floorDiv p) (between c d) q := by
  rcases Toward.from above toward with ⟨m, here, rfl⟩ | ⟨rfl, n, on⟩
  · exact near_of_eq here rfl
  · induction p using Bound.cases with
    | low => exact near_of_eq (on (mem_Ici.mpr le_rfl)) rfl
    | high => exact near_of_eq (on (mem_Ici.mpr le_rfl)) rfl
    | number m =>
      refine near_of_eq (on (mem_Ici.mpr (le_max_left n (|m| + 1)))) ?_
      have large := le_max_right n (|m| + 1)
      rcases lt_or_ge m 0 with negative | nonneg
      · rw [abs_of_neg negative] at large ⊢
        simp only [floorDiv, negative, ite_true]
        rw [Int.ediv_eq_neg_one_of_neg_of_le negative (by omega)]
      · rw [abs_of_nonneg nonneg] at large ⊢
        simp only [floorDiv, nonneg.not_gt, ite_false]
        rw [Int.ediv_eq_zero_of_lt nonneg (by omega)]

theorem floorDiv_continues (above : num 1 ≤ c) : Continues Int.fdiv floorDiv a b c d where
  num_num x _ y hy := by
    have positive := num_le_num.mp (above.trans hy.1)
    rw [Int.fdiv_eq_ediv_of_nonneg x (by omega)]
    rfl
  across y hy := .inl ((floorDiv_rises (Int.lt_of_lt_of_le Int.zero_lt_one
    (num_le_num.mp (above.trans hy.1)))).monotoneOn _)
  along p _ := floorDiv_oneWay above p
  near_across y hy _ toward := floorDiv_near toward (Int.lt_of_lt_of_le Int.zero_lt_one
    (num_le_num.mp (above.trans hy.1)))
  near_along p _ _ toward := floorDiv_near_along above p toward

/-- The four corners of `x div y` for `1 ≤ y`. -/
theorem floor_hull (above : num 1 ≤ c) (hI : (between a b).Nonempty) (hJ : (between c d).Nonempty) :
    hull (image2 Int.fdiv (between a b) (between c d)) =
      between (lowest floorDiv a b c d) (highest floorDiv a b c d) :=
  hull_image2 (floorDiv_continues above) hI hJ

theorem tdiv_of_nonpos {m : ℤ} (nonpos : m ≤ 0) (n : ℤ) : m.tdiv n = -(-m / n) := by
  rw [← Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ -m), Int.neg_tdiv, neg_neg]

theorem truncDiv_oneWay (above : num 1 ≤ c) (p : Bound) : OneWay (truncDiv p) c d := by
  induction p using Bound.cases with
  | low => exact .inl fun _ _ _ _ _ => le_rfl
  | high => exact .inl fun _ _ _ _ _ => le_rfl
  | number m =>
    rcases le_total m 0 with nonpos | nonneg
    · refine .inl fun q hq q' hq' le => ?_
      rcases number_or_top (above.trans hq.1) with ⟨n, positive, rfl⟩ | rfl
      · rcases number_or_top (above.trans hq'.1) with ⟨n', _, rfl⟩ | rfl
        · refine num_le_num.mpr ?_
          rw [tdiv_of_nonpos nonpos, tdiv_of_nonpos nonpos, neg_le_neg_iff]
          exact div_le_div_of_nonneg (neg_nonneg.mpr nonpos) positive (num_le_num.mp le)
        · refine num_le_num.mpr ?_
          rw [tdiv_of_nonpos nonpos, neg_nonpos]
          exact Int.ediv_nonneg (neg_nonneg.mpr nonpos) (zero_le_one.trans positive)
      · rw [top_le_iff.mp le]
    · refine .inr fun q hq q' hq' le => ?_
      rcases number_or_top (above.trans hq.1) with ⟨n, positive, rfl⟩ | rfl
      · rcases number_or_top (above.trans hq'.1) with ⟨n', _, rfl⟩ | rfl
        · refine num_le_num.mpr ?_
          rw [Int.tdiv_eq_ediv_of_nonneg nonneg, Int.tdiv_eq_ediv_of_nonneg nonneg]
          exact div_le_div_of_nonneg nonneg positive (num_le_num.mp le)
        · refine num_le_num.mpr ?_
          rw [Int.tdiv_eq_ediv_of_nonneg nonneg]
          exact Int.ediv_nonneg nonneg (zero_le_one.trans positive)
      · rw [top_le_iff.mp le]

theorem truncDiv_rises {n : ℤ} (positive : 0 < n) : Monotone (truncDiv · (num n)) := by
  intro x x' le
  induction x using Bound.cases <;> induction x' using Bound.cases <;>
    simp_all [truncDiv, Int.tdiv_le_tdiv]

theorem truncDiv_near {I : Set ℤ} {p : Bound} (toward : Toward I p) {n : ℤ} (positive : 0 < n) :
    Near (truncDiv · (num n)) I p := by
  have exact_ (N : ℤ) : (N * n).tdiv n = N := Int.mul_tdiv_cancel _ positive.ne'
  rcases toward with ⟨m, here, rfl⟩ | ⟨rfl, m, on⟩ | ⟨rfl, m, on⟩
  · exact near_of_eq here rfl
  · refine near_of_top rfl fun N => ⟨max m (N * n), on (mem_Ici.mpr (le_max_left _ _)), ?_⟩
    exact num_le_num.mpr ((exact_ N).symm.trans_le (Int.tdiv_le_tdiv positive (le_max_right _ _)))
  · refine near_of_bot rfl fun N => ⟨min m (N * n), on (mem_Iic.mpr (min_le_left _ _)), ?_⟩
    exact num_le_num.mpr ((Int.tdiv_le_tdiv positive (min_le_right _ _)).trans_eq (exact_ N))

theorem truncDiv_near_along (above : num 1 ≤ c) (p : Bound) {q : Bound}
    (toward : Toward (between c d) q) : Near (truncDiv p) (between c d) q := by
  rcases Toward.from above toward with ⟨m, here, rfl⟩ | ⟨rfl, n, on⟩
  · exact near_of_eq here rfl
  · induction p using Bound.cases with
    | low => exact near_of_eq (on (mem_Ici.mpr le_rfl)) rfl
    | high => exact near_of_eq (on (mem_Ici.mpr le_rfl)) rfl
    | number m =>
      refine near_of_eq (on (mem_Ici.mpr (le_max_left n (|m| + 1)))) (num_inj.mpr ?_)
      have large := le_max_right n (|m| + 1)
      rcases le_total m 0 with nonpos | nonneg
      · rw [abs_of_nonpos nonpos] at large ⊢
        rw [tdiv_of_nonpos nonpos, Int.ediv_eq_zero_of_lt (by omega) (by omega), neg_zero]
      · rw [abs_of_nonneg nonneg] at large ⊢
        rw [Int.tdiv_eq_ediv_of_nonneg nonneg, Int.ediv_eq_zero_of_lt nonneg (by omega)]

theorem truncDiv_continues (above : num 1 ≤ c) : Continues Int.tdiv truncDiv a b c d where
  num_num _ _ _ _ := rfl
  across _ hy := .inl ((truncDiv_rises (Int.lt_of_lt_of_le Int.zero_lt_one
    (num_le_num.mp (above.trans hy.1)))).monotoneOn _)
  along p _ := truncDiv_oneWay above p
  near_across _ hy _ toward := truncDiv_near toward (Int.lt_of_lt_of_le Int.zero_lt_one
    (num_le_num.mp (above.trans hy.1)))
  near_along p _ _ toward := truncDiv_near_along above p toward

/-- The four corners of `x // y` for `1 ≤ y`. -/
theorem quotient_hull (above : num 1 ≤ c) (hI : (between a b).Nonempty)
    (hJ : (between c d).Nonempty) :
    hull (image2 Int.tdiv (between a b) (between c d)) =
      between (lowest truncDiv a b c d) (highest truncDiv a b c d) :=
  hull_image2 (truncDiv_continues above) hI hJ

/-! ## Power -/

/-- The power of a number that is not negative. -/
def power : Bound → Bound → Bound
  | num m, num n => num (m ^ n.toNat)
  | num m, _ => if m ≤ 1 then num m else ⊤
  | ⊤, num n => if n ≤ 0 then num 1 else ⊤
  | _, _ => ⊤

theorem power_across (y : ℤ) (above : num 0 ≤ a) : OneWay (power · (num y)) a b := by
  refine .inl fun x hx x' hx' le => ?_
  rcases number_or_top (above.trans hx.1) with ⟨m, nonneg, rfl⟩ | rfl
  · rcases number_or_top (above.trans hx'.1) with ⟨m', _, rfl⟩ | rfl
    · exact num_le_num.mpr (pow_le_pow_left₀ nonneg (num_le_num.mp le) _)
    · by_cases small : y ≤ 0
      · simp [power, small, Int.toNat_of_nonpos small]
      · simp [power, small]
  · rw [top_le_iff.mp le]

theorem power_along (low : num 0 ≤ c) {p : Bound} (above : num 0 ≤ p) : OneWay (power p) c d := by
  rcases number_or_top above with ⟨m, nonneg, rfl⟩ | rfl
  · rcases nonneg.eq_or_lt with rfl | positive
    · refine .inr fun q hq q' hq' le => ?_
      rcases number_or_top (low.trans hq.1) with ⟨n, hn, rfl⟩ | rfl
      · rcases number_or_top (low.trans hq'.1) with ⟨n', _, rfl⟩ | rfl
        · exact num_le_num.mpr (pow_le_pow_of_le_one le_rfl zero_le_one
            (Int.toNat_le_toNat (num_le_num.mp le)))
        · simp [power]
      · rw [top_le_iff.mp le]
    · refine .inl fun q hq q' hq' le => ?_
      rcases number_or_top (low.trans hq.1) with ⟨n, hn, rfl⟩ | rfl
      · rcases number_or_top (low.trans hq'.1) with ⟨n', _, rfl⟩ | rfl
        · exact num_le_num.mpr (pow_le_pow_right₀ positive (Int.toNat_le_toNat (num_le_num.mp le)))
        · by_cases one : m ≤ 1
          · obtain rfl : m = 1 := by omega
            simp [power]
          · simp [power, one]
      · rw [top_le_iff.mp le]
  · refine .inl fun q hq q' hq' le => ?_
    rcases number_or_top (low.trans hq.1) with ⟨n, hn, rfl⟩ | rfl
    · rcases number_or_top (low.trans hq'.1) with ⟨n', _, rfl⟩ | rfl
      · have le := num_le_num.mp le
        simp only [power]
        split_ifs <;> first | exact le_rfl | exact le_top | omega
      · exact le_top
    · rw [top_le_iff.mp le]

theorem power_near {p : Bound} (above : num 0 ≤ a) (toward : Toward (between a b) p) (y : ℤ) :
    Near (power · (num y)) (between a b) p := by
  rcases Toward.from above toward with ⟨m, here, rfl⟩ | ⟨rfl, n, on⟩
  · exact near_of_eq here rfl
  · by_cases small : y ≤ 0
    · exact near_of_eq (on (mem_Ici.mpr le_rfl)) (by simp [power, small, Int.toNat_of_nonpos small])
    · refine near_of_top (by simp [power, small]) fun N =>
        ⟨max n (max N 1), on (mem_Ici.mpr (le_max_left _ _)), num_le_num.mpr ?_⟩
      have large : N ≤ max n (max N 1) ∧ 1 ≤ max n (max N 1) := by omega
      exact large.1.trans (le_self_pow₀ large.2 (by omega))

theorem power_near_along {p q : Bound} (low : num 0 ≤ c) (above : num 0 ≤ p)
    (toward : Toward (between c d) q) : Near (power p) (between c d) q := by
  rcases Toward.from low toward with ⟨m, here, rfl⟩ | ⟨rfl, n, on⟩
  · exact near_of_eq here rfl
  · have far (N : ℤ) : max n (max N 1) ∈ between c d := on (mem_Ici.mpr (le_max_left _ _))
    have large (N : ℤ) : N ≤ max n (max N 1) ∧ 1 ≤ max n (max N 1) := by omega
    rcases number_or_top above with ⟨m, nonneg, rfl⟩ | rfl
    · by_cases small : m ≤ 1
      · refine near_of_eq (far 1) ?_
        rcases show m = 0 ∨ m = 1 by omega with rfl | rfl <;> simp [power]
      · refine near_of_top (by simp [power, small]) fun N => ⟨_, far N, num_le_num.mpr ?_⟩
        have := large N
        have grows : (max n (max N 1)).toNat < m.toNat ^ (max n (max N 1)).toNat :=
          Nat.lt_pow_self (by omega)
        have same :
            ((m.toNat ^ (max n (max N 1)).toNat : ℕ) : ℤ) = m ^ (max n (max N 1)).toNat := by
          rw [Nat.cast_pow, Int.toNat_of_nonneg nonneg]
        omega
    · refine near_of_top rfl fun N => ⟨_, far N, ?_⟩
      have := (large N).2
      simp [power, show ¬ max n (max N 1) ≤ 0 by omega]

theorem power_continues (above : num 0 ≤ a) (low : num 0 ≤ c) :
    Continues (fun x y => x ^ y.toNat) power a b c d where
  num_num _ _ _ _ := rfl
  across y _ := power_across y above
  along _ hp := power_along low (above.trans hp.1)
  near_across y _ _ toward := power_near above toward y
  near_along _ hp _ toward := power_near_along low (above.trans hp.1) toward

/-- The four corners of `x ^ y` for `0 ≤ x` and `0 ≤ y`. -/
theorem power_hull (above : num 0 ≤ a) (low : num 0 ≤ c) (hI : (between a b).Nonempty)
    (hJ : (between c d).Nonempty) :
    hull (image2 (fun x y => x ^ y.toNat) (between a b) (between c d)) =
      between (lowest power a b c d) (highest power a b c d) :=
  hull_image2 (power_continues above low) hI hJ

/-! ## Minimum, maximum, absolute value -/

theorem num_min (x y : ℤ) : num x ⊓ num y = num (min x y) := by
  rcases le_total x y with le | le <;> simp [le]

theorem num_max (x y : ℤ) : num x ⊔ num y = num (max x y) := by
  rcases le_total x y with le | le <;> simp [le]

theorem inf_near {I : Set ℤ} {p : Bound} (toward : Toward I p) (q : Bound) : Near (· ⊓ q) I p := by
  rcases toward with ⟨n, here, rfl⟩ | ⟨rfl, n, on⟩ | ⟨rfl, n, on⟩
  · exact near_of_eq here rfl
  · induction q using Bound.cases with
    | low => exact near_of_eq (on (mem_Ici.mpr le_rfl)) (by simp)
    | number y => exact near_of_eq (on (mem_Ici.mpr (le_max_left n y))) (by simp)
    | high => exact near_of_top (by simp) fun N => ⟨_, on (mem_Ici.mpr (le_max_left n N)), by simp⟩
  · exact near_of_bot (by simp) fun N => ⟨_, on (mem_Iic.mpr (min_le_left n N)),
      inf_le_left.trans (num_le_num.mpr (min_le_right n N))⟩

theorem sup_near {I : Set ℤ} {p : Bound} (toward : Toward I p) (q : Bound) : Near (· ⊔ q) I p := by
  rcases toward with ⟨n, here, rfl⟩ | ⟨rfl, n, on⟩ | ⟨rfl, n, on⟩
  · exact near_of_eq here rfl
  · exact near_of_top (by simp) fun N => ⟨_, on (mem_Ici.mpr (le_max_left n N)),
      (num_le_num.mpr (le_max_right n N)).trans le_sup_left⟩
  · induction q using Bound.cases with
    | low => exact near_of_bot (by simp) fun N => ⟨_, on (mem_Iic.mpr (min_le_left n N)), by simp⟩
    | number y => exact near_of_eq (on (mem_Iic.mpr (min_le_left n y))) (by simp)
    | high => exact near_of_eq (on (mem_Iic.mpr le_rfl)) (by simp)

theorem min_continues (a b c d : Bound) : Continues min (· ⊓ ·) a b c d where
  num_num x _ y _ := num_min x y
  across y _ := .inl fun _ _ _ _ le => inf_le_inf_right (num y) le
  along p _ := .inl fun _ _ _ _ le => inf_le_inf_left p le
  near_across y _ _ toward := inf_near toward (num y)
  near_along p _ _ toward := by
    rw [show ((p ⊓ ·) : Bound → Bound) = (· ⊓ p) from funext fun q => inf_comm p q]
    exact inf_near toward p

theorem max_continues (a b c d : Bound) : Continues max (· ⊔ ·) a b c d where
  num_num x _ y _ := num_max x y
  across y _ := .inl fun _ _ _ _ le => sup_le_sup_right le (num y)
  along p _ := .inl fun _ _ _ _ le => sup_le_sup_left le p
  near_across y _ _ toward := sup_near toward (num y)
  near_along p _ _ toward := by
    rw [show ((p ⊔ ·) : Bound → Bound) = (· ⊔ p) from funext fun q => sup_comm p q]
    exact sup_near toward p

theorem min_hull (hI : (between a b).Nonempty) (hJ : (between c d).Nonempty) :
    hull (image2 min (between a b) (between c d)) = between (a ⊓ c) (b ⊓ d) := by
  have first : a ≤ b := hI.elim fun _ h => h.1.trans h.2
  have second : c ≤ d := hJ.elim fun _ h => h.1.trans h.2
  rw [hull_image2 (min_continues a b c d) hI hJ]
  congr 1
  · exact le_antisymm (inf_le_left.trans inf_le_left) (le_inf (le_inf le_rfl
      (inf_le_inf_left a second)) (le_inf (inf_le_inf_right c first) (inf_le_inf first second)))
  · exact le_antisymm (sup_le (sup_le (inf_le_inf first second) (inf_le_inf_right d first))
      (sup_le (inf_le_inf_left b second) le_rfl)) (le_sup_right.trans le_sup_right)

theorem max_hull (hI : (between a b).Nonempty) (hJ : (between c d).Nonempty) :
    hull (image2 max (between a b) (between c d)) = between (a ⊔ c) (b ⊔ d) := by
  have first : a ≤ b := hI.elim fun _ h => h.1.trans h.2
  have second : c ≤ d := hJ.elim fun _ h => h.1.trans h.2
  rw [hull_image2 (max_continues a b c d) hI hJ]
  congr 1
  · exact le_antisymm (inf_le_left.trans inf_le_left) (le_inf (le_inf le_rfl
      (sup_le_sup_left second a)) (le_inf (sup_le_sup_right first c) (sup_le_sup first second)))
  · exact le_antisymm (sup_le (sup_le (sup_le_sup first second) (sup_le_sup_right first d))
      (sup_le (sup_le_sup_left second b) le_rfl)) (le_sup_right.trans le_sup_right)

/-- The end of the mirrored interval. -/
def opp : Bound → Bound
  | ⊥ => ⊤
  | num n => num (-n)
  | ⊤ => ⊥

theorem num_le_opp {n : ℤ} {p : Bound} : num n ≤ opp p ↔ p ≤ num (-n) := by
  induction p using Bound.cases with
  | low => simp [opp]
  | number m =>
    simp only [opp, num_le_num]
    omega
  | high => simp [opp]

theorem opp_le_num {n : ℤ} {p : Bound} : opp p ≤ num n ↔ num (-n) ≤ p := by
  induction p using Bound.cases with
  | low => simp [opp]
  | number m =>
    simp only [opp, num_le_num]
    omega
  | high => simp [opp]

/-- The absolute values of an interval are again an interval. -/
theorem abs_image : (|·|) '' between a b = between (num 0 ⊔ (a ⊔ opp b)) (opp a ⊔ b) := by
  ext v
  constructor
  · rintro ⟨x, ⟨low, high⟩, rfl⟩
    refine ⟨sup_le (num_le_num.mpr (abs_nonneg x)) (sup_le
      (low.trans (num_le_num.mpr (le_abs_self x)))
      (opp_le_num.mpr ((num_le_num.mpr (neg_abs_le x)).trans high))), ?_⟩
    change num |x| ≤ _
    rcases abs_cases x with ⟨same, -⟩ | ⟨same, -⟩ <;> rw [same]
    · exact high.trans le_sup_right
    · exact (num_le_opp.mpr (by rwa [neg_neg])).trans le_sup_left
  · rintro ⟨low, high⟩
    have nonneg : 0 ≤ v := num_le_num.mp (le_sup_left.trans low)
    have above : a ≤ num v := (le_sup_left.trans le_sup_right).trans low
    have mirrored : num (-v) ≤ b := opp_le_num.mp ((le_sup_right.trans le_sup_right).trans low)
    rcases le_sup_iff.mp high with left | right
    · exact ⟨-v, ⟨num_le_opp.mp left, mirrored⟩, by simpa using abs_of_nonneg nonneg⟩
    · exact ⟨v, ⟨above, right⟩, abs_of_nonneg nonneg⟩

section Gaps

variable {D : Domains fun _ : Fin 3 => ℤ} {v : ℤ}

theorem mem_common_three {law : Set (Fin 3 → ℤ)} {q : Fin 3} :
    v ∈ ((common single law).apply D).ofDual q ↔ ∃ x ∈ D.ofDual 0, ∃ y ∈ D.ofDual 1,
      ∃ z ∈ D.ofDual 2, ![x, y, z] ∈ law ∧ ![x, y, z] q = v := by
  rw [domain_consistency]
  constructor
  · rintro ⟨w, solution, fits, same⟩
    have all : ![w 0, w 1, w 2] = w := by
      funext i
      fin_cases i <;> rfl
    exact ⟨w 0, fits 0, w 1, fits 1, w 2, fits 2, all.symm ▸ solution, all.symm ▸ same⟩
  · rintro ⟨x, hx, y, hy, z, hz, solution, same⟩
    refine ⟨_, solution, fun i => ?_, same⟩
    fin_cases i <;> assumption

/-- `z = min x y` for sets with gaps. The minimum is one of the two, and the other is no less. -/
theorem min_stays : (v ∈ ((common single (graph univ min)).apply D).ofDual 2 ↔ v ∈ D.ofDual 2 ∧
      ((v ∈ D.ofDual 0 ∧ ∃ y ∈ D.ofDual 1, v ≤ y) ∨ (v ∈ D.ofDual 1 ∧ ∃ x ∈ D.ofDual 0, v ≤ x))) ∧
    (v ∈ ((common single (graph univ min)).apply D).ofDual 0 ↔ v ∈ D.ofDual 0 ∧
      ((v ∈ D.ofDual 2 ∧ ∃ y ∈ D.ofDual 1, v ≤ y) ∨ ∃ y ∈ D.ofDual 1, y ∈ D.ofDual 2 ∧ y ≤ v)) := by
  constructor <;> rw [mem_common_three] <;> constructor
  · rintro ⟨x, hx, y, hy, z, hz, ⟨-, least⟩, rfl⟩
    change z = min x y at least
    refine ⟨hz, ?_⟩
    rcases le_total x y with le | le
    · obtain rfl : z = x := least.trans (min_eq_left le)
      exact .inl ⟨hx, y, hy, le⟩
    · obtain rfl : z = y := least.trans (min_eq_right le)
      exact .inr ⟨hy, x, hx, le⟩
  · rintro ⟨hz, ⟨hx, y, hy, le⟩ | ⟨hy, x, hx, le⟩⟩
    · exact ⟨v, hx, y, hy, v, hz, ⟨trivial, (min_eq_left le).symm⟩, rfl⟩
    · exact ⟨x, hx, v, hy, v, hz, ⟨trivial, (min_eq_right le).symm⟩, rfl⟩
  · rintro ⟨x, hx, y, hy, z, hz, ⟨-, least⟩, rfl⟩
    change z = min x y at least
    refine ⟨hx, ?_⟩
    rcases le_total x y with le | le
    · obtain rfl : z = x := least.trans (min_eq_left le)
      exact .inl ⟨hz, y, hy, le⟩
    · obtain rfl : z = y := least.trans (min_eq_right le)
      exact .inr ⟨z, hy, hz, le⟩
  · rintro ⟨hx, ⟨hz, y, hy, le⟩ | ⟨y, hy, hz, le⟩⟩
    · exact ⟨v, hx, y, hy, v, hz, ⟨trivial, (min_eq_left le).symm⟩, rfl⟩
    · exact ⟨v, hx, y, hy, y, hz, ⟨trivial, (min_eq_right le).symm⟩, rfl⟩

/-- `z = max x y` for sets with gaps. -/
theorem max_stays : (v ∈ ((common single (graph univ max)).apply D).ofDual 2 ↔ v ∈ D.ofDual 2 ∧
      ((v ∈ D.ofDual 0 ∧ ∃ y ∈ D.ofDual 1, y ≤ v) ∨ (v ∈ D.ofDual 1 ∧ ∃ x ∈ D.ofDual 0, x ≤ v))) ∧
    (v ∈ ((common single (graph univ max)).apply D).ofDual 0 ↔ v ∈ D.ofDual 0 ∧
      ((v ∈ D.ofDual 2 ∧ ∃ y ∈ D.ofDual 1, y ≤ v) ∨ ∃ y ∈ D.ofDual 1, y ∈ D.ofDual 2 ∧ v ≤ y)) := by
  constructor <;> rw [mem_common_three] <;> constructor
  · rintro ⟨x, hx, y, hy, z, hz, ⟨-, greatest⟩, rfl⟩
    change z = max x y at greatest
    refine ⟨hz, ?_⟩
    rcases le_total y x with le | le
    · obtain rfl : z = x := greatest.trans (max_eq_left le)
      exact .inl ⟨hx, y, hy, le⟩
    · obtain rfl : z = y := greatest.trans (max_eq_right le)
      exact .inr ⟨hy, x, hx, le⟩
  · rintro ⟨hz, ⟨hx, y, hy, le⟩ | ⟨hy, x, hx, le⟩⟩
    · exact ⟨v, hx, y, hy, v, hz, ⟨trivial, (max_eq_left le).symm⟩, rfl⟩
    · exact ⟨x, hx, v, hy, v, hz, ⟨trivial, (max_eq_right le).symm⟩, rfl⟩
  · rintro ⟨x, hx, y, hy, z, hz, ⟨-, greatest⟩, rfl⟩
    change z = max x y at greatest
    refine ⟨hx, ?_⟩
    rcases le_total y x with le | le
    · obtain rfl : z = x := greatest.trans (max_eq_left le)
      exact .inl ⟨hz, y, hy, le⟩
    · obtain rfl : z = y := greatest.trans (max_eq_right le)
      exact .inr ⟨z, hy, hz, le⟩
  · rintro ⟨hx, ⟨hz, y, hy, le⟩ | ⟨y, hy, hz, le⟩⟩
    · exact ⟨v, hx, y, hy, v, hz, ⟨trivial, (max_eq_left le).symm⟩, rfl⟩
    · exact ⟨v, hx, y, hy, y, hz, ⟨trivial, (max_eq_right le).symm⟩, rfl⟩

/-- `z = |x|` for sets with gaps. -/
theorem abs_stays {D : Domains fun _ : Fin 2 => ℤ} :
    (v ∈ ((common single {w | w 1 = |w 0|}).apply D).ofDual 0 ↔ v ∈ D.ofDual 0 ∧ |v| ∈ D.ofDual 1) ∧
    (v ∈ ((common single {w | w 1 = |w 0|}).apply D).ofDual 1 ↔
      v ∈ D.ofDual 1 ∧ 0 ≤ v ∧ (v ∈ D.ofDual 0 ∨ -v ∈ D.ofDual 0)) := by
  constructor <;> rw [domain_consistency] <;> constructor
  · rintro ⟨w, same, fits, rfl⟩
    exact ⟨fits 0, (show w 1 = |w 0| from same) ▸ fits 1⟩
  · rintro ⟨hx, hz⟩
    exact ⟨![v, |v|], rfl, Fin.forall_fin_two.mpr ⟨hx, hz⟩, rfl⟩
  · rintro ⟨w, same, fits, rfl⟩
    have same : w 1 = |w 0| := same
    refine ⟨fits 1, same ▸ abs_nonneg _, ?_⟩
    rcases abs_cases (w 0) with ⟨eq, -⟩ | ⟨eq, -⟩
    · exact .inl (same.trans eq ▸ fits 0)
    · refine .inr ?_
      rw [same, eq, neg_neg]
      exact fits 0
  · rintro ⟨hz, nonneg, here | here⟩
    · exact ⟨![v, v], (abs_of_nonneg nonneg).symm, Fin.forall_fin_two.mpr ⟨here, hz⟩, rfl⟩
    · exact ⟨![-v, v], by simpa using (abs_of_nonneg nonneg).symm,
        Fin.forall_fin_two.mpr ⟨here, hz⟩, rfl⟩

end Gaps

/-! ## Other signs, and boxes in several parts -/

/-- How the other signs come back to the cases above. -/
theorem sign_rules (x y : ℤ) (n : ℕ) :
    x.tdiv y = (-x).tdiv (-y) ∧ x.fdiv y = (-x).fdiv (-y) ∧
    x.tmod y = x.tmod (-y) ∧ x.tmod y = -(-x).tmod y ∧ x.fmod y = -(-x).fmod (-y) ∧
    (Even n → x ^ n = (-x) ^ n) ∧ (Odd n → x ^ n = -(-x) ^ n) := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, fun even => ?_, fun odd => ?_⟩
  · rw [even.neg_pow]
  · rw [odd.neg_pow, neg_neg]

theorem neg_mem_between {x : ℤ} : -x ∈ between (opp b) (opp a) ↔ x ∈ between a b := by
  simp only [between, mem_ofPred_eq, mem_Icc, num_le_opp, opp_le_num, neg_neg]
  exact and_comm

/-- A division by numbers of both signs consists of two divisions by positive ones, the second with
the mirrored intervals. -/
theorem division_parts {f : ℤ → ℤ → ℤ} (mirrored : ∀ x y, f x y = f (-x) (-y)) (a b c d : Bound) :
    (fun p => f p.1 p.2) '' ({p | p.2 ≠ 0} ∩ between a b ×ˢ between c d) =
      image2 f (between a b) (between (num 1 ⊔ c) d) ∪
        image2 f (between (opp b) (opp a)) (between (num 1 ⊔ opp d) (opp c)) := by
  ext z
  constructor
  · rintro ⟨⟨x, y⟩, ⟨nonzero, hx, hy⟩, rfl⟩
    rcases Int.lt_or_gt_of_ne nonzero with negative | positive
    · have mirror := neg_mem_between.mpr hy
      exact .inr ⟨-x, neg_mem_between.mpr hx, -y,
        ⟨sup_le (num_le_num.mpr (by omega)) mirror.1, mirror.2⟩, (mirrored x y).symm⟩
    · exact .inl ⟨x, hx, y, ⟨sup_le (num_le_num.mpr positive) hy.1, hy.2⟩, rfl⟩
  · rintro (⟨x, hx, y, ⟨low, high⟩, rfl⟩ | ⟨x, hx, y, ⟨low, high⟩, rfl⟩)
    · have positive := num_le_num.mp (le_sup_left.trans low)
      exact ⟨(x, y), ⟨show y ≠ 0 by omega, hx, le_sup_right.trans low, high⟩, rfl⟩
    · have positive := num_le_num.mp (le_sup_left.trans low)
      refine ⟨(-x, -y), ⟨show -y ≠ 0 by omega, ?_, ?_⟩, ?_⟩
      · exact neg_mem_between.mp (by rwa [neg_neg])
      · exact neg_mem_between.mp (by rw [neg_neg]; exact ⟨le_sup_right.trans low, high⟩)
      · exact (mirrored (-x) (-y)).trans (by rw [neg_neg, neg_neg])

/-- The interval around two parts. If there is a gap between them it says less than the two. -/
theorem hull_union (A B : Set ℤ) : hull (A ∪ B) =
    between ((⨅ x ∈ A, num x) ⊓ ⨅ x ∈ B, num x) ((⨆ x ∈ A, num x) ⊔ ⨆ x ∈ B, num x) := by
  rw [hull_eq, iInf_union, iSup_union]

/-! ## Remainder -/

/-- What follows for `z = x mod y` with `0 < y`. -/
theorem remainder_iff {x y z : ℤ} (positive : 0 < y) :
    x.fmod y = z ↔ 0 ≤ z ∧ z < y ∧ x = x.fdiv y * y + z := by
  rw [Int.fmod_eq_emod_of_nonneg x positive.le, Int.fdiv_eq_ediv_of_nonneg x positive.le]
  have split := Int.emod_add_ediv_mul x y
  have low := Int.emod_nonneg x positive.ne'
  have high := Int.emod_lt_of_pos x positive
  constructor
  · rintro rfl
    exact ⟨low, high, by omega⟩
  · rintro ⟨-, -, eq⟩
    omega

theorem remainder_le {x y : ℤ} (positive : 0 < y) (nonneg : 0 ≤ x) : x.fmod y ≤ x := by
  have split := ((remainder_iff (x := x) positive).mp rfl).2.2
  rw [Int.fdiv_eq_ediv_of_nonneg x positive.le] at split
  have := Int.mul_nonneg (Int.ediv_nonneg nonneg positive.le) positive.le
  omega

/-- As long as the quotient stays the same, the remainder goes along with `x`. -/
theorem remainder_block {m n y : ℤ} (positive : 0 < y) (same : m.fdiv y = n.fdiv y) :
    (·.fmod y) '' Icc m n = Icc (m.fmod y) (n.fmod y) := by
  have eq (x : ℤ) : x.fmod y = x - x.fdiv y * y := by
    have := ((remainder_iff (x := x) positive).mp rfl).2.2
    omega
  have rises {x x' : ℤ} (le : x ≤ x') : x.fdiv y ≤ x'.fdiv y := by
    rw [Int.fdiv_eq_ediv_of_nonneg x positive.le, Int.fdiv_eq_ediv_of_nonneg x' positive.le]
    exact Int.ediv_le_ediv positive le
  have quotient {x : ℤ} (hx : x ∈ Icc m n) : x.fdiv y = m.fdiv y :=
    le_antisymm (same ▸ rises hx.2) (rises hx.1)
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [mem_Icc, eq, quotient hx, ← same]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rintro ⟨low, high⟩
    rw [eq] at low high
    have here : z + m.fdiv y * y ∈ Icc m n := ⟨by linarith, by rw [same]; linarith⟩
    exact ⟨_, here, by simp only [eq, quotient here]; ring⟩

/-- With as many consecutive values as the divisor, every remainder occurs. -/
theorem remainder_all {m n y : ℤ} (positive : 0 < y) (enough : m + (y - 1) ≤ n) :
    (·.fmod y) '' Icc m n = Icc 0 (y - 1) := by
  ext z
  constructor
  · rintro ⟨x, -, rfl⟩
    obtain ⟨low, high, -⟩ := (remainder_iff (x := x) positive).mp rfl
    exact ⟨low, Int.le_sub_one_of_lt high⟩
  · rintro ⟨low, high⟩
    refine ⟨m + (z - m).fmod y, ?_, ?_⟩
    · obtain ⟨least, most, -⟩ := (remainder_iff (x := z - m) positive).mp rfl
      exact ⟨by omega, by omega⟩
    · change (m + (z - m).fmod y).fmod y = z
      rw [Int.fmod_eq_emod_of_nonneg _ positive.le, Int.fmod_eq_emod_of_nonneg _ positive.le,
        Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt low (by omega)]

/-! ## Narrowing the arguments

Every rule here loses no solution, since it holds for every single one. -/

/-- From `x * y = z` with `1 ≤ y`: `x` is the quotient, so both of its ends come from corners. -/
theorem product_left {x y z : ℤ} (product : x * y = z) (above : num 1 ≤ c)
    (hy : y ∈ between c d) (hz : z ∈ between l h) :
    num x ≤ floorDiv h c ⊔ floorDiv h d ∧ num (-x) ≤ floorDiv (opp l) c ⊔ floorDiv (opp l) d := by
  have positive : 0 < y := Int.lt_of_lt_of_le Int.zero_lt_one (num_le_num.mp (above.trans hy.1))
  constructor
  · calc num x = floorDiv (num z) (num y) := by
          simp only [floorDiv, ← product, Int.mul_ediv_cancel _ positive.ne']
      _ ≤ floorDiv h (num y) := floorDiv_rises positive hz.2
      _ ≤ _ := ((floorDiv_oneWay above h).mem hy).2
  · calc num (-x) = floorDiv (num (-z)) (num y) := by
          simp only [floorDiv, ← product, ← neg_mul, Int.mul_ediv_cancel _ positive.ne']
      _ ≤ floorDiv (opp l) (num y) :=
          floorDiv_rises positive (num_le_opp.mpr (by rw [neg_neg]; exact hz.1))
      _ ≤ _ := ((floorDiv_oneWay above (opp l)).mem hy).2

/-- All that `x div y = z` says for `0 < y`. -/
theorem floor_iff {x y z : ℤ} (positive : 0 < y) :
    x.fdiv y = z ↔ z * y ≤ x ∧ x < (z + 1) * y := by
  rw [Int.fdiv_eq_ediv_of_nonneg x positive.le, ← Int.le_ediv_iff_mul_le positive,
    ← Int.ediv_lt_iff_lt_mul positive]
  omega

/-- One more. -/
def next : Bound → Bound
  | ⊥ => ⊥
  | num n => num (n + 1)
  | ⊤ => ⊤

theorem next_mono : Monotone next := by
  intro x y le
  induction x using Bound.cases <;> induction y using Bound.cases <;> simp_all [next]

/-- So `x` lies between two products. -/
theorem floor_left {x y z : ℤ} (quotient : x.fdiv y = z) (above : num 1 ≤ c)
    (hy : y ∈ between c d) (hz : z ∈ between l h) :
    times l c ⊓ times l d ≤ num x ∧ num (x + 1) ≤ times (next h) c ⊔ times (next h) d := by
  have positive : 0 < y := Int.lt_of_lt_of_le Int.zero_lt_one (num_le_num.mp (above.trans hy.1))
  have nonneg : num 0 ≤ num y := num_le_num.mpr positive.le
  obtain ⟨low, high⟩ := (floor_iff positive).mp quotient
  have along (p : Bound) : OneWay (times p) c d := times_symm p ▸ times_oneWay p
  constructor
  · calc _ ≤ times l (num y) := ((along l).mem hy).1
      _ ≤ times (num z) (num y) := times_rises nonneg hz.1
      _ ≤ num x := num_le_num.mpr low
  · calc num (x + 1) ≤ times (num (z + 1)) (num y) := num_le_num.mpr high
      _ ≤ times (next h) (num y) := times_rises nonneg (next_mono hz.2)
      _ ≤ _ := ((along (next h)).mem hy).2

/-- And for `0 ≤ x` the divisor lies between two quotients. -/
theorem floor_right {x y z : ℤ} (quotient : x.fdiv y = z) (positive : 0 < y) (nonneg : 0 ≤ x) :
    x / (z + 1) < y ∧ (0 < z → y ≤ x / z) := by
  obtain ⟨low, high⟩ := (floor_iff positive).mp quotient
  have rest : 0 ≤ z := by
    rw [← quotient, Int.fdiv_eq_ediv_of_nonneg x positive.le]
    exact Int.ediv_nonneg nonneg positive.le
  refine ⟨(Int.ediv_lt_iff_lt_mul (by omega)).mpr (by linarith), fun more => ?_⟩
  exact (Int.le_ediv_iff_mul_le more).mpr (by linarith)

/-- All that `x // y = z` says for `0 < y`: the same as `x div y` where `x` is not negative, and
mirrored where it is not positive. -/
theorem trunc_iff {x y z : ℤ} (positive : 0 < y) :
    x.tdiv y = z ↔ (0 ≤ x ∧ z * y ≤ x ∧ x < (z + 1) * y) ∨
      (x ≤ 0 ∧ x ≤ z * y ∧ (z - 1) * y < x) := by
  rcases le_total 0 x with nonneg | nonpos
  · rw [Int.tdiv_eq_ediv_of_nonneg nonneg, ← Int.fdiv_eq_ediv_of_nonneg x positive.le,
      floor_iff positive]
    refine ⟨fun h => .inl ⟨nonneg, h⟩, ?_⟩
    rintro (h | ⟨nonpos, high, low⟩)
    · exact h.2
    · obtain rfl : x = 0 := le_antisymm nonpos nonneg
      have : z = 0 := by nlinarith
      subst this
      exact ⟨by simp, by simpa using positive⟩
  · rw [tdiv_of_nonpos nonpos, neg_eq_iff_eq_neg, ← Int.fdiv_eq_ediv_of_nonneg (-x) positive.le,
      floor_iff positive]
    constructor
    · exact fun ⟨low, high⟩ => .inr ⟨nonpos, by linarith, by linarith⟩
    · rintro (⟨nonneg, low, high⟩ | ⟨-, high, low⟩)
      · obtain rfl : x = 0 := le_antisymm nonpos nonneg
        have : z = 0 := by nlinarith
        subst this
        exact ⟨by simp, by simpa using positive⟩
      · exact ⟨by linarith, by linarith⟩

/-- `z = x ^ y` between the powers of the ends, for `1 ≤ x`. A root or a logarithm of an end is the
greatest or the least number that still satisfies one of these. -/
theorem power_sides {x m m' z : ℤ} {y n n' : ℕ} (value : x ^ y = z) (positive : 1 ≤ x)
    (nonneg : 0 ≤ m) (hx : x ∈ Icc m m') (hy : y ∈ Icc n n') :
    x ^ n ≤ z ∧ z ≤ x ^ n' ∧ m ^ y ≤ z ∧ z ≤ m' ^ y := by
  subst value
  exact ⟨pow_le_pow_right₀ positive hy.1, pow_le_pow_right₀ positive hy.2,
    pow_le_pow_left₀ nonneg hx.1 y, pow_le_pow_left₀ (by omega) hx.2 y⟩

/-! ## From the domains to the corners -/

/-- The ends of a domain. -/
noncomputable def lowEnd (A : Set ℤ) : Bound := ⨅ x ∈ A, num x
noncomputable def highEnd (A : Set ℤ) : Bound := ⨆ x ∈ A, num x

theorem hull_eq_ends (A : Set ℤ) : hull A = between (lowEnd A) (highEnd A) := hull_eq A

/-- For an operation that is defined everywhere the interval of results depends on the ends of the
two domains only. With `hull_image2` this is the interval between the corners. -/
theorem results_univ (f : ℤ → ℤ → ℤ) (D : Domains fun _ : Fin 3 => ℤ) :
    results univ f D = hull (image2 f (between (lowEnd (D.ofDual 0)) (highEnd (D.ofDual 0)))
      (between (lowEnd (D.ofDual 1)) (highEnd (D.ofDual 1)))) := by
  rw [results, univ_inter, image_prod, hull_eq_ends (D.ofDual 0), hull_eq_ends (D.ofDual 1)]

/-- **The interval of results is the least one that there is**, also if the domains have gaps: it is the hull of
all results for values of the domains, and it lies between the corners. The operation has a table for the
ends of the domains and is defined between them. -/
theorem results_least {dom : Set (ℤ × ℤ)} {f : ℤ → ℤ → ℤ} {g : Bound → Bound → Bound}
    {D : Domains fun _ : Fin 3 => ℤ} (first : (D.ofDual 0).Nonempty) (second : (D.ofDual 1).Nonempty)
    (defined : hull (D.ofDual 0) ×ˢ hull (D.ofDual 1) ⊆ dom)
    (table : Continues f g (lowEnd (D.ofDual 0)) (highEnd (D.ofDual 0)) (lowEnd (D.ofDual 1))
      (highEnd (D.ofDual 1))) :
    results dom f D = hull (image2 f (D.ofDual 0) (D.ofDual 1)) ∧ results dom f D =
      between (lowest g (lowEnd (D.ofDual 0)) (highEnd (D.ofDual 0)) (lowEnd (D.ofDual 1))
          (highEnd (D.ofDual 1)))
        (highest g (lowEnd (D.ofDual 0)) (highEnd (D.ofDual 0)) (lowEnd (D.ofDual 1))
          (highEnd (D.ofDual 1))) := by
  have box : results dom f D = hull (image2 f (hull (D.ofDual 0)) (hull (D.ofDual 1))) := by
    rw [results, inter_eq_right.mpr defined, image_prod]
  have corners := hull_image2 table (hull_eq_ends (D.ofDual 0) ▸ first.mono (subset_hull _))
    (hull_eq_ends (D.ofDual 1) ▸ second.mono (subset_hull _))
  rw [← hull_eq_ends (D.ofDual 0), ← hull_eq_ends (D.ofDual 1)] at corners
  exact ⟨(box.trans corners).trans
    (hull_image2_ends table (hull_eq_ends _) (hull_eq_ends _) first second).symm, box.trans corners⟩

theorem product_results {D : Domains fun _ : Fin 3 => ℤ} (first : (D.ofDual 0).Nonempty)
    (second : (D.ofDual 1).Nonempty) :
    results univ (· * ·) D = hull (image2 (· * ·) (D.ofDual 0) (D.ofDual 1)) ∧ results univ (· * ·) D =
      between (lowest times (lowEnd (D.ofDual 0)) (highEnd (D.ofDual 0)) (lowEnd (D.ofDual 1))
          (highEnd (D.ofDual 1)))
        (highest times (lowEnd (D.ofDual 0)) (highEnd (D.ofDual 0)) (lowEnd (D.ofDual 1))
          (highEnd (D.ofDual 1))) :=
  results_least first second (subset_univ _) (times_continues ..)

/-- Both halves for the product. For the other operations `resultOnly_rests` says the same, with the
divisors other than `0` and the exponents from `0` on as the places where they are defined. -/
theorem product_rests : rests single (resultOnly univ (· * ·)).apply = {w | w 2 = w 0 * w 1} := by
  rw [resultOnly_rests]
  ext w
  exact and_iff_right (mem_univ _)

theorem floor_rests : rests single (resultOnly {p | p.2 ≠ 0} Int.fdiv).apply =
    {w | w 1 ≠ 0 ∧ w 2 = (w 0).fdiv (w 1)} := resultOnly_rests _ _

/-! ## Examples -/

namespace Examples

/-- `x` from `-3` to `2` times `y` from `-1` to `4`: from `-12` to `8`. -/
theorem product_example : lowest times (num (-3)) (num 2) (num (-1)) (num 4) = num (-12) ∧
    highest times (num (-3)) (num 2) (num (-1)) (num 4) = num 8 := by decide

/-- `x` from `0` on times `y` from `-1` to `4` is unbounded in both directions, and with `x` equal
to `0` it is `0` even if `y` is unbounded. -/
theorem product_unbounded : lowest times (num 0) ⊤ (num (-1)) (num 4) = ⊥ ∧
    highest times (num 0) ⊤ (num (-1)) (num 4) = ⊤ ∧
    lowest times (num 0) (num 0) ⊥ ⊤ = num 0 ∧ highest times (num 0) (num 0) ⊥ ⊤ = num 0 := by
  decide

/-- `-7 div y` for `y` from `2` on goes from `-4` to `-1`, and `-7 // y` from `-3` to `0`. -/
theorem division_example : lowest floorDiv (num (-7)) (num (-7)) (num 2) ⊤ = num (-4) ∧
    highest floorDiv (num (-7)) (num (-7)) (num 2) ⊤ = num (-1) ∧
    lowest truncDiv (num (-7)) (num (-7)) (num 2) ⊤ = num (-3) ∧
    highest truncDiv (num (-7)) (num (-7)) (num 2) ⊤ = num 0 := by decide

/-- Over a divisor that can have both signs a quotient is not one-way, and the corners are wrong:
`6 div 1 = 6` lies outside of them. So the box has to be divided. -/
theorem both_signs :
    (highest (fun x y : ℤ => x.fdiv y) 6 6 (-2) 3 : ℤ) = 2 ∧ (6 : ℤ).fdiv 1 = 6 := by
  decide

/-- The same for even powers of numbers of both signs: `0 ^ 2 = 0` lies below the corners. -/
theorem even_power :
    (lowest (fun x y : ℤ => x ^ y.toNat) (-2) 3 2 2 : ℤ) = 4 ∧ (0 : ℤ) ^ 2 = 0 := by
  decide

/-- **Even exponents.** `x` in `{-3, -1, 2}` to the powers `2` and `4`: with the numbers `1`, `2` and `3` instead of the
negative ones, and with the least and the greatest even exponent, the corners are right: from `1` to `81`. -/
theorem even_exponents :
    hull (image2 (fun x y : ℤ => x ^ y.toNat) {-3, -1, 2} {2, 4}) = Icc 1 81 := by
  have same : image2 (fun x y : ℤ => x ^ y.toNat) {-3, -1, 2} {2, 4} =
      image2 (fun x y : ℤ => x ^ y.toNat) {1, 2, 3} {2, 4} := by
    ext z
    simp only [mem_image2, mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    norm_num
    omega
  have ends {l h : ℤ} {A : Set ℤ} (low : IsLeast A l) (high : IsGreatest A h) :
      hull A = between (num l) (num h) := by
    ext v
    simp only [between, mem_ofPred_eq, mem_Icc, num_le_num]
    exact ⟨fun ⟨s, hs, t, ht, le, ge⟩ => ⟨(low.2 hs).trans le, ge.trans (high.2 ht)⟩,
      fun ⟨le, ge⟩ => ⟨l, low.1, h, high.1, le, ge⟩⟩
  rw [same, hull_image2_ends (power_continues (a := num 1) (b := num 3) (c := num 2) (d := num 4)
    (by decide) (by decide)) (ends (by simp [IsLeast]) (by simp [IsGreatest]))
    (ends (by simp [IsLeast]) (by simp [IsGreatest])) ⟨1, by simp⟩ ⟨2, by simp⟩]
  ext v
  rw [show lowest power (num 1) (num 3) (num 2) (num 4) = num 1 by decide,
    show highest power (num 1) (num 3) (num 2) (num 4) = num 81 by decide]
  simp [between]

/-- The table has to have the value to which the values go. If a negative number divided by an
infinite one were `0`, the interval would contain a number that is never near. -/
theorem wrong_limit :
    ¬ Near (fun q => if q = ⊤ then num 0 else floorDiv (num (-7)) q) (between (num 2) ⊤) ⊤ := by
  rintro ⟨-, high⟩
  have below : (⨆ x ∈ between (num 2) ⊤, if num x = ⊤ then num 0 else floorDiv (num (-7)) (num x)) ≤
      num (-1) := by
    refine iSup₂_le fun x hx => ?_
    have positive : 2 ≤ x := num_le_num.mp hx.1
    rw [ite_eq_right num_ne_top]
    exact num_le_num.mpr (Int.le_sub_one_of_lt
      (Int.ediv_neg_of_neg_of_pos (by decide) (by omega)))
  have := high.trans below
  simp at this

/-- The interval of a product contains numbers that are no products, so the propagator is not the
strongest one: `5` is not `x * y` with both from `2` to `3`. -/
theorem product_gap : (5 : ℤ) ∈ between (lowest times (num 2) (num 3) (num 2) (num 3))
      (highest times (num 2) (num 3) (num 2) (num 3)) ∧
    ¬ ∃ x ∈ Icc (2 : ℤ) 3, ∃ y ∈ Icc (2 : ℤ) 3, x * y = 5 := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  rintro ⟨x, hx, y, hy, product⟩
  obtain rfl | rfl : x = 2 ∨ x = 3 := by
    obtain ⟨low, high⟩ := hx
    omega
  all_goals omega

end Examples

end Mettapedia.Machines.ConstraintPropagation.IntervalOperations
