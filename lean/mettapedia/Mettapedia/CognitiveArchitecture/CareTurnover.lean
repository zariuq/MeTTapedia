module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Polarization with turnover

A three-state model separates the fraction of a population at a pole
from the permanence of any one assignment. An agent in the middle moves
to either pole at specified rates. Each pole can reopen the question.
The names left and right are coordinates only. Nothing here determines
which values a mind holds, what is good, or how often a real agent changes.

The proof uses the common probability of returning to the middle to
contract the distance between two evolving populations. No assumption
of convergence enters the computation of the equilibrium.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CareTurnover
open Filter Topology
noncomputable section

/-- Per-step probabilities. There is no direct jump between poles. -/
structure Rates where
  enterL : ℝ
  enterR : ℝ
  leaveL : ℝ
  leaveR : ℝ
  enterL_nn : 0 ≤ enterL
  enterR_nn : 0 ≤ enterR
  spare : enterL + enterR < 1
  left : leaveL ∈ Set.Ioc (0 : ℝ) 1
  right : leaveR ∈ Set.Ioc (0 : ℝ) 1

structure Law where
  l : ℝ
  m : ℝ
  r : ℝ
  ln : 0 ≤ l
  mn : 0 ≤ m
  rn : 0 ≤ r
  total : l + m + r = 1

variable (q : Rates)

def step (p : Law) : Law where
  l := (1-q.leaveL) * p.l + q.enterL * p.m
  m := q.leaveL * p.l + (1-q.enterL-q.enterR) * p.m + q.leaveR * p.r
  r := (1-q.leaveR) * p.r + q.enterR * p.m
  ln := add_nonneg (mul_nonneg (sub_nonneg.mpr q.left.2) p.ln) (mul_nonneg q.enterL_nn p.mn)
  mn := add_nonneg (add_nonneg (mul_nonneg q.left.1.le p.ln)
    (mul_nonneg (by linarith [q.spare]) p.mn)) (mul_nonneg q.right.1.le p.rn)
  rn := add_nonneg (mul_nonneg (sub_nonneg.mpr q.right.2) p.rn) (mul_nonneg q.enterR_nn p.mn)
  total := by linarith [p.total]

def odds := q.enterL / q.leaveL + q.enterR / q.leaveR

private theorem odds_nn : 0 ≤ odds q :=
  add_nonneg (div_nonneg q.enterL_nn q.left.1.le) (div_nonneg q.enterR_nn q.right.1.le)

def stationary : Law :=
  let m := (1 + odds q)⁻¹
  have hm : 0 < m := inv_pos.mpr (by linarith [odds_nn q])
  ⟨q.enterL / q.leaveL * m, m, q.enterR / q.leaveR * m,
    mul_nonneg (div_nonneg q.enterL_nn q.left.1.le) hm.le, hm.le,
    mul_nonneg (div_nonneg q.enterR_nn q.right.1.le) hm.le,
    by
      have h : (1 + odds q) * m = 1 := mul_inv_cancel₀ (by linarith [odds_nn q])
      unfold odds at h
      linarith⟩

private theorem determined (x y : Law) (l : x.l = y.l) (r : x.r = y.r) : x = y := by
  have m : x.m = y.m := by linarith [x.total, y.total]
  cases x
  cases y
  congr

theorem fixed : step q (stationary q) = stationary q := by
  have hl : q.leaveL * (stationary q).l = q.enterL * (stationary q).m := by
    change q.leaveL * (q.enterL / q.leaveL * _) = _
    rw [← mul_assoc, mul_div_cancel₀ _ q.left.1.ne']
    rfl
  have hr : q.leaveR * (stationary q).r = q.enterR * (stationary q).m := by
    change q.leaveR * (q.enterR / q.leaveR * _) = _
    rw [← mul_assoc, mul_div_cancel₀ _ q.right.1.ne']
    rfl
  apply determined <;> simp only [step] <;> linarith

def separation (p s : Law) := |p.l - s.l| + |p.m - s.m| + |p.r - s.r|

/-- Uniform probability shared by all three transitions into the middle. -/
def common := min q.leaveL (min q.leaveR (1 - q.enterL - q.enterR))

theorem common_pos : 0 < common q :=
  lt_min q.left.1 (lt_min q.right.1 (by linarith [q.spare]))

private theorem two (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a*x + b*y| ≤ a * |x| + b * |y| := by
  simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*x) (b*y)

theorem contract (p s : Law) :
    separation (step q p) (step q s) ≤ (1 - common q) * separation p s := by
  let c := common q
  let x := p.l - s.l
  let y := p.m - s.m
  let z := p.r - s.r
  have cl : c ≤ q.leaveL := min_le_left _ _
  have cr : c ≤ q.leaveR := (min_le_right _ _).trans (min_le_left _ _)
  have cm : c ≤ 1 - q.enterL - q.enterR := (min_le_right _ _).trans (min_le_right _ _)
  have l : (step q p).l - (step q s).l = (1-q.leaveL)*x + q.enterL*y := by
    simp only [step, x, y]; ring
  have r : (step q p).r - (step q s).r = (1-q.leaveR)*z + q.enterR*y := by
    simp only [step, y, z]; ring
  let t := (q.leaveL-c)*x + (1-q.enterL-q.enterR-c)*y
  have m : (step q p).m - (step q s).m = t + (q.leaveR-c)*z := by
    have zero : c*(x+y+z) = 0 := by
      rw [show x+y+z = 0 by unfold x y z; linarith [p.total, s.total], mul_zero]
    simp only [x,y,z] at zero
    simp only [step, t, x, y, z]
    linarith only [zero]
  have middle := abs_add_le t ((q.leaveR-c)*z)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr cr)] at middle
  unfold separation
  rw [l, m, r]
  change _ ≤ (1-c) * (|x| + |y| + |z|)
  have ht : |t| ≤ (q.leaveL-c)*|x| + (1-q.enterL-q.enterR-c)*|y| :=
    two _ _ _ _ (sub_nonneg.mpr cl) (sub_nonneg.mpr cm)
  linarith only [middle, ht, two _ _ x y (sub_nonneg.mpr q.left.2) q.enterL_nn,
    two _ _ z y (sub_nonneg.mpr q.right.2) q.enterR_nn]

/-- Every initial law approaches the same stationary proportions. -/
theorem converge (p : Law) :
    Tendsto (fun n => separation ((step q)^[n] p) (stationary q)) atTop (𝓝 0) := by
  have nn : 0 ≤ 1 - common q :=
    sub_nonneg.mpr ((min_le_left _ _).trans q.left.2)
  have bound (n : ℕ) :
      separation ((step q)^[n] p) (stationary q) ≤
        (1 - common q)^n * separation p (stationary q) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := contract q ((step q)^[n] p) (stationary q)
      rw [fixed] at h
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left ih nn)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one nn
    (by linarith [common_pos q])).mul_const (separation p (stationary q))
  rw [zero_mul] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun n => by unfold separation; positivity) bound

/-- At equilibrium, more than half the population is at the poles
exactly when the two entry-to-exit ratios sum to more than one. -/
theorem majority_iff :
    (stationary q).m < (stationary q).l + (stationary q).r ↔ 1 < odds q := by
  have m : 0 < (stationary q).m := inv_pos.mpr (by linarith [odds_nn q] : 0 < 1+odds q)
  conv_rhs => rw [← mul_lt_mul_iff_left₀ m, one_mul]
  simp only [stationary, odds]
  ring_nf

theorem unique {p : Law} (h : step q p = p) : p = stationary q := by
  have b := contract q p (stationary q)
  rw [fixed, h] at b
  have le : separation p (stationary q) ≤ 0 := by
    by_contra! pos
    linarith [mul_pos (common_pos q) pos]
  unfold separation at le
  apply determined <;> apply sub_eq_zero.mp <;> apply abs_nonpos_iff.mp <;>
    linarith [abs_nonneg (p.l - (stationary q).l), abs_nonneg (p.r - (stationary q).r),
      abs_nonneg (p.m - (stationary q).m)]

/-- Any target proportions with nonempty middle can be maintained with
arbitrarily slow transitions. A snapshot of polarization cannot tell us
how entrenched the agents are, even if it is known to be stationary. -/
theorem arbitrary_slow (p : Law) (mid : 0 < p.m) (ε : ℝ) (pos : 0 < ε) :
    ∃ rates : Rates, stationary rates = p ∧ rates.enterL + rates.enterR < ε ∧
      rates.leaveL < ε ∧ rates.leaveR < ε := by
  let t := min ε 1 / 2
  have ht : 0 < t := by unfold t; positivity
  have slow : t < ε := by unfold t; linarith [min_le_left ε (1 : ℝ)]
  have lt : t < 1 := by unfold t; linarith [min_le_right ε (1 : ℝ)]
  have entry : t*p.l + t*p.r ≤ t := by
    rw [← mul_add]
    exact mul_le_of_le_one_right ht.le (by linarith [p.total])
  have exit : t*p.m ≤ t :=
    mul_le_of_le_one_right ht.le (by linarith [p.total, p.ln, p.rn])
  have valid : t*p.m ∈ Set.Ioc (0 : ℝ) 1 := ⟨mul_pos ht mid, exit.trans lt.le⟩
  let rates : Rates := ⟨t*p.l, t*p.r, t*p.m, t*p.m, mul_nonneg ht.le p.ln,
    mul_nonneg ht.le p.rn, entry.trans_lt lt, valid, valid⟩
  refine ⟨rates, ?_, entry.trans_lt slow, exit.trans_lt slow, exit.trans_lt slow⟩
  apply Eq.symm
  apply unique
  apply determined <;> simp only [rates, step] <;> ring

/-- Conditional on starting at either pole, the probability of staying
there without interruption for n transitions goes to zero. -/
theorem persistence_vanishes (r : ℝ) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (1-r)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr.2) (by linarith [hr.1])

end
end Mettapedia.CognitiveArchitecture.CareTurnover
