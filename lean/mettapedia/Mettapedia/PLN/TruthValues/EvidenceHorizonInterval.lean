module

public import Mettapedia.PLN.TruthValues.PLNBinaryCounts
public import Mettapedia.PLN.TruthValues.PLNIndefiniteTruth

/-!
# Finite evidence with a future horizon

This module isolates the common finite algebra behind several interval
readouts.  A binary evidence state supplies positive and negative weight, and
a strictly positive horizon records how much unresolved evidence may arrive in
the next comparison window.  The induced interval is

`[n⁺/(n+k), (n⁺+k)/(n+k)]`

with evidence credibility `n/(n+k)`.

The object is deliberately interpretation-neutral.  Walley's binary IDM gives
the bounds a coherent lower/upper predictive-probability interpretation.
Pei Wang's NARS gives the same numbers an experience-grounded interpretation
relative to a retained body and scope of evidence.  Those interpretations are
connected in dedicated bridge modules rather than identified here.

The interval consists exactly of the strengths that are possible after further
evidence of weight at most `k`.  With the strength `s` and the credibility `c`
its ends are `s c` and `s c + (1 - c)`, the strength changes by at most
`max s (1 - s) * (1 - c)`, and a threshold is settled exactly when it is at most
the lower end or above the upper end.
-/

@[expose] public section

namespace Mettapedia.PLN.TruthValues.EvidenceHorizonInterval

open Mettapedia.PLN.TruthValues.PLNTruthTower
open Mettapedia.PLN.TruthValues.PLNIndefiniteTruth

/-- Finite nonnegative binary evidence together with a strictly positive
future-evidence horizon. -/
structure EvidenceHorizon where
  counts : BinaryCounts
  horizon : ℝ
  horizon_pos : 0 < horizon

namespace EvidenceHorizon

/-- Two interval records are equal when their three informative coordinates
are equal; proof fields carry no additional data. -/
theorem itv_ext {left right : ITV}
    (lower_eq : left.lower = right.lower)
    (upper_eq : left.upper = right.upper)
    (credibility_eq : left.credibility = right.credibility) :
    left = right := by
  cases left
  cases right
  simp_all

/-- Total current evidence plus the future horizon. -/
noncomputable def denominator (x : EvidenceHorizon) : ℝ :=
  x.counts.total + x.horizon

theorem denominator_pos (x : EvidenceHorizon) : 0 < x.denominator := by
  unfold denominator
  linarith [x.counts.total_nonneg, x.horizon_pos]

theorem denominator_ne_zero (x : EvidenceHorizon) : x.denominator ≠ 0 :=
  ne_of_gt x.denominator_pos

/-- Lower frequency after an entirely negative horizon. -/
noncomputable def lower (x : EvidenceHorizon) : ℝ :=
  x.counts.nPlus / x.denominator

/-- Upper frequency after an entirely positive horizon. -/
noncomputable def upper (x : EvidenceHorizon) : ℝ :=
  (x.counts.nPlus + x.horizon) / x.denominator

/-- Current evidence as a fraction of current-plus-future evidence. -/
noncomputable def credibility (x : EvidenceHorizon) : ℝ :=
  x.counts.total / x.denominator

/-- The interpretation-neutral interval readout of finite evidence and a
future horizon. -/
noncomputable def toITV (x : EvidenceHorizon) : ITV where
  lower := x.lower
  upper := x.upper
  credibility := x.credibility
  lower_le_upper := by
    unfold lower upper
    exact div_le_div_of_nonneg_right
      (by linarith [x.horizon_pos]) (le_of_lt x.denominator_pos)
  lower_in_unit := by
    constructor
    · exact div_nonneg x.counts.nPlus_nonneg (le_of_lt x.denominator_pos)
    · apply (div_le_one x.denominator_pos).2
      unfold denominator BinaryCounts.total
      linarith [x.counts.nMinus_nonneg, x.horizon_pos]
  upper_in_unit := by
    constructor
    · exact div_nonneg
        (by linarith [x.counts.nPlus_nonneg, x.horizon_pos])
        (le_of_lt x.denominator_pos)
    · apply (div_le_one x.denominator_pos).2
      unfold denominator BinaryCounts.total
      linarith [x.counts.nMinus_nonneg]
  credibility_in_unit := by
    constructor
    · exact div_nonneg x.counts.total_nonneg (le_of_lt x.denominator_pos)
    · apply (div_le_one x.denominator_pos).2
      unfold denominator
      linarith [x.horizon_pos]

@[simp] theorem toITV_lower (x : EvidenceHorizon) :
    x.toITV.lower = x.lower := rfl

@[simp] theorem toITV_upper (x : EvidenceHorizon) :
    x.toITV.upper = x.upper := rfl

@[simp] theorem toITV_credibility (x : EvidenceHorizon) :
    x.toITV.credibility = x.credibility := rfl

/-- Interval width is precisely the unresolved future fraction. -/
theorem toITV_width (x : EvidenceHorizon) :
    x.toITV.width = x.horizon / x.denominator := by
  unfold ITV.width
  rw [toITV_upper, toITV_lower]
  unfold lower upper
  rw [div_sub_div_same]
  congr 1
  ring

/-- Width and evidence credibility are complementary for this selected
finite-horizon readout. -/
theorem width_add_credibility (x : EvidenceHorizon) :
    x.toITV.width + x.toITV.credibility = 1 := by
  rw [toITV_width, toITV_credibility]
  unfold credibility
  rw [← add_div]
  calc
    (x.horizon + x.counts.total) / x.denominator =
        x.denominator / x.denominator := by
          congr 1
          unfold denominator
          ac_rfl
    _ = 1 := div_self x.denominator_ne_zero

/-- Common positive rescaling of current evidence and future horizon. -/
def scale (x : EvidenceHorizon) (factor : ℝ) (factor_pos : 0 < factor) :
    EvidenceHorizon where
  counts :=
    { nPlus := factor * x.counts.nPlus
      nMinus := factor * x.counts.nMinus
      nPlus_nonneg := mul_nonneg factor_pos.le x.counts.nPlus_nonneg
      nMinus_nonneg := mul_nonneg factor_pos.le x.counts.nMinus_nonneg }
  horizon := factor * x.horizon
  horizon_pos := mul_pos factor_pos x.horizon_pos

@[simp] theorem scale_denominator
    (x : EvidenceHorizon) (factor : ℝ) (factor_pos : 0 < factor) :
    (x.scale factor factor_pos).denominator = factor * x.denominator := by
  unfold scale denominator BinaryCounts.total
  ring

@[simp] theorem scale_lower
    (x : EvidenceHorizon) (factor : ℝ) (factor_pos : 0 < factor) :
    (x.scale factor factor_pos).lower = x.lower := by
  unfold lower
  rw [scale_denominator]
  simp only [scale]
  field_simp [ne_of_gt factor_pos, x.denominator_ne_zero]

@[simp] theorem scale_upper
    (x : EvidenceHorizon) (factor : ℝ) (factor_pos : 0 < factor) :
    (x.scale factor factor_pos).upper = x.upper := by
  unfold upper
  rw [scale_denominator]
  simp only [scale]
  field_simp [ne_of_gt factor_pos, x.denominator_ne_zero]

@[simp] theorem scale_credibility
    (x : EvidenceHorizon) (factor : ℝ) (factor_pos : 0 < factor) :
    (x.scale factor factor_pos).credibility = x.credibility := by
  unfold credibility BinaryCounts.total
  rw [scale_denominator]
  simp only [scale]
  field_simp [ne_of_gt factor_pos, x.denominator_ne_zero]

/-- Frequency bounds are invariant under a common change of evidence unit. -/
theorem scale_toITV
    (x : EvidenceHorizon) (factor : ℝ) (factor_pos : 0 < factor) :
    (x.scale factor factor_pos).toITV = x.toITV := by
  apply itv_ext <;> simp

/-- Regard existing extended-nonnegative binary evidence as a finite real
evidence horizon.  Finiteness is reflected by `ENNReal.toReal`; infinite
evidence belongs to a different semantic layer. -/
noncomputable def ofBinaryEvidence
    (e : Mettapedia.PLN.Evidence.BinaryEvidence)
    (horizon : ℝ) (horizon_pos : 0 < horizon) : EvidenceHorizon where
  counts :=
    { nPlus := e.pos.toReal
      nMinus := e.neg.toReal
      nPlus_nonneg := ENNReal.toReal_nonneg
      nMinus_nonneg := ENNReal.toReal_nonneg }
  horizon := horizon
  horizon_pos := horizon_pos

/-- The existing Walley-IDM constructor is an instance of the general finite
evidence-horizon interval. -/
theorem ofBinaryEvidence_toITV_eq_fromWalleyIDMPredictive
    (e : Mettapedia.PLN.Evidence.BinaryEvidence)
    (horizon : ℝ) (horizon_pos : 0 < horizon) :
    (ofBinaryEvidence e horizon horizon_pos).toITV =
      ITV.fromWalleyIDMPredictive e horizon horizon_pos := by
  apply itv_ext <;>
    simp [ofBinaryEvidence, lower, upper, credibility, denominator,
      BinaryCounts.total]

end EvidenceHorizon

/-! ## Sets with a least and a greatest member -/

/-- The comparison with a threshold gives the same result on a whole set with a least and a greatest
member exactly when the threshold is at most the least member or above the greatest one. -/
theorem threshold_constant_iff {Value : Type*} [LinearOrder Value] {values : Set Value}
    {least greatest present : Value} (isLeast : IsLeast values least)
    (isGreatest : IsGreatest values greatest) (mem : present ∈ values) (threshold : Value) :
    (∀ value ∈ values, (threshold ≤ value ↔ threshold ≤ present)) ↔
      threshold ≤ least ∨ greatest < threshold := by
  constructor
  · intro constant
    by_cases reached : threshold ≤ present
    · exact Or.inl ((constant _ isLeast.1).mpr reached)
    · exact Or.inr (not_le.mp fun le => reached ((constant _ isGreatest.1).mp le))
  · rintro (le | lt) value hvalue
    · exact iff_of_true (le.trans (isLeast.2 hvalue)) (le.trans (isLeast.2 mem))
    · exact iff_of_false (not_le.mpr ((isGreatest.2 hvalue).trans_lt lt))
        (not_le.mpr ((isGreatest.2 mem).trans_lt lt))

/-- The largest distance from a point to the members of a set with a least and a greatest member is
the larger of the distances to these two. -/
theorem isGreatest_abs_sub {values : Set ℝ} {least greatest present : ℝ}
    (isLeast : IsLeast values least) (isGreatest : IsGreatest values greatest)
    (least_le : least ≤ present) (le_greatest : present ≤ greatest) :
    IsGreatest ((fun value => |value - present|) '' values)
      (max (present - least) (greatest - present)) := by
  constructor
  · rcases le_total (greatest - present) (present - least) with le | le
    · rw [max_eq_left le]
      exact ⟨least, isLeast.1,
        (abs_sub_comm least present).trans (abs_of_nonneg (sub_nonneg.mpr least_le))⟩
    · rw [max_eq_right le]
      exact ⟨greatest, isGreatest.1, abs_of_nonneg (sub_nonneg.mpr le_greatest)⟩
  · rintro _ ⟨value, hvalue, rfl⟩
    rw [max_comm]
    exact abs_sub_le_max_sub (isLeast.2 hvalue) (isGreatest.2 hvalue) present

namespace EvidenceHorizon

/-! ## The strengths that further evidence can lead to -/

/-- One minus the credibility is the share of the horizon in the evidence at its end. -/
theorem one_sub_credibility (x : EvidenceHorizon) :
    1 - x.credibility = x.horizon / x.denominator := by
  rw [← toITV_width, ← x.width_add_credibility, toITV_credibility, add_sub_cancel_right]

/-- **The lower end** is the product of the strength and the credibility, also without evidence. -/
theorem lower_eq_strength_mul_credibility (x : EvidenceHorizon) :
    x.lower = x.counts.strength * x.credibility := by
  rcases eq_or_ne x.counts.total 0 with zero | nonzero
  · have none : x.counts.nPlus = 0 := by
      have := x.counts.nPlus_nonneg
      have := x.counts.nMinus_nonneg
      rw [BinaryCounts.total] at zero
      linarith
    rw [lower, credibility, zero, none, zero_div, mul_zero]
  · rw [lower, credibility, ← mul_div_assoc, x.counts.strength_mul_total nonzero]

/-- **The upper end** exceeds the lower end by one minus the credibility. -/
theorem upper_eq_strength_mul_credibility_add (x : EvidenceHorizon) :
    x.upper = x.counts.strength * x.credibility + (1 - x.credibility) := by
  rw [← lower_eq_strength_mul_credibility, one_sub_credibility, lower, upper, add_div]

/-- The strengths that are possible after further evidence of weight at most the horizon. -/
def futureStrengths (x : EvidenceHorizon) : Set ℝ :=
  {strength | ∃ further : BinaryCounts,
    further.total ≤ x.horizon ∧ (x.counts.add further).strength = strength}

/-- **The interval is exact**: it consists of the strengths that are possible after further
evidence of weight at most the horizon. -/
theorem futureStrengths_eq_Icc (x : EvidenceHorizon) :
    x.futureStrengths = Set.Icc x.lower x.upper := by
  have hpos := x.counts.nPlus_nonneg
  have hneg := x.counts.nMinus_nonneg
  have hhorizon := x.horizon_pos
  have hdenominator := x.denominator_pos
  ext strength
  constructor
  · rintro ⟨further, bounded, rfl⟩
    have fpos := further.nPlus_nonneg
    have fneg := further.nMinus_nonneg
    rw [BinaryCounts.strength, BinaryCounts.add_total]
    simp only [BinaryCounts.total, BinaryCounts.add, lower, upper, denominator] at *
    rcases (by positivity : 0 ≤ x.counts.nPlus + x.counts.nMinus +
      (further.nPlus + further.nMinus)).eq_or_lt with zero | positive
    · rw [← zero, div_zero]
      have : x.counts.nPlus = 0 := by linarith
      exact ⟨by rw [this, zero_div], by positivity⟩
    · constructor
      · rw [div_le_div_iff₀ hdenominator positive]
        nlinarith [mul_nonneg hpos (sub_nonneg.mpr bounded), mul_nonneg fpos hdenominator.le]
      · rw [div_le_div_iff₀ positive hdenominator]
        nlinarith [mul_nonneg hpos fneg, mul_nonneg hhorizon.le fneg,
          mul_nonneg hneg (sub_nonneg.mpr bounded), mul_nonneg hneg fneg]
  · rintro ⟨lower_le, le_upper⟩
    rw [lower, div_le_iff₀ hdenominator] at lower_le
    rw [upper, le_div_iff₀ hdenominator] at le_upper
    refine ⟨⟨strength * x.denominator - x.counts.nPlus,
      x.horizon - (strength * x.denominator - x.counts.nPlus), by linarith, by linarith⟩, ?_, ?_⟩
    · rw [BinaryCounts.total]
      linarith
    · rw [BinaryCounts.strength, BinaryCounts.add_total, div_eq_iff]
      · simp only [BinaryCounts.total, BinaryCounts.add, denominator]
        ring
      · simp only [BinaryCounts.total]
        rw [denominator, BinaryCounts.total] at hdenominator
        linarith

theorem isLeast_futureStrengths (x : EvidenceHorizon) : IsLeast x.futureStrengths x.lower := by
  rw [futureStrengths_eq_Icc]
  exact isLeast_Icc x.toITV.lower_le_upper

theorem isGreatest_futureStrengths (x : EvidenceHorizon) :
    IsGreatest x.futureStrengths x.upper := by
  rw [futureStrengths_eq_Icc]
  exact isGreatest_Icc x.toITV.lower_le_upper

/-- The present strength is possible, since there may be no further evidence. -/
theorem strength_mem_futureStrengths (x : EvidenceHorizon) :
    x.counts.strength ∈ x.futureStrengths :=
  ⟨⟨0, 0, le_rfl, le_rfl⟩, by simpa using x.horizon_pos.le, by
    simp [BinaryCounts.add, BinaryCounts.strength]⟩

/-- The present strength lies in the interval. -/
theorem strength_mem_Icc (x : EvidenceHorizon) : x.counts.strength ∈ Set.Icc x.lower x.upper :=
  x.futureStrengths_eq_Icc ▸ x.strength_mem_futureStrengths

/-- The distance from the strength to the farther end of the interval. -/
theorem max_strength_sub_lower_upper_sub_strength (x : EvidenceHorizon) :
    max (x.counts.strength - x.lower) (x.upper - x.counts.strength) =
      max x.counts.strength (1 - x.counts.strength) * (1 - x.credibility) := by
  have width : 0 ≤ 1 - x.credibility := sub_nonneg.mpr x.toITV.credibility_in_unit.2
  rw [max_mul_of_nonneg _ _ width, upper_eq_strength_mul_credibility_add,
    lower_eq_strength_mul_credibility]
  congr 1 <;> ring

/-- **The largest change of the strength.** When the two ends of the interval are the least and the
greatest of the strengths that can follow, as for `futureStrengths`, the largest change is
`max s (1 - s) * (1 - c)`. -/
theorem isGreatest_strength_change (x : EvidenceHorizon) {strengths : Set ℝ}
    (isLeast : IsLeast strengths x.lower) (isGreatest : IsGreatest strengths x.upper) :
    IsGreatest ((fun strength => |strength - x.counts.strength|) '' strengths)
      (max x.counts.strength (1 - x.counts.strength) * (1 - x.credibility)) := by
  rw [← max_strength_sub_lower_upper_sub_strength]
  exact isGreatest_abs_sub isLeast isGreatest x.strength_mem_Icc.1 x.strength_mem_Icc.2

/-- **One minus the credibility bounds every change**: two strengths in the interval, in particular
the present one and one that further evidence leads to, differ by at most `1 - c`. -/
theorem abs_sub_le_one_sub_credibility (x : EvidenceHorizon) {first second : ℝ}
    (hfirst : first ∈ Set.Icc x.lower x.upper) (hsecond : second ∈ Set.Icc x.lower x.upper) :
    |first - second| ≤ 1 - x.credibility := by
  have width : 1 - x.credibility = x.upper - x.lower := by
    rw [upper_eq_strength_mul_credibility_add, lower_eq_strength_mul_credibility,
      add_sub_cancel_left]
  rw [width]
  exact Real.dist_le_of_mem_Icc hfirst hsecond

/-- **A threshold is settled** by the present evidence, whatever further evidence of weight at most
the horizon follows, exactly when it is at most the lower end or above the upper end. -/
theorem threshold_settled_iff (x : EvidenceHorizon) (threshold : ℝ) :
    (∀ strength ∈ x.futureStrengths,
      (threshold ≤ strength ↔ threshold ≤ x.counts.strength)) ↔
        threshold ≤ x.lower ∨ x.upper < threshold :=
  threshold_constant_iff x.isLeast_futureStrengths x.isGreatest_futureStrengths
    x.strength_mem_futureStrengths threshold

end EvidenceHorizon

end Mettapedia.PLN.TruthValues.EvidenceHorizonInterval
