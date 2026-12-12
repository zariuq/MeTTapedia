module

public import Mathlib.Tactic
public import Mettapedia.PLN.Evidence.BinaryEvidence
public import Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions

@[expose] public section

namespace Mettapedia.PLN.Evidence.NuEvidenceQuantaleBridge

open Mettapedia.PLN.Evidence
open Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions
open scoped ENNReal

/-!
# nuPLN: BinaryEvidence-Quantale <-> MeTTa Truth-Value Bridge

This file connects the numerical truth-value formulas mirrored from
`lib_pln.metta` with the `BinaryEvidence` semantics (`BinaryEvidence.lean`)
that interprets truth values as positive/negative evidence counts:

- **Revision = evidence addition (`hplus`)**: under a fixed prior parameter
  `κ ∈ (0, ∞)` and strengths `s ∈ [0, 1]`, weight-sum revision
  (`truthRevisionCorrected`) agrees identically with `BinaryEvidence.toTV κ`
  after mapping STVs to evidence and adding (`truthRevision_eq_toTV_hplus`).
- **Induction/abduction confidence = weight-space minimum**: taking `min` in
  evidence-weight space (`w2c (min (c2w c1) (c2w c2))`) equals the minimum of
  capped confidences and avoids the historical double-damping bug.

## References

- B. Goertzel, M. Iklé, I. F. Goertzel, and A. Heljakka, *Probabilistic Logic
  Networks: A Comprehensive Framework for Uncertain Inference*, Springer (2009),
  Ch. 2 & Ch. 5 (strength–confidence representation, weight transform
  `w = c / (1 - c)`, revision, and induction/abduction confidence).
- P. Walley, *Inferences from Multinomial Data: Learning About a Bag of
  Marbles*, Journal of the Royal Statistical Society Series B 58(1) (1996),
  3–57 (prior strength parameter `κ` and evidence-to-confidence scaling).
-/

namespace Bridge

/-- Convert a MeTTa-style truth value to BinaryEvidence by interpreting confidence via the capped
weight transform `w = c/(1-c)` (with a fixed prior parameter `κ`). -/
noncomputable def TV.toEvidence (κ : ℝ≥0∞) (t : TV) : BinaryEvidence :=
  BinaryEvidence.ofSTV (κ := κ) t.s (capConf t.c) (capConf_lt_one t.c)

/-- View BinaryEvidence as a MeTTa-style truth value `(strength, confidence)` in `ℝ`. -/
noncomputable def BinaryEvidence.toTV (κ : ℝ≥0∞) (e : BinaryEvidence) : TV :=
  ⟨(BinaryEvidence.toStrength e).toReal, (BinaryEvidence.toConfidence (κ := κ) e).toReal⟩

/-- The `ENNReal` evidence weight `capConf c / (1 - capConf c)` associated with confidence `c`. -/
private noncomputable def weightE (c : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (capConf c) / ENNReal.ofReal (1 - capConf c)

private theorem weightE_ne_top (c : ℝ) : weightE c ≠ ⊤ := by
  apply ENNReal.div_ne_top ENNReal.ofReal_ne_top
  have hpos : 0 < 1 - capConf c := sub_pos.mpr (capConf_lt_one c)
  exact (ENNReal.ofReal_pos.mpr hpos).ne'

private theorem weightE_toReal (c : ℝ) : (weightE c).toReal = c2w c := by
  have hden0 : 0 ≤ 1 - capConf c := sub_nonneg.mpr (le_of_lt (capConf_lt_one c))
  simp [weightE, c2w, ENNReal.toReal_ofReal (capConf_nonneg c), ENNReal.toReal_ofReal hden0]

/-- The `BinaryEvidence.ofSTV` "total evidence" matches the intended `κ * c / (1-c)` when
`s ∈ [0,1]`. This makes confidence independent of strength, as in the PLN book formulas. -/
theorem toEvidence_total (κ : ℝ≥0∞) (t : TV) (hs0 : 0 ≤ t.s) (hs1 : t.s ≤ 1) :
    (TV.toEvidence κ t).total =
      κ * ENNReal.ofReal (capConf t.c) / ENNReal.ofReal (1 - capConf t.c) := by
  simp only [TV.toEvidence, BinaryEvidence.ofSTV, BinaryEvidence.total]
  rw [← add_mul, ← ENNReal.ofReal_add hs0 (sub_nonneg.mpr hs1)]
  simp

private theorem toEvidence_add_total (κ : ℝ≥0∞) (t1 t2 : TV)
    (hs1 : 0 ≤ t1.s) (hs1' : t1.s ≤ 1) (hs2 : 0 ≤ t2.s) (hs2' : t2.s ≤ 1) :
    (TV.toEvidence κ t1 + TV.toEvidence κ t2).total = κ * (weightE t1.c + weightE t2.c) := by
  have htot_add : (TV.toEvidence κ t1 + TV.toEvidence κ t2).total =
      (TV.toEvidence κ t1).total + (TV.toEvidence κ t2).total := by
    simp [BinaryEvidence.total, BinaryEvidence.hplus_def, add_assoc, add_comm, add_left_comm]
  rw [htot_add, toEvidence_total κ t1 hs1 hs1', toEvidence_total κ t2 hs2 hs2', mul_add]
  simp [weightE, mul_div_assoc]

private theorem toEvidence_add_pos (κ : ℝ≥0∞) (t1 t2 : TV) :
    (TV.toEvidence κ t1 + TV.toEvidence κ t2).pos =
      κ * (ENNReal.ofReal t1.s * weightE t1.c + ENNReal.ofReal t2.s * weightE t2.c) := by
  simp [TV.toEvidence, BinaryEvidence.ofSTV, BinaryEvidence.hplus_def, weightE,
    mul_add, mul_left_comm, mul_div_assoc]

/-- `w2c` is just `w/(w+1)` when `w ≥ 0` (the `max 0` branch is inactive). -/
theorem w2c_eq_div_of_nonneg (w : ℝ) (hw : 0 ≤ w) : w2c w = w / (w + 1) := by
  simp [w2c, hw]

/-- The weight transform `c2w` is always nonnegative (because we cap to `[0, MAX_CONF]`). -/
theorem c2w_nonneg (c : ℝ) : 0 ≤ c2w c :=
  div_nonneg (capConf_nonneg c) (sub_nonneg.mpr (le_of_lt (capConf_lt_one c)))

/-- Corrected revision interface used by the evidence bridge. This is the
weight-sum / `w2c` view justified by BinaryEvidence addition, without the
upstream-main confidence floor clamp. -/
noncomputable def truthRevisionCorrected (t1 t2 : TV) : TV :=
  let w1 := c2w t1.c
  let w2 := c2w t2.c
  let w := w1 + w2
  let f := safeDiv (w1 * t1.s + w2 * t2.s) w
  let c := w2c w
  ⟨min 1 f, min 1 c⟩

/-- Revision confidence agrees with `BinaryEvidence.toConfidence` after mapping STVs to evidence and
adding, assuming a single finite `κ`. -/
theorem truthRevision_conf_eq_toConfidence
    (κ : ℝ≥0∞) (hκ0 : κ ≠ 0) (hκT : κ ≠ ⊤)
    (t1 t2 : TV)
    (hs1 : 0 ≤ t1.s) (hs1' : t1.s ≤ 1)
    (hs2 : 0 ≤ t2.s) (hs2' : t2.s ≤ 1) :
    (truthRevisionCorrected t1 t2).c =
      (BinaryEvidence.toConfidence (κ := κ) (TV.toEvidence κ t1 + TV.toEvidence κ t2)).toReal := by
  set wE : ℝ≥0∞ := weightE t1.c + weightE t2.c
  have hwE_ne_top : wE ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨weightE_ne_top t1.c, weightE_ne_top t2.c⟩
  have hwE_toReal : wE.toReal = c2w t1.c + c2w t2.c := by
    simpa [wE, weightE_toReal] using ENNReal.toReal_add (weightE_ne_top t1.c) (weightE_ne_top t2.c)
  have hwE1_toReal : (wE + 1).toReal = c2w t1.c + c2w t2.c + 1 := by
    simpa [hwE_toReal] using ENNReal.toReal_add hwE_ne_top ENNReal.one_ne_top
  have hconf : BinaryEvidence.toConfidence (κ := κ) (TV.toEvidence κ t1 + TV.toEvidence κ t2) =
      wE / (wE + 1) := by
    unfold BinaryEvidence.toConfidence
    rw [toEvidence_add_total κ t1 t2 hs1 hs1' hs2 hs2']
    have hden : κ * wE + κ = κ * (wE + 1) := by rw [mul_add κ wE 1, mul_one]
    rw [hden, ENNReal.mul_div_mul_left wE (wE + 1) hκ0 hκT]
  have hw_nonneg : 0 ≤ c2w t1.c + c2w t2.c := add_nonneg (c2w_nonneg t1.c) (c2w_nonneg t2.c)
  have hmin : min 1 ((c2w t1.c + c2w t2.c) / (c2w t1.c + c2w t2.c + 1)) =
      (c2w t1.c + c2w t2.c) / (c2w t1.c + c2w t2.c + 1) :=
    min_eq_right ((div_le_one (by linarith)).mpr (by linarith))
  simp [truthRevisionCorrected, hconf, ENNReal.toReal_div, hwE_toReal, hwE1_toReal,
    w2c_eq_div_of_nonneg _ hw_nonneg, hmin]

/-- Revision strength agrees with `BinaryEvidence.toStrength` after mapping STVs to evidence and adding,
assuming a single finite `κ` and strengths in `[0,1]`. -/
theorem truthRevision_strength_eq_toStrength
    (κ : ℝ≥0∞) (hκ0 : κ ≠ 0) (hκT : κ ≠ ⊤)
    (t1 t2 : TV)
    (hs1 : 0 ≤ t1.s) (hs1' : t1.s ≤ 1)
    (hs2 : 0 ≤ t2.s) (hs2' : t2.s ≤ 1) :
    (truthRevisionCorrected t1 t2).s =
      (BinaryEvidence.toStrength (TV.toEvidence κ t1 + TV.toEvidence κ t2)).toReal := by
  set w1 : ℝ := c2w t1.c
  set w2 : ℝ := c2w t2.c
  set w : ℝ := w1 + w2
  have hw1 : 0 ≤ w1 := c2w_nonneg t1.c
  have hw2 : 0 ≤ w2 := c2w_nonneg t2.c
  have hw : 0 ≤ w := add_nonneg hw1 hw2
  have hf_le : safeDiv (w1 * t1.s + w2 * t2.s) w ≤ 1 := by
    by_cases hwpos : 0 < w
    · simp only [safeDiv, hwpos, ite_true]
      rw [div_le_one hwpos]
      nlinarith
    · simp [safeDiv, le_antisymm (le_of_not_gt hwpos) hw]
  have lhs : (truthRevisionCorrected t1 t2).s = safeDiv (w1 * t1.s + w2 * t2.s) w := by
    simp [truthRevisionCorrected, w1, w2, w, min_eq_right hf_le]
  set wE : ℝ≥0∞ := weightE t1.c + weightE t2.c
  have hwE_ne_top : wE ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨weightE_ne_top t1.c, weightE_ne_top t2.c⟩
  have hwE_toReal : wE.toReal = w := by
    simpa [wE, w, w1, w2, weightE_toReal] using
      ENNReal.toReal_add (weightE_ne_top t1.c) (weightE_ne_top t2.c)
  have htotSum := toEvidence_add_total κ t1 t2 hs1 hs1' hs2 hs2'
  have hposSum := toEvidence_add_pos κ t1 t2
  rw [lhs]
  by_cases htotal0 : (TV.toEvidence κ t1 + TV.toEvidence κ t2).total = 0
  · have hwE0 : wE = 0 := (mul_eq_zero.mp (htotSum ▸ htotal0)).resolve_left hκ0
    have hw0 : w = 0 := by simpa [hwE0] using hwE_toReal.symm
    simp [safeDiv, hw0, BinaryEvidence.toStrength, htotal0]
  · have hw_ne0 : w ≠ 0 := fun hw0 =>
      htotal0 (by
        have hz := (ENNReal.toReal_eq_zero_iff wE).mp (hwE_toReal.trans hw0)
        rw [htotSum]
        change κ * wE = 0
        rw [hz.resolve_right hwE_ne_top, mul_zero])
    have hwpos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw_ne0)
    have hratio : (TV.toEvidence κ t1 + TV.toEvidence κ t2).pos /
        (TV.toEvidence κ t1 + TV.toEvidence κ t2).total =
        (ENNReal.ofReal t1.s * weightE t1.c + ENNReal.ofReal t2.s * weightE t2.c) / wE := by
      rw [hposSum, htotSum, ENNReal.mul_div_mul_left _ _ hκ0 hκT]
    have hnum_toReal :
        (ENNReal.ofReal t1.s * weightE t1.c + ENNReal.ofReal t2.s * weightE t2.c).toReal =
          t1.s * w1 + t2.s * w2 := by
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (weightE_ne_top t1.c))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (weightE_ne_top t2.c)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs1,
          ENNReal.toReal_ofReal hs2, weightE_toReal, weightE_toReal]
    simp only [safeDiv, hwpos, ite_true, BinaryEvidence.toStrength, htotal0, ite_false,
      hratio, ENNReal.toReal_div, hnum_toReal, hwE_toReal]
    ring

/-- Full bridge: revision in MeTTa view equals evidence aggregation under a single `κ`. -/
theorem truthRevision_eq_toTV_hplus
    (κ : ℝ≥0∞) (hκ0 : κ ≠ 0) (hκT : κ ≠ ⊤)
    (t1 t2 : TV)
    (hs1 : 0 ≤ t1.s) (hs1' : t1.s ≤ 1)
    (hs2 : 0 ≤ t2.s) (hs2' : t2.s ≤ 1) :
    truthRevisionCorrected t1 t2 = BinaryEvidence.toTV κ (TV.toEvidence κ t1 + TV.toEvidence κ t2) := by
  have hs := truthRevision_strength_eq_toStrength κ hκ0 hκT t1 t2 hs1 hs1' hs2 hs2'
  have hc := truthRevision_conf_eq_toConfidence κ hκ0 hκT t1 t2 hs1 hs1' hs2 hs2'
  rw [← TV.eta (truthRevisionCorrected t1 t2), hs, hc]
  rfl

end Bridge

/-!
## Bridge: Induction/Abduction Confidence = Weight-Space Minimum

The induction and abduction rules use `conf_out = w2c (min (c2w c1) (c2w c2))`:
taking `min` in evidence-weight space selects the premise with less total
evidence and equals `min (capConf c1) (capConf c2)`.
-/

namespace InductionAbductionBridge

open Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions
open Mettapedia.PLN.Evidence
open Bridge

/-- The weight transform `w = c/(1-c)` is monotone on [0, MAX_CONF].
    More confidence → more weight. -/
theorem c2w_monotone_on_capped (c1 c2 : ℝ) (h : capConf c1 ≤ capConf c2) :
    c2w c1 ≤ c2w c2 := by
  unfold c2w
  rw [div_le_div_iff₀ (sub_pos.mpr (capConf_lt_one c1)) (sub_pos.mpr (capConf_lt_one c2))]
  nlinarith [capConf_nonneg c1]

/-- Capped confidence is idempotent for values already in range. -/
theorem capConf_of_capConf (c : ℝ) : capConf (capConf c) = capConf c := by
  have h1 : 0 ≤ capConf c := capConf_nonneg c
  have h2 : capConf c ≤ MAX_CONF := by
    unfold capConf MAX_CONF
    exact max_le (by norm_num) (min_le_right _ _)
  change max 0 (min (capConf c) MAX_CONF) = capConf c
  rw [min_eq_left h2, max_eq_right h1]

/-- The confidence output of induction/abduction equals the minimum of capped input confidences. -/
theorem inductionAbduction_conf_eq_min_capped (c1 c2 : ℝ) :
    w2c (min (c2w c1) (c2w c2)) = min (capConf c1) (capConf c2) :=
  Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.w2c_min_c2w c1 c2

/-- Taking min in weight-space preserves the ordering: whichever has lower capped confidence
    also has lower weight. -/
theorem min_c2w_eq_c2w_min_capConf (c1 c2 : ℝ) :
    min (c2w c1) (c2w c2) = c2w (if capConf c1 ≤ capConf c2 then c1 else c2) := by
  split_ifs with h
  · exact min_eq_left (c2w_monotone_on_capped c1 c2 h)
  · exact min_eq_right (c2w_monotone_on_capped c2 c1 (le_of_not_ge h))

/-- The induction/abduction confidence is at most the minimum of input confidences
    when both inputs are non-negative. This is the "conservative" property: the
    conclusion is never more confident than the weakest premise. -/
theorem inductionAbduction_conf_le_min (c1 c2 : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    w2c (min (c2w c1) (c2w c2)) ≤ min c1 c2 := by
  have hle : ∀ c, 0 ≤ c → capConf c ≤ c := fun c hc =>
    max_le hc (min_le_left c MAX_CONF)
  rw [inductionAbduction_conf_eq_min_capped]
  exact min_le_min (hle c1 hc1) (hle c2 hc2)

/-- For BinaryEvidence with prior `κ`, weight = total / κ when confidence < MAX_CONF. -/
theorem weight_eq_total_div_prior (κ : ℝ≥0∞) (e : BinaryEvidence) (hκ0 : κ ≠ 0) (hκT : κ ≠ ⊤)
    (_he0 : e.total ≠ 0) (heT : e.total ≠ ⊤)
    (hconf_lt_max : (e.total / (e.total + κ)).toReal < MAX_CONF) :
    ENNReal.toReal (e.total / κ) =
      c2w (BinaryEvidence.toConfidence (κ := κ) e).toReal := by
  unfold BinaryEvidence.toConfidence c2w capConf
  have htotκ_ne_zero : e.total + κ ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hκ0) le_add_self)
  have htotκ_ne_top : e.total + κ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨heT, hκT⟩
  have htotκ_pos : 0 < (e.total + κ).toReal := ENNReal.toReal_pos htotκ_ne_zero htotκ_ne_top
  have hκ_pos : 0 < κ.toReal := ENNReal.toReal_pos hκ0 hκT
  have hcap : max 0 (min (e.total / (e.total + κ)).toReal MAX_CONF) =
      (e.total / (e.total + κ)).toReal := by
    rw [min_eq_left (le_of_lt hconf_lt_max), max_eq_right ENNReal.toReal_nonneg]
  rw [hcap, ENNReal.toReal_div, ENNReal.toReal_div]
  have hsum : (e.total + κ).toReal = e.total.toReal + κ.toReal := ENNReal.toReal_add heT hκT
  have h1_sub : 1 - e.total.toReal / (e.total + κ).toReal = κ.toReal / (e.total + κ).toReal := by
    rw [one_sub_div htotκ_pos.ne', hsum]; ring
  dsimp only
  rw [h1_sub]
  field_simp [htotκ_pos.ne', hκ_pos.ne']

/-- The weight-space minimum semantically corresponds to taking the premise with
    less total evidence as the limiting factor. -/
theorem weight_min_is_limiting_evidence (c1 c2 : ℝ) (h : capConf c1 ≤ capConf c2) :
    w2c (min (c2w c1) (c2w c2)) = capConf c1 := by
  rw [inductionAbduction_conf_eq_min_capped, min_eq_left h]

end InductionAbductionBridge

end Mettapedia.PLN.Evidence.NuEvidenceQuantaleBridge
