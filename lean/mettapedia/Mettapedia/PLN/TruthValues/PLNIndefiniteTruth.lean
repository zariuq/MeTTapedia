module

public import Mettapedia.PLN.Evidence.BinaryEvidence
public import Mettapedia.PLN.Bridges.ProbabilityTheory.EvidenceBeta
public import Mettapedia.PLN.Evidence.EvidenceClass
public import Mettapedia.PLN.TruthValues.PLNConfidenceWeight
public import Mettapedia.PLN.TruthValues.PLNWeightTV
public import KnuthSkilling.Additive.Main

/-!
# Indefinite Truth Values: Core PLN Record and Constructor Semantics

Implements the core PLN `IndefiniteTruthValue` record `<lower, upper, credibility>`
(Goertzel et al., *Probabilistic Logic Networks*, Springer 2009), together with
explicit constructors supplying endpoint semantics (Walley's Imprecise Dirichlet
Model, *Statistical Reasoning with Imprecise Probabilities*, Chapman & Hall 1991;
Bayesian Beta credible intervals; Kyburg, *Higher Order Probabilities and
Vagueness*, 1988; Knuth, *Deriving Laws from Ordering Relations*, 2003).

For the generic `ITV` record, `width = upper - lower` and `credibility` are
independent coordinates (`generic_width_does_not_determine_credibility`,
`generic_credibility_does_not_determine_width`). Selected semantics may impose
additional laws: Walley IDM predictive intervals satisfy `width + credibility = 1`
(`fromWalleyIDMPredictive_width_add_credibility`), while Bayesian credible
intervals keep credibility fixed by the evidence concentration `w / (w + κ)`
independently of the credible-interval backend and level
(`fromBayesCredibleWithBackend_credibility_independent_of_backend_level`).
-/

@[expose] public section

namespace Mettapedia.PLN.TruthValues.PLNIndefiniteTruth

open Mettapedia.PLN.Evidence
open Mettapedia.PLN.Bridges.ProbabilityTheory.EvidenceBeta
open Mettapedia.PLN.Evidence.EvidenceClass
open Mettapedia.PLN.TruthValues.PLNWeightTV

/-! ## The ITV Structure -/

/-- Indefinite Truth Value `<lower, upper, credibility>`.

`lower`/`upper` are interval endpoints whose interpretation is supplied by the
constructor (Walley lower/upper probabilities, Bayesian credible endpoints, or
frequentist coverage endpoints), while `credibility` tracks evidence
accumulation/concentration independently of interval width unless a particular
constructor semantics couples them. -/
structure ITV where
  lower : ℝ
  upper : ℝ
  credibility : ℝ
  lower_le_upper : lower ≤ upper
  lower_in_unit : lower ∈ Set.Icc 0 1
  upper_in_unit : upper ∈ Set.Icc 0 1
  credibility_in_unit : credibility ∈ Set.Icc 0 1

namespace ITV

open Mettapedia.PLN.TruthValues.PLNWeightTV

/-! ## Basic Properties -/

/-- Derived point strength estimate (midpoint of interval). -/
noncomputable def strength (itv : ITV) : ℝ := (itv.lower + itv.upper) / 2

/-- Derived interval width (epistemic uncertainty). -/
noncomputable def width (itv : ITV) : ℝ := itv.upper - itv.lower

/-- Strength is in `[0, 1]`. -/
theorem strength_in_unit (itv : ITV) : itv.strength ∈ Set.Icc 0 1 := by
  unfold strength
  constructor <;> linarith [itv.lower_in_unit.1, itv.lower_in_unit.2, itv.upper_in_unit.1, itv.upper_in_unit.2]

/-- Width is non-negative. -/
theorem width_nonneg (itv : ITV) : 0 ≤ itv.width := by
  unfold width; linarith [itv.lower_le_upper]

/-- Width is at most `1`. -/
theorem width_le_one (itv : ITV) : itv.width ≤ 1 := by
  unfold width; linarith [itv.lower_in_unit.1, itv.upper_in_unit.2]

/-- A full-width ITV with arbitrary credibility in `[0, 1]`. -/
def fullWidthWithCredibility (c : ℝ) (hc : c ∈ Set.Icc 0 1) : ITV where
  lower := 0
  upper := 1
  credibility := c
  lower_le_upper := by norm_num
  lower_in_unit := by norm_num
  upper_in_unit := by norm_num
  credibility_in_unit := hc

@[simp] theorem fullWidthWithCredibility_width (c : ℝ) (hc : c ∈ Set.Icc 0 1) :
    (fullWidthWithCredibility c hc).width = 1 := by
  simp [fullWidthWithCredibility, width]

@[simp] theorem fullWidthWithCredibility_credibility (c : ℝ) (hc : c ∈ Set.Icc 0 1) :
    (fullWidthWithCredibility c hc).credibility = c := rfl

/-- A degenerate interval at point `p` with arbitrary credibility in `[0, 1]`. -/
def pointWithCredibility (p c : ℝ) (hp : p ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) : ITV where
  lower := p
  upper := p
  credibility := c
  lower_le_upper := le_rfl
  lower_in_unit := hp
  upper_in_unit := hp
  credibility_in_unit := hc

@[simp] theorem pointWithCredibility_width
    (p c : ℝ) (hp : p ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) :
    (pointWithCredibility p c hp hc).width = 0 := by
  simp [pointWithCredibility, width]

@[simp] theorem pointWithCredibility_credibility
    (p c : ℝ) (hp : p ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1) :
    (pointWithCredibility p c hp hc).credibility = c := rfl

/-- Generic ITVs do not determine credibility from interval width alone:
there are two ITVs with the same width and different credibility. -/
theorem generic_width_does_not_determine_credibility :
    ∃ itv₀ itv₁ : ITV, itv₀.width = itv₁.width ∧ itv₀.credibility ≠ itv₁.credibility :=
  ⟨fullWidthWithCredibility 0 (by norm_num), fullWidthWithCredibility 1 (by norm_num), by simp⟩

/-- Generic ITVs also do not determine interval width from credibility alone. -/
theorem generic_credibility_does_not_determine_width :
    ∃ itv₀ itv₁ : ITV, itv₀.credibility = itv₁.credibility ∧ itv₀.width ≠ itv₁.width :=
  ⟨fullWidthWithCredibility (1 / 2) (by norm_num),
   pointWithCredibility 0 (1 / 2) (by norm_num) (by norm_num), by simp⟩

/-! ## Construction from BinaryEvidence -/

/-- Construct ITV from `BinaryEvidence` via Bayesian Beta credible interval backend. -/
noncomputable def fromBayesCredibleWithBackend
    (backend : CredibleIntervalBackend) (e : BinaryEvidence) (ctx : BinaryContext)
    (level : ℝ) (hlevel : 0 < level ∧ level < 1) : ITV :=
  let α_safe := max 0.5 (ctx.α₀.toReal + e.pos.toReal)
  let β_safe := max 0.5 (ctx.β₀.toReal + e.neg.toReal)
  have hα : 0 < α_safe := lt_max_iff.mpr (Or.inl (by norm_num))
  have hβ : 0 < β_safe := lt_max_iff.mpr (Or.inl (by norm_num))
  let ci := betaCredibleInterval backend α_safe β_safe level hα hβ hlevel
  let cred := BinaryEvidence.toConfidence (ctx.α₀ + ctx.β₀) e
  { lower := ci.lower
    upper := ci.upper
    credibility := cred.toReal
    lower_le_upper := ci.lower_le_upper
    lower_in_unit := ⟨ci.lower_nonneg, ci.lower_le_upper.trans ci.upper_le_one⟩
    upper_in_unit := ⟨ci.lower_nonneg.trans ci.lower_le_upper, ci.upper_le_one⟩
    credibility_in_unit := ⟨ENNReal.toReal_nonneg, by
      unfold cred BinaryEvidence.toConfidence
      apply ENNReal.toReal_le_of_le_ofReal (by norm_num : (0 : ℝ) ≤ 1)
      apply ENNReal.div_le_of_le_mul
      simp⟩ }

@[simp] theorem fromBayesCredibleWithBackend_credibility
    (backend : CredibleIntervalBackend) (e : BinaryEvidence) (ctx : BinaryContext)
    (level : ℝ) (hlevel : 0 < level ∧ level < 1) :
    (fromBayesCredibleWithBackend backend e ctx level hlevel).credibility =
      (BinaryEvidence.toConfidence (ctx.α₀ + ctx.β₀) e).toReal := by
  simp [fromBayesCredibleWithBackend]

/-- In this model, the Bayesian ITV credibility coordinate is fixed by the
evidence concentration and prior sample size, independent of interval backend
and level. -/
theorem fromBayesCredibleWithBackend_credibility_independent_of_backend_level
    (backend₁ backend₂ : CredibleIntervalBackend) (e : BinaryEvidence) (ctx : BinaryContext)
    (level₁ level₂ : ℝ) (hlevel₁ : 0 < level₁ ∧ level₁ < 1) (hlevel₂ : 0 < level₂ ∧ level₂ < 1) :
    (fromBayesCredibleWithBackend backend₁ e ctx level₁ hlevel₁).credibility =
      (fromBayesCredibleWithBackend backend₂ e ctx level₂ hlevel₂).credibility := by
  simp

/-- Construct ITV from `BinaryEvidence` via Bayesian Beta credible interval using normal approximation. -/
noncomputable def fromBayesCredibleNormalApprox (e : BinaryEvidence) (ctx : BinaryContext)
    (level : ℝ) (hlevel : 0 < level ∧ level < 1) : ITV :=
  fromBayesCredibleWithBackend .normalApprox e ctx level hlevel

/-- Construct ITV from `BinaryEvidence` via Bayesian Beta credible interval using the exact-invCDF backend. -/
noncomputable def fromBayesCredibleExactInvCDF (e : BinaryEvidence) (ctx : BinaryContext)
    (level : ℝ) (hlevel : 0 < level ∧ level < 1) : ITV :=
  fromBayesCredibleWithBackend .exactInvCDF e ctx level hlevel

/-- Construct ITV at 95% Bayesian credible-interval level. -/
noncomputable def fromBayesCredible95 (e : BinaryEvidence) (ctx : BinaryContext) : ITV :=
  fromBayesCredibleNormalApprox e ctx 0.95 ⟨by norm_num, by norm_num⟩

/-- Construct ITV at 90% Bayesian credible-interval level. -/
noncomputable def fromBayesCredible90 (e : BinaryEvidence) (ctx : BinaryContext) : ITV :=
  fromBayesCredibleNormalApprox e ctx 0.90 ⟨by norm_num, by norm_num⟩

/-- Construct ITV at 95% Bayesian credible-interval level using the exact-invCDF backend. -/
noncomputable def fromBayesCredible95ExactInvCDF (e : BinaryEvidence) (ctx : BinaryContext) : ITV :=
  fromBayesCredibleExactInvCDF e ctx 0.95 ⟨by norm_num, by norm_num⟩

/-- Construct ITV at 90% Bayesian credible-interval level using the exact-invCDF backend. -/
noncomputable def fromBayesCredible90ExactInvCDF (e : BinaryEvidence) (ctx : BinaryContext) : ITV :=
  fromBayesCredibleExactInvCDF e ctx 0.90 ⟨by norm_num, by norm_num⟩

theorem walley_denom_pos (e : BinaryEvidence) {s : ℝ} (hs : 0 < s) :
    0 < e.pos.toReal + e.neg.toReal + s := by
  have h1 : 0 ≤ e.pos.toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ e.neg.toReal := ENNReal.toReal_nonneg
  linarith

/-- Construct ITV from `BinaryEvidence` via Walley's IDM predictive bounds:
`lower = n⁺ / (n⁺ + n⁻ + s)`, `upper = (n⁺ + s) / (n⁺ + n⁻ + s)`, and
precision proxy `credibility = (n⁺ + n⁻) / (n⁺ + n⁻ + s)`. -/
noncomputable def fromWalleyIDMPredictive (e : BinaryEvidence) (s : ℝ) (hs : 0 < s) : ITV :=
  let n_pos := e.pos.toReal
  let n_neg := e.neg.toReal
  let n_total := n_pos + n_neg
  let denom := n_total + s
  have hden : 0 < denom := walley_denom_pos e hs
  have hpos : 0 ≤ n_pos := ENNReal.toReal_nonneg
  have hneg : 0 ≤ n_neg := ENNReal.toReal_nonneg
  have hle : n_pos / denom ≤ (n_pos + s) / denom :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  have hup1 : (n_pos + s) / denom ≤ 1 := (div_le_one hden).2 (by unfold denom n_total; linarith)
  { lower := n_pos / denom
    upper := (n_pos + s) / denom
    credibility := n_total / denom
    lower_le_upper := hle
    lower_in_unit := ⟨div_nonneg hpos hden.le, hle.trans hup1⟩
    upper_in_unit := ⟨div_nonneg (by linarith) hden.le, hup1⟩
    credibility_in_unit := ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by unfold denom; linarith)⟩ }

@[simp] theorem fromWalleyIDMPredictive_lower (e : BinaryEvidence) (s : ℝ) (hs : 0 < s) :
    (fromWalleyIDMPredictive e s hs).lower = e.pos.toReal / (e.pos.toReal + e.neg.toReal + s) := by
  simp [fromWalleyIDMPredictive]

@[simp] theorem fromWalleyIDMPredictive_upper (e : BinaryEvidence) (s : ℝ) (hs : 0 < s) :
    (fromWalleyIDMPredictive e s hs).upper = (e.pos.toReal + s) / (e.pos.toReal + e.neg.toReal + s) := by
  simp [fromWalleyIDMPredictive]

@[simp] theorem fromWalleyIDMPredictive_credibility (e : BinaryEvidence) (s : ℝ) (hs : 0 < s) :
    (fromWalleyIDMPredictive e s hs).credibility =
      (e.pos.toReal + e.neg.toReal) / (e.pos.toReal + e.neg.toReal + s) := by
  simp [fromWalleyIDMPredictive]

theorem fromWalleyIDMPredictive_width_eq (e : BinaryEvidence) (s : ℝ) (hs : 0 < s) :
    (fromWalleyIDMPredictive e s hs).width = s / (e.pos.toReal + e.neg.toReal + s) := by
  unfold ITV.width
  rw [fromWalleyIDMPredictive_upper, fromWalleyIDMPredictive_lower]
  have hden := (walley_denom_pos e hs).ne'
  field_simp [hden]; ring

theorem fromWalleyIDMPredictive_width_add_credibility (e : BinaryEvidence) (s : ℝ) (hs : 0 < s) :
    (fromWalleyIDMPredictive e s hs).width + (fromWalleyIDMPredictive e s hs).credibility = 1 := by
  rw [fromWalleyIDMPredictive_width_eq, fromWalleyIDMPredictive_credibility]
  have hden := (walley_denom_pos e hs).ne'
  field_simp [hden]; ring

/-- Under the ITV midpoint view, the Walley IDM predictive interval has
representative strength `(n⁺ + s/2) / (n⁺ + n⁻ + s)`. -/
theorem fromWalleyIDMPredictive_strength_eq (e : BinaryEvidence) (s : ℝ) (hs : 0 < s) :
    (fromWalleyIDMPredictive e s hs).strength =
      (e.pos.toReal + s / 2) / (e.pos.toReal + e.neg.toReal + s) := by
  unfold ITV.strength
  rw [fromWalleyIDMPredictive_lower, fromWalleyIDMPredictive_upper]
  have hden := (walley_denom_pos e hs).ne'
  field_simp [hden]; ring

/-- Walley's IDM precision proxy is the PLN odds coordinate applied to the total
evidence count with `k = s`. -/
theorem fromWalleyIDMPredictive_credibility_eq_plnOddsCoordinate
    (e : BinaryEvidence) (s : ℝ) (hs : 0 < s) :
    (fromWalleyIDMPredictive e s hs).credibility =
      (Mettapedia.PLN.TruthValues.PLNConfidenceWeight.EvidenceWeightCoordinate.plnOddsCoordinate s hs).encode
        (e.pos.toReal + e.neg.toReal) := by
  rw [fromWalleyIDMPredictive_credibility]
  simp [Mettapedia.PLN.TruthValues.PLNConfidenceWeight.EvidenceWeightCoordinate.plnOddsCoordinate]

theorem fromWalleyIDMPredictive_width_eq_one_sub_credibility
    (e : BinaryEvidence) (s : ℝ) (hs : 0 < s) :
    (fromWalleyIDMPredictive e s hs).width = 1 - (fromWalleyIDMPredictive e s hs).credibility := by
  linarith [fromWalleyIDMPredictive_width_add_credibility e s hs]

/-! ## Conversion to/from WTV -/

theorem c2w_nonneg_of_unit {c : ℝ} (hc : c ∈ Set.Icc 0 1) : 0 ≤ c2w c := by
  unfold c2w
  split_ifs with h
  · exact div_nonneg hc.1 (by linarith)
  · norm_num

theorem c2w_mul_credibility_in_unit (itv1 itv2 : ITV) :
    w2c (c2w itv1.credibility * c2w itv2.credibility) ∈ Set.Icc 0 1 :=
  Mettapedia.PLN.TruthValues.PLNWeightTV.WTV.w2c_bounds _
    (mul_nonneg (c2w_nonneg_of_unit itv1.credibility_in_unit) (c2w_nonneg_of_unit itv2.credibility_in_unit))

/-- Convert ITV to WTV using midpoint strength and credibility. -/
noncomputable def toWTV (itv : ITV) : WTV :=
  { strength := itv.strength
    weight := c2w itv.credibility
    strength_nonneg := itv.strength_in_unit.1
    strength_le_one := itv.strength_in_unit.2
    weight_nonneg := c2w_nonneg_of_unit itv.credibility_in_unit }

/-- Convert WTV to a degenerate zero-width ITV (`lower = upper = strength`). -/
noncomputable def ofWTV (wtv : WTV) : ITV :=
  { lower := wtv.strength
    upper := wtv.strength
    credibility := wtv.confidence
    lower_le_upper := le_rfl
    lower_in_unit := ⟨wtv.strength_nonneg, wtv.strength_le_one⟩
    upper_in_unit := ⟨wtv.strength_nonneg, wtv.strength_le_one⟩
    credibility_in_unit := wtv.confidence_bounds }

/-! ## Examples -/

/-- Balanced evidence (5 successes, 5 failures) with Jeffreys prior. -/
example : let e : BinaryEvidence := ⟨5, 5⟩
          let ctx := BinaryContext.jeffreys
          let itv := fromBayesCredible95 e ctx
          itv.strength ∈ Set.Icc 0 1 ∧ itv.credibility ∈ Set.Icc 0 1 ∧ itv.width ∈ Set.Icc 0 1 :=
  let itv := fromBayesCredible95 ⟨5, 5⟩ BinaryContext.jeffreys
  ⟨itv.strength_in_unit, itv.credibility_in_unit, itv.width_nonneg, itv.width_le_one⟩

/-- Strong evidence (20 successes, 2 failures). -/
example : let e : BinaryEvidence := ⟨20, 2⟩
          let ctx := BinaryContext.jeffreys
          let itv := fromBayesCredible95 e ctx
          itv.lower ≤ itv.upper ∧ itv.lower ∈ Set.Icc 0 1 ∧ itv.upper ∈ Set.Icc 0 1 :=
  let itv := fromBayesCredible95 ⟨20, 2⟩ BinaryContext.jeffreys
  ⟨itv.lower_le_upper, itv.lower_in_unit, itv.upper_in_unit⟩

/-- High-evidence symmetric case (`50/50` observations). -/
example : let e : BinaryEvidence := ⟨50, 50⟩
          let ctx := BinaryContext.jeffreys
          let itv := fromBayesCredible95 e ctx
          itv.credibility ∈ Set.Icc 0 1 ∧ itv.width ∈ Set.Icc 0 1 :=
  let itv := fromBayesCredible95 ⟨50, 50⟩ BinaryContext.jeffreys
  ⟨itv.credibility_in_unit, itv.width_nonneg, itv.width_le_one⟩

/-! ## Heyting Operations

Operations on intervals following Heyting algebra structure, with credibility
composed separately via the `BinaryEvidence` quantale. -/

/-- Conjunction for independent propositions: multiply intervals and compose
credibility via the weight quantale. -/
noncomputable def conjunction (itv1 itv2 : ITV) : ITV where
  lower := itv1.lower * itv2.lower
  upper := itv1.upper * itv2.upper
  credibility := w2c (c2w itv1.credibility * c2w itv2.credibility)
  lower_le_upper := mul_le_mul itv1.lower_le_upper itv2.lower_le_upper itv2.lower_in_unit.1 itv1.upper_in_unit.1
  lower_in_unit := ⟨mul_nonneg itv1.lower_in_unit.1 itv2.lower_in_unit.1,
    mul_le_one₀ itv1.lower_in_unit.2 itv2.lower_in_unit.1 itv2.lower_in_unit.2⟩
  upper_in_unit := ⟨mul_nonneg itv1.upper_in_unit.1 itv2.upper_in_unit.1,
    mul_le_one₀ itv1.upper_in_unit.2 itv2.upper_in_unit.1 itv2.upper_in_unit.2⟩
  credibility_in_unit := c2w_mul_credibility_in_unit itv1 itv2

/-- Disjunction for independent propositions: `max` lowers, capped sum of uppers,
and quantale credibility composition. -/
noncomputable def disjunction (itv1 itv2 : ITV) : ITV where
  lower := max itv1.lower itv2.lower
  upper := min 1 (itv1.upper + itv2.upper)
  credibility := w2c (c2w itv1.credibility * c2w itv2.credibility)
  lower_le_upper := max_le
    (le_min itv1.lower_in_unit.2 (by linarith [itv1.lower_le_upper, itv2.upper_in_unit.1]))
    (le_min itv2.lower_in_unit.2 (by linarith [itv2.lower_le_upper, itv1.upper_in_unit.1]))
  lower_in_unit := ⟨le_max_of_le_left itv1.lower_in_unit.1, max_le itv1.lower_in_unit.2 itv2.lower_in_unit.2⟩
  upper_in_unit := ⟨le_min (by norm_num) (by linarith [itv1.upper_in_unit.1, itv2.upper_in_unit.1]), min_le_left _ _⟩
  credibility_in_unit := c2w_mul_credibility_in_unit itv1 itv2

/-- Implication: Heyting arrow `[max(0, L₂ - U₁), min(1, 1 - L₁ + U₂)]` with
conservative credibility `min c₁ c₂`. -/
noncomputable def implication (itv1 itv2 : ITV) : ITV where
  lower := max 0 (itv2.lower - itv1.upper)
  upper := min 1 (1 - itv1.lower + itv2.upper)
  credibility := min itv1.credibility itv2.credibility
  lower_le_upper := max_le
    (le_min (by norm_num) (by linarith [itv1.lower_in_unit.2, itv2.upper_in_unit.1]))
    (le_min (by linarith [itv2.lower_in_unit.2, itv1.upper_in_unit.1])
      (by linarith [itv1.lower_le_upper, itv2.lower_le_upper, itv1.upper_in_unit.2]))
  lower_in_unit := ⟨le_max_left 0 _, max_le (by norm_num) (by linarith [itv2.lower_in_unit.2, itv1.upper_in_unit.1])⟩
  upper_in_unit := ⟨le_min (by norm_num) (by linarith [itv1.lower_in_unit.2, itv2.upper_in_unit.1]), min_le_left 1 _⟩
  credibility_in_unit := ⟨le_min itv1.credibility_in_unit.1 itv2.credibility_in_unit.1,
    min_le_of_left_le itv1.credibility_in_unit.2⟩

/-- Negation: `¬[L, U] = [1 - U, 1 - L]`, preserving credibility. -/
def negation (itv : ITV) : ITV where
  lower := 1 - itv.upper
  upper := 1 - itv.lower
  credibility := itv.credibility
  lower_le_upper := by linarith [itv.lower_le_upper]
  lower_in_unit := ⟨by linarith [itv.upper_in_unit.2], by linarith [itv.upper_in_unit.1]⟩
  upper_in_unit := ⟨by linarith [itv.lower_in_unit.2], by linarith [itv.lower_in_unit.1]⟩
  credibility_in_unit := itv.credibility_in_unit

end ITV

end Mettapedia.PLN.TruthValues.PLNIndefiniteTruth
