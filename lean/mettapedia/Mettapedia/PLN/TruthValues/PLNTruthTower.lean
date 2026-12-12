module

public import Mettapedia.PLN.TruthValues.PLNBinaryCounts
public import Mettapedia.PLN.TruthValues.PLNIndefiniteTruth
public import Mettapedia.PLN.TruthValues.PLNForcedQueries
public import Mettapedia.PLN.Bridges.ProbabilityTheory.EvidenceBeta
public import Mettapedia.ProbabilityTheory.ImpreciseProbability.WalleyBinaryIDM
public import Mettapedia.ProbabilityTheory.ImpreciseProbability.WalleyMultinomialIDM
public import Mettapedia.ProbabilityTheory.ImpreciseProbability.Basic
public import Mettapedia.ProbabilityTheory.ImpreciseProbability.ProjectiveCredal
public import Mettapedia.ProbabilityTheory.Hypercube.ThetaSemantics
public import KnuthSkilling.Core.TotalityImprecision

/-!
# PLN Truth Tower

This module assembles the currently separate PLN truth-value layers into a
small integration interface:

* finite binary evidence counts are the load-bearing state;
* strength plus a confidence-like coordinate is a reversible view only when
  the coordinate has a left inverse on nonnegative total evidence;
* generic indefinite truth values keep interval width and credibility
  independent;
* Walley's binary IDM predictive slice is an extra bridge law that forces the
  usual PLN/NARS odds confidence coordinate.

The file is intentionally modest: it packages existing theorems and adds the
interface lemmas needed to make the degrees of freedom visible at the type
level.

## References

- B. Goertzel, M. Iklé, I. F. Goertzel & A. Heljakka (2008), *Probabilistic
  Logic Networks: A Comprehensive Framework for Uncertain Inference*, Springer
  (simple and indefinite truth values, evidence counts and confidence coordinates).
- P. Walley (1991), *Statistical Reasoning with Imprecise Probabilities*,
  Chapman & Hall (coherent lower previsions, conjugate upper previsions,
  natural extension and sets of desirable gambles).
- P. Walley (1996), *"Inferences from Multinomial Data: Learning about a Bag
  of Marbles"*, JRSS-B 58(1), 3–57 (Imprecise Dirichlet Model predictive bounds).
- M. C. M. Troffaes & G. de Cooman (2014), *Lower Previsions*, Wiley
  (correspondence between coherent lower previsions and Archimedean/open
  coherent sets of desirable gambles).
- P. M. Williams (1975/2007), *"Notes on Conditional Previsions"*, Int. J.
  Approx. Reasoning 44(3), 366–383 (desirable-gamble axioms D1–D4).
- K. H. Knuth & J. Skilling (2012), *"Foundations of Inference"*, Axioms 1(1),
  38–73 (plausibility orders and scalar order-reflection boundaries).
-/

@[expose] public section

namespace Mettapedia.PLN.TruthValues.PLNTruthTower

open Mettapedia.PLN.WorldModel

open scoped ENNReal NNReal Pointwise

open Mettapedia.PLN.TruthValues
open Mettapedia.PLN.TruthValues.PLNConfidenceWeight
open Mettapedia.PLN.TruthValues.PLNConfidenceWeight.EvidenceWeightCoordinate
open Mettapedia.PLN.TruthValues.PLNIndefiniteTruth
open Mettapedia.PLN.Bridges.ProbabilityTheory
open Mettapedia.PLN.Evidence
open Mettapedia.ProbabilityTheory
open Mettapedia.ProbabilityTheory.ImpreciseProbability
open Mettapedia.ProbabilityTheory.ImpreciseProbability.ProjectiveCredal
open Mettapedia.ProbabilityTheory.ImpreciseProbability.DesirableGambles
  (CoherentDesirableSet CredalSetFinite ProbDist lowerProb upperProb expectedValue)

universe u v w

/-! ## Typed STV views -/

/-- A simple truth-value view whose confidence coordinate carries its
evidence-weight coordinate as type-level provenance. -/
structure TypedSTV (χ : EvidenceWeightCoordinate) where
  strength : ℝ
  confidence : TypedConfidence χ

namespace TypedSTV

/-- Decode the confidence coordinate back to total evidence weight. -/
noncomputable def weight {χ : EvidenceWeightCoordinate} (tv : TypedSTV χ) : ℝ :=
  tv.confidence.weight

/-- Decode a typed STV view back to positive/negative finite evidence counts. -/
noncomputable def decodeCounts {χ : EvidenceWeightCoordinate} (tv : TypedSTV χ) : ℝ × ℝ :=
  (tv.strength * tv.weight, (1 - tv.strength) * tv.weight)

/-- Project finite binary evidence counts to a typed STV view. -/
noncomputable def fromCounts (χ : EvidenceWeightCoordinate) (e : BinaryCounts) :
    TypedSTV χ where
  strength := e.strength
  confidence := TypedConfidence.ofWeight χ e.total

@[simp] theorem weight_fromCounts (χ : EvidenceWeightCoordinate) (e : BinaryCounts) :
    (fromCounts χ e).weight = e.total := by
  unfold fromCounts weight
  exact TypedConfidence.weight_ofWeight χ e.total_nonneg

/-- Typed STV projection is a reversible view of positive-total evidence
counts for any valid confidence coordinate. -/
theorem decode_fromCounts
    (χ : EvidenceWeightCoordinate) (e : BinaryCounts)
    (hTotal : e.total ≠ 0) :
    (fromCounts χ e).decodeCounts = (e.nPlus, e.nMinus) := by
  have hTotal' : e.nPlus + e.nMinus ≠ 0 := by simpa [BinaryCounts.total] using hTotal
  unfold decodeCounts; rw [weight_fromCounts]
  simp only [fromCounts, BinaryCounts.strength, BinaryCounts.total, Prod.mk.injEq]
  exact ⟨by field_simp [hTotal'], by field_simp [hTotal']; ring⟩

/-- Orthogonality canary: even under one fixed confidence coordinate, equal
strength does not determine the displayed confidence.  The two examples have
the same positive/negative ratio but different total evidence. -/
theorem same_strength_can_have_different_confidence :
    let χ := plnOddsCoordinate 1 (by norm_num)
    let x := fromCounts χ (BinaryCounts.ofNatCounts 1 1)
    let y := fromCounts χ (BinaryCounts.ofNatCounts 2 2)
    x.strength = y.strength ∧ x.confidence.display ≠ y.confidence.display := by
  norm_num [fromCounts, TypedConfidence.ofWeight, BinaryCounts.ofNatCounts,
    BinaryCounts.strength, BinaryCounts.total, plnOddsCoordinate]

/-- Orthogonality canary: even under one fixed confidence coordinate, equal
displayed confidence does not determine strength.  The two examples have the
same total evidence but different positive/negative split. -/
theorem same_confidence_can_have_different_strength :
    let χ := plnOddsCoordinate 1 (by norm_num)
    let x := fromCounts χ (BinaryCounts.ofNatCounts 1 1)
    let y := fromCounts χ (BinaryCounts.ofNatCounts 2 0)
    x.confidence.display = y.confidence.display ∧ x.strength ≠ y.strength := by
  norm_num [fromCounts, TypedConfidence.ofWeight, BinaryCounts.ofNatCounts,
    BinaryCounts.strength, BinaryCounts.total, plnOddsCoordinate]

/-- Same-coordinate revision: weighted-average strength plus additive evidence
weight.  The shared coordinate index prevents silent cross-coordinate revision. -/
noncomputable def revise {χ : EvidenceWeightCoordinate}
    (x y : TypedSTV χ) : TypedSTV χ where
  strength := (x.strength * x.weight + y.strength * y.weight) / (x.weight + y.weight)
  confidence := TypedConfidence.addByWeight x.confidence y.confidence

@[simp] theorem weight_revise {χ : EvidenceWeightCoordinate}
    (x y : TypedSTV χ) (hx : 0 ≤ x.weight) (hy : 0 ≤ y.weight) :
    (revise x y).weight = x.weight + y.weight :=
  TypedConfidence.weight_addByWeight x.confidence y.confidence hx hy

@[simp] theorem strength_revise {χ : EvidenceWeightCoordinate}
    (x y : TypedSTV χ) :
    (revise x y).strength =
      (x.strength * x.weight + y.strength * y.weight) / (x.weight + y.weight) :=
  rfl

/-- Revision at the typed-STV layer is exactly addition at the decoded evidence
count layer. -/
theorem decode_revise {χ : EvidenceWeightCoordinate} (x y : TypedSTV χ)
    (hx : 0 ≤ x.weight) (hy : 0 ≤ y.weight)
    (hsum : x.weight + y.weight ≠ 0) :
    (revise x y).decodeCounts =
      (x.decodeCounts.1 + y.decodeCounts.1, x.decodeCounts.2 + y.decodeCounts.2) := by
  unfold decodeCounts; rw [weight_revise x y hx hy]; unfold revise; simp only [Prod.mk.injEq]
  exact ⟨by field_simp [hsum], by field_simp [hsum]; ring⟩

end TypedSTV

/-- Revision of typed STV views built from evidence counts decodes to
componentwise evidence addition. -/
theorem typedSTV_revision_fromCounts_decodes_added_counts
    (χ : EvidenceWeightCoordinate) (e₁ e₂ : BinaryCounts)
    (h₁ : e₁.total ≠ 0) (h₂ : e₂.total ≠ 0)
    (hSum : e₁.total + e₂.total ≠ 0) :
    (TypedSTV.revise (TypedSTV.fromCounts χ e₁)
      (TypedSTV.fromCounts χ e₂)).decodeCounts =
        ((e₁.add e₂).nPlus, (e₁.add e₂).nMinus) := by
  rw [TypedSTV.decode_revise _ _ (by rw [TypedSTV.weight_fromCounts]; exact e₁.total_nonneg)
        (by rw [TypedSTV.weight_fromCounts]; exact e₂.total_nonneg) (by simpa using hSum),
    TypedSTV.decode_fromCounts χ e₁ h₁, TypedSTV.decode_fromCounts χ e₂ h₂]
  rfl

/-- Revision of typed STV views built from raw counts uses the weighted
mixture of the input strengths.  This is the mixture-coordinate view of the
same raw-count addition theorem above. -/
theorem typedSTV_revision_fromCounts_strength_eq_weighted_mixture
    (χ : EvidenceWeightCoordinate) (e₁ e₂ : BinaryCounts) :
    (TypedSTV.revise (TypedSTV.fromCounts χ e₁)
      (TypedSTV.fromCounts χ e₂)).strength =
        (e₁.strength * e₁.total + e₂.strength * e₂.total) / (e₁.total + e₂.total) := by
  rw [TypedSTV.strength_revise, TypedSTV.weight_fromCounts, TypedSTV.weight_fromCounts]; rfl

/-! ## Typed categorical truth views -/

/-- A categorical truth-value view whose mean vector is paired with a typed
confidence coordinate for total evidence.  This is the multinomial analogue of
`TypedSTV`: the mean vector is the direction, and the typed confidence carries
the total concentration with coordinate provenance. -/
structure TypedCategoricalTruth (k : ℕ) (χ : EvidenceWeightCoordinate) where
  mean : Fin k → ℝ
  confidence : TypedConfidence χ

namespace TypedCategoricalTruth

/-- Decode the confidence coordinate back to total evidence weight. -/
noncomputable def weight {k : ℕ} {χ : EvidenceWeightCoordinate}
    (tv : TypedCategoricalTruth k χ) : ℝ :=
  tv.confidence.weight

/-- Decode a categorical truth view back to real-valued category counts. -/
noncomputable def decodeCounts {k : ℕ} {χ : EvidenceWeightCoordinate}
    (tv : TypedCategoricalTruth k χ) : Fin k → ℝ :=
  fun i => tv.mean i * tv.weight

/-- Project finite categorical evidence counts to a typed categorical view. -/
noncomputable def fromCounts {k : ℕ} (χ : EvidenceWeightCoordinate)
    (e : EvidenceDirichlet.MultiEvidence k) : TypedCategoricalTruth k χ where
  mean := fun i => (e.counts i : ℝ) / (e.total : ℝ)
  confidence := TypedConfidence.ofWeight χ (e.total : ℝ)

@[simp] theorem weight_fromCounts {k : ℕ} (χ : EvidenceWeightCoordinate)
    (e : EvidenceDirichlet.MultiEvidence k) :
    (fromCounts χ e).weight = (e.total : ℝ) :=
  TypedConfidence.weight_ofWeight χ (by exact_mod_cast (Nat.zero_le e.total))

/-- Typed categorical projection is a reversible view of positive-total
categorical evidence counts, pointwise in every category. -/
theorem decode_fromCounts {k : ℕ} (χ : EvidenceWeightCoordinate)
    (e : EvidenceDirichlet.MultiEvidence k) (hTotal : e.total ≠ 0) (i : Fin k) :
    (fromCounts χ e).decodeCounts i = (e.counts i : ℝ) := by
  have hTotalR : (e.total : ℝ) ≠ 0 := by exact_mod_cast hTotal
  unfold decodeCounts; rw [weight_fromCounts]; simp only [fromCounts]; field_simp [hTotalR]

/-- Same-coordinate categorical revision: weighted-average mean vector plus
additive evidence weight. -/
noncomputable def revise {k : ℕ} {χ : EvidenceWeightCoordinate}
    (x y : TypedCategoricalTruth k χ) : TypedCategoricalTruth k χ where
  mean := fun i => (x.mean i * x.weight + y.mean i * y.weight) / (x.weight + y.weight)
  confidence := TypedConfidence.addByWeight x.confidence y.confidence

@[simp] theorem weight_revise {k : ℕ} {χ : EvidenceWeightCoordinate}
    (x y : TypedCategoricalTruth k χ) (hx : 0 ≤ x.weight) (hy : 0 ≤ y.weight) :
    (revise x y).weight = x.weight + y.weight :=
  TypedConfidence.weight_addByWeight x.confidence y.confidence hx hy

/-- Revision at the typed categorical layer is exactly addition at the decoded
category-count layer. -/
theorem decode_revise {k : ℕ} {χ : EvidenceWeightCoordinate}
    (x y : TypedCategoricalTruth k χ)
    (hx : 0 ≤ x.weight) (hy : 0 ≤ y.weight)
    (hsum : x.weight + y.weight ≠ 0) (i : Fin k) :
    (revise x y).decodeCounts i = x.decodeCounts i + y.decodeCounts i := by
  unfold decodeCounts; rw [weight_revise x y hx hy]; unfold revise; field_simp [hsum]

end TypedCategoricalTruth

/-- Revision of typed categorical views built from evidence counts decodes to
componentwise categorical evidence addition. -/
theorem typedCategorical_revision_fromCounts_decodes_added_counts
    {k : ℕ} (χ : EvidenceWeightCoordinate)
    (e₁ e₂ : EvidenceDirichlet.MultiEvidence k)
    (h₁ : e₁.total ≠ 0) (h₂ : e₂.total ≠ 0)
    (hSum : (e₁.total : ℝ) + (e₂.total : ℝ) ≠ 0) (i : Fin k) :
    (TypedCategoricalTruth.revise
      (TypedCategoricalTruth.fromCounts χ e₁)
      (TypedCategoricalTruth.fromCounts χ e₂)).decodeCounts i =
        ((e₁ + e₂).counts i : ℝ) := by
  rw [TypedCategoricalTruth.decode_revise _ _
        (by rw [TypedCategoricalTruth.weight_fromCounts]; positivity)
        (by rw [TypedCategoricalTruth.weight_fromCounts]; positivity)
        (by simpa using hSum) i,
    TypedCategoricalTruth.decode_fromCounts χ e₁ h₁ i, TypedCategoricalTruth.decode_fromCounts χ e₂ h₂ i]
  exact (Nat.cast_add (e₁.counts i) (e₂.counts i)).symm

/-! ## Typed confidence compatibility guard -/

/-- Same-coordinate typed confidence values can be combined by minimum in
evidence-weight space and recover the exact minimum weight.  This is the typed
form of the conjunction-confidence boundary: the coordinate is provenance, not
just a displayed number. -/
theorem typedConfidence_min_same_coordinate_recovers_min_weight
    (χ : EvidenceWeightCoordinate) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    let c₁ := TypedConfidence.ofWeight χ w₁
    let c₂ := TypedConfidence.ofWeight χ w₂
    (TypedConfidence.minByWeight c₁ c₂).weight = min w₁ w₂ := by
  dsimp
  rw [TypedConfidence.weight_minByWeight _ _ (by rwa [TypedConfidence.weight_ofWeight χ hw₁])
      (by rwa [TypedConfidence.weight_ofWeight χ hw₂]),
    TypedConfidence.weight_ofWeight χ hw₁, TypedConfidence.weight_ofWeight χ hw₂]

/-- Same-coordinate typed confidence values can also model revision-style
evidence accumulation by adding decoded weights and re-encoding in the same
coordinate. -/
theorem typedConfidence_add_same_coordinate_recovers_sum_weight
    (χ : EvidenceWeightCoordinate) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    let c₁ := TypedConfidence.ofWeight χ w₁
    let c₂ := TypedConfidence.ofWeight χ w₂
    (TypedConfidence.addByWeight c₁ c₂).weight = w₁ + w₂ := by
  dsimp
  rw [TypedConfidence.weight_addByWeight _ _ (by rwa [TypedConfidence.weight_ofWeight χ hw₁])
      (by rwa [TypedConfidence.weight_ofWeight χ hw₂]),
    TypedConfidence.weight_ofWeight χ hw₁, TypedConfidence.weight_ofWeight χ hw₂]

/-- Canary: raw display equality is not a safe compatibility test.  The same
display value can decode to different weights when the coordinate provenance
differs. -/
theorem raw_display_equality_does_not_determine_weight :
    let χp := plnOddsCoordinate 1 (by norm_num)
    let χr := reserveHalfCoordinate 1 (by norm_num)
    let cp : TypedConfidence χp := ⟨(1 / 3 : ℝ)⟩
    let cr : TypedConfidence χr := ⟨(1 / 3 : ℝ)⟩
    cp.display = cr.display ∧ cp.weight ≠ cr.weight :=
  TypedConfidence.same_display_can_decode_differently

/-! ## Generic ITV freedom -/

/-- Generic ITVs do not determine credibility from width alone. -/
theorem genericITV_width_does_not_determine_credibility :
    ∃ itv₀ itv₁ : ITV,
      itv₀.width = itv₁.width ∧ itv₀.credibility ≠ itv₁.credibility :=
  ITV.generic_width_does_not_determine_credibility

/-- Generic ITVs do not determine width from credibility alone. -/
theorem genericITV_credibility_does_not_determine_width :
    ∃ itv₀ itv₁ : ITV,
      itv₀.credibility = itv₁.credibility ∧ itv₀.width ≠ itv₁.width :=
  ITV.generic_credibility_does_not_determine_width

/-! ## Typed ITV constructor provenance -/

/-- A constructor semantics for indefinite truth values.  The `Source` is the
load-bearing input data for this semantics; the raw `ITV` is its projection. -/
structure ITVConstructor where
  Source : Type u
  toITV : Source → ITV

/-- An ITV tagged by the constructor semantics that produced it.  Consumers can
require the same semantics parameter to avoid silently mixing generic, Bayesian,
and Walley-style interval interpretations. -/
structure TypedITV (Sem : ITVConstructor.{u}) where
  source : Sem.Source

namespace TypedITV

/-- Forget constructor provenance and recover the raw ITV view. -/
noncomputable def value {Sem : ITVConstructor} (x : TypedITV Sem) : ITV :=
  Sem.toITV x.source

noncomputable def lower {Sem : ITVConstructor} (x : TypedITV Sem) : ℝ :=
  x.value.lower

noncomputable def upper {Sem : ITVConstructor} (x : TypedITV Sem) : ℝ :=
  x.value.upper

noncomputable def width {Sem : ITVConstructor} (x : TypedITV Sem) : ℝ :=
  x.value.width

noncomputable def credibility {Sem : ITVConstructor} (x : TypedITV Sem) : ℝ :=
  x.value.credibility

/-- The current midpoint point-estimate view of a typed ITV.  This is a
projection of the interval, not extra constructor provenance. -/
noncomputable def midpoint {Sem : ITVConstructor} (x : TypedITV Sem) : ℝ :=
  x.value.strength

@[simp] theorem midpoint_eq_strength {Sem : ITVConstructor} (x : TypedITV Sem) :
    x.midpoint = x.value.strength :=
  rfl

/-- The lower endpoint is below the midpoint point-estimate view. -/
theorem lower_le_midpoint {Sem : ITVConstructor} (x : TypedITV Sem) :
    x.lower ≤ x.midpoint := by
  change x.value.lower ≤ (x.value.lower + x.value.upper) / 2
  linarith [x.value.lower_le_upper]

/-- The midpoint point-estimate view is below the upper endpoint. -/
theorem midpoint_le_upper {Sem : ITVConstructor} (x : TypedITV Sem) :
    x.midpoint ≤ x.upper := by
  change (x.value.lower + x.value.upper) / 2 ≤ x.value.upper
  linarith [x.value.lower_le_upper]

/-- The midpoint point-estimate view lies in the unit interval. -/
theorem midpoint_in_unit {Sem : ITVConstructor} (x : TypedITV Sem) :
    x.midpoint ∈ Set.Icc (0 : ℝ) 1 := by
  simpa [midpoint] using x.value.strength_in_unit

/-- A same-semantics comparison.  The shared `Sem` parameter is the compatibility
guard; differently constructed ITVs need an explicit bridge before using this
operation. -/
def credibilityLE {Sem : ITVConstructor} (x y : TypedITV Sem) : Prop :=
  x.credibility ≤ y.credibility

end TypedITV

/-- A raw unary ITV operation, separated from its typed/provenance wrapper. -/
structure ITVUnaryOperation where
  eval : ITV → ITV

/-- A raw binary ITV operation, separated from its typed/provenance wrapper. -/
structure ITVBinaryOperation where
  eval : ITV → ITV → ITV

/-- Raw negation as an operation descriptor. -/
def negationOperation : ITVUnaryOperation := ⟨ITV.negation⟩

/-- Raw conjunction as an operation descriptor. -/
noncomputable def conjunctionOperation : ITVBinaryOperation := ⟨ITV.conjunction⟩

/-- Raw disjunction as an operation descriptor. -/
noncomputable def disjunctionOperation : ITVBinaryOperation := ⟨ITV.disjunction⟩

/-- Raw implication as an operation descriptor. -/
noncomputable def implicationOperation : ITVBinaryOperation := ⟨ITV.implication⟩

/-- Provenance for a typed ITV obtained by applying a unary operation to a
typed ITV.  The result is not claimed to have the same constructor semantics;
its source explicitly records the operation and input. -/
noncomputable def derivedUnaryITVConstructor
    (Sem : ITVConstructor) (op : ITVUnaryOperation) : ITVConstructor where
  Source := TypedITV Sem
  toITV := fun x => op.eval x.value

/-- Provenance for a typed ITV obtained by applying a binary operation to two
typed ITVs with the same semantics.  The shared `Sem` parameter is the
compatibility guard; the output is a derived-operation semantics, not a silent
reuse of `Sem`. -/
noncomputable def derivedBinaryITVConstructor
    (Sem : ITVConstructor) (op : ITVBinaryOperation) : ITVConstructor where
  Source := TypedITV Sem × TypedITV Sem
  toITV := fun xy => op.eval xy.1.value xy.2.value

/-- The fully generic ITV semantics carries a raw ITV as its source. -/
def genericITVConstructor : ITVConstructor := ⟨ITV, id⟩

/-- Source data for Bayesian credible-interval ITV semantics at fixed level. -/
structure BayesCredibleITVSource (level : ℝ) where
  evidence : BinaryEvidence
  level_ok : 0 < level ∧ level < 1

/-- Source data for Walley binary-IDM ITV semantics at fixed IDM strength. -/
structure WalleyBinaryITVSource (s : ℝ) where
  evidence : BinaryEvidence
  s_pos : 0 < s

/-- Source data for Walley categorical-IDM ITV semantics at fixed IDM context.
The queried category is part of the source, because each category has its own
lower/upper envelope. -/
structure WalleyCategoricalITVSource (k : ℕ) where
  evidence : EvidenceDirichlet.MultiEvidence k
  category : Fin k

/-- The categorical Walley-IDM interval for one queried category, projected to
the generic `ITV` record.  The interval endpoints are Walley's IDM lower/upper
predictive probabilities; credibility is the complementary precision proxy
`n/(n+s)`. -/
noncomputable def walleyCategoricalITV {k : ℕ}
    (ctx : EvidenceDirichlet.IDMPredictiveContext)
    (e : EvidenceDirichlet.MultiEvidence k) (i : Fin k) : ITV where
  lower := EvidenceDirichlet.idmLower ctx e i
  upper := EvidenceDirichlet.idmUpper ctx e i
  credibility := (e.total : ℝ) / EvidenceDirichlet.idmDenom ctx e
  lower_le_upper := EvidenceDirichlet.idmLower_le_idmUpper ctx e i
  lower_in_unit := ⟨EvidenceDirichlet.idmLower_nonneg ctx e i,
    (EvidenceDirichlet.idmLower_le_idmUpper ctx e i).trans (EvidenceDirichlet.idmUpper_le_one ctx e i)⟩
  upper_in_unit := ⟨EvidenceDirichlet.idmUpper_nonneg ctx e i, EvidenceDirichlet.idmUpper_le_one ctx e i⟩
  credibility_in_unit := ⟨div_nonneg (by exact_mod_cast Nat.zero_le e.total) (EvidenceDirichlet.idmDenom_pos ctx e).le,
    (div_le_one (EvidenceDirichlet.idmDenom_pos ctx e)).2 (by change (e.total : ℝ) ≤ (e.total : ℝ) + ctx.s; linarith [ctx.s_pos.le])⟩

@[simp] theorem walleyCategoricalITV_credibility {k : ℕ}
    (ctx : EvidenceDirichlet.IDMPredictiveContext)
    (e : EvidenceDirichlet.MultiEvidence k) (i : Fin k) :
    (walleyCategoricalITV ctx e i).credibility =
      (e.total : ℝ) / EvidenceDirichlet.idmDenom ctx e := rfl

/-- The raw categorical Walley-IDM ITV width is the existing
`EvidenceDirichlet.idmWidth` formula. -/
theorem walleyCategoricalITV_width_eq {k : ℕ}
    (ctx : EvidenceDirichlet.IDMPredictiveContext)
    (e : EvidenceDirichlet.MultiEvidence k) (i : Fin k) :
    (walleyCategoricalITV ctx e i).width = EvidenceDirichlet.idmWidth ctx e := by
  simpa [walleyCategoricalITV, ITV.width] using (EvidenceDirichlet.idmWidth_eq_upper_sub_lower ctx e i).symm

/-- Categorical Walley-IDM also carries the width-complement law: imprecision
plus evidence precision is one. -/
theorem walleyCategoricalITV_width_add_credibility {k : ℕ}
    (ctx : EvidenceDirichlet.IDMPredictiveContext)
    (e : EvidenceDirichlet.MultiEvidence k) (i : Fin k) :
    (walleyCategoricalITV ctx e i).width + (walleyCategoricalITV ctx e i).credibility = 1 := by
  rw [walleyCategoricalITV_width_eq, walleyCategoricalITV_credibility]
  unfold EvidenceDirichlet.idmWidth
  have hden : EvidenceDirichlet.idmDenom ctx e ≠ 0 := (EvidenceDirichlet.idmDenom_pos ctx e).ne'
  field_simp [hden]; ring

/-- In a nondegenerate categorical carrier, the typed ITV width matches the
credal-set lower/upper envelope width for the queried category. -/
theorem walleyCategoricalITV_width_eq_credal_width_of_other {k : ℕ}
    (ctx : EvidenceDirichlet.IDMPredictiveContext)
    (e : EvidenceDirichlet.MultiEvidence k) (i j : Fin k) (hji : j ≠ i) :
    (walleyCategoricalITV ctx e i).width =
      upperProb (WalleyMultinomialIDM.credalSet e ctx.s ctx.s_pos) (WalleyMultinomialIDM.categoryGamble i) -
        lowerProb (WalleyMultinomialIDM.credalSet e ctx.s ctx.s_pos) (WalleyMultinomialIDM.categoryGamble i) := by
  rw [WalleyMultinomialIDM.category_width_eq_EvidenceDirichlet_idmWidth_of_other
    (ctx := ctx) (e := e) (i := i) (j := j) (hji := hji)]
  exact walleyCategoricalITV_width_eq ctx e i

/-- Bayesian credible-interval semantics at fixed backend, prior context, and
credible level.  The source contains evidence plus the proof that the level is
admissible. -/
noncomputable def bayesCredibleITVConstructor
    (backend : EvidenceBeta.CredibleIntervalBackend)
    (ctx : EvidenceClass.BinaryContext) (level : ℝ) : ITVConstructor where
  Source := BayesCredibleITVSource level
  toITV := fun src => ITV.fromBayesCredibleWithBackend backend src.evidence ctx level src.level_ok

/-- Walley binary-IDM predictive semantics at fixed IDM strength `s`.  The
source contains evidence plus the proof that `s` is positive. -/
noncomputable def walleyBinaryITVConstructor (s : ℝ) : ITVConstructor where
  Source := WalleyBinaryITVSource s
  toITV := fun src => ITV.fromWalleyIDMPredictive src.evidence s src.s_pos

/-- Walley categorical-IDM predictive semantics at fixed IDM context and
outcome carrier size. -/
noncomputable def walleyCategoricalITVConstructor
    (k : ℕ) (ctx : EvidenceDirichlet.IDMPredictiveContext) : ITVConstructor where
  Source := WalleyCategoricalITVSource k
  toITV := fun src => walleyCategoricalITV ctx src.evidence src.category

namespace TypedITV

/-- Tag a raw ITV with the generic semantics. -/
def fromGeneric (itv : ITV) : TypedITV genericITVConstructor := ⟨itv⟩

/-- Build a typed Bayesian credible-interval ITV from evidence. -/
noncomputable def fromBayesCredible
    (backend : EvidenceBeta.CredibleIntervalBackend)
    (ctx : EvidenceClass.BinaryContext)
    (level : ℝ) (hlevel : 0 < level ∧ level < 1) (e : BinaryEvidence) :
    TypedITV (bayesCredibleITVConstructor backend ctx level) := ⟨⟨e, hlevel⟩⟩

/-- Build a typed Walley binary-IDM ITV from evidence. -/
noncomputable def fromWalleyBinary (s : ℝ) (hs : 0 < s) (e : BinaryEvidence) :
    TypedITV (walleyBinaryITVConstructor s) := ⟨⟨e, hs⟩⟩

/-- Build a typed Walley categorical-IDM ITV from evidence and a queried
category. -/
noncomputable def fromWalleyCategorical {k : ℕ}
    (ctx : EvidenceDirichlet.IDMPredictiveContext)
    (e : EvidenceDirichlet.MultiEvidence k) (i : Fin k) :
    TypedITV (walleyCategoricalITVConstructor k ctx) := ⟨⟨e, i⟩⟩

@[simp] theorem value_fromGeneric (itv : ITV) : (fromGeneric itv).value = itv := rfl

@[simp] theorem value_fromBayesCredible
    (backend : EvidenceBeta.CredibleIntervalBackend)
    (ctx : EvidenceClass.BinaryContext)
    (level : ℝ) (hlevel : 0 < level ∧ level < 1) (e : BinaryEvidence) :
    (fromBayesCredible backend ctx level hlevel e).value =
      ITV.fromBayesCredibleWithBackend backend e ctx level hlevel := rfl

@[simp] theorem value_fromWalleyBinary (s : ℝ) (hs : 0 < s) (e : BinaryEvidence) :
    (fromWalleyBinary s hs e).value = ITV.fromWalleyIDMPredictive e s hs := rfl

@[simp] theorem value_fromWalleyCategorical {k : ℕ}
    (ctx : EvidenceDirichlet.IDMPredictiveContext)
    (e : EvidenceDirichlet.MultiEvidence k) (i : Fin k) :
    (fromWalleyCategorical ctx e i).value = walleyCategoricalITV ctx e i := rfl

/-- Apply a raw unary operation while keeping its derived-operation provenance
visible in the result type. -/
noncomputable def applyUnary {Sem : ITVConstructor}
    (op : ITVUnaryOperation) (x : TypedITV Sem) :
    TypedITV (derivedUnaryITVConstructor Sem op) := ⟨x⟩

/-- Apply a raw binary operation to same-semantics typed ITVs.  Cross-semantics
use requires an explicit bridge. -/
noncomputable def applyBinarySameSemantics {Sem : ITVConstructor}
    (op : ITVBinaryOperation) (x y : TypedITV Sem) :
    TypedITV (derivedBinaryITVConstructor Sem op) := ⟨(x, y)⟩

/-- Typed negation, with operation provenance. -/
noncomputable def negation {Sem : ITVConstructor} (x : TypedITV Sem) :
    TypedITV (derivedUnaryITVConstructor Sem negationOperation) :=
  applyUnary negationOperation x

/-- Typed conjunction for same-semantics inputs. -/
noncomputable def conjunctionSameSemantics {Sem : ITVConstructor} (x y : TypedITV Sem) :
    TypedITV (derivedBinaryITVConstructor Sem conjunctionOperation) :=
  applyBinarySameSemantics conjunctionOperation x y

/-- Typed disjunction for same-semantics inputs. -/
noncomputable def disjunctionSameSemantics {Sem : ITVConstructor} (x y : TypedITV Sem) :
    TypedITV (derivedBinaryITVConstructor Sem disjunctionOperation) :=
  applyBinarySameSemantics disjunctionOperation x y

/-- Typed implication for same-semantics inputs. -/
noncomputable def implicationSameSemantics {Sem : ITVConstructor} (x y : TypedITV Sem) :
    TypedITV (derivedBinaryITVConstructor Sem implicationOperation) :=
  applyBinarySameSemantics implicationOperation x y

@[simp] theorem value_applyUnary {Sem : ITVConstructor} (op : ITVUnaryOperation) (x : TypedITV Sem) :
    (applyUnary op x).value = op.eval x.value := rfl

@[simp] theorem value_applyBinarySameSemantics {Sem : ITVConstructor}
    (op : ITVBinaryOperation) (x y : TypedITV Sem) :
    (applyBinarySameSemantics op x y).value = op.eval x.value y.value := rfl

@[simp] theorem value_negation {Sem : ITVConstructor} (x : TypedITV Sem) :
    (negation x).value = ITV.negation x.value := rfl

@[simp] theorem value_conjunctionSameSemantics {Sem : ITVConstructor} (x y : TypedITV Sem) :
    (conjunctionSameSemantics x y).value = ITV.conjunction x.value y.value := rfl

@[simp] theorem value_disjunctionSameSemantics {Sem : ITVConstructor} (x y : TypedITV Sem) :
    (disjunctionSameSemantics x y).value = ITV.disjunction x.value y.value := rfl

@[simp] theorem value_implicationSameSemantics {Sem : ITVConstructor} (x y : TypedITV Sem) :
    (implicationSameSemantics x y).value = ITV.implication x.value y.value := rfl

/-- An explicit bridge converts two source semantics into a shared target
semantics before a binary operation may combine them. -/
structure Bridge (Sem₁ : ITVConstructor.{u}) (Sem₂ : ITVConstructor.{v}) (Target : ITVConstructor.{w}) where
  left : TypedITV Sem₁ → TypedITV Target
  right : TypedITV Sem₂ → TypedITV Target

/-- Forget constructor provenance into the generic raw-ITV semantics.  This is
always available, but it is an explicit bridge rather than a silent coercion. -/
noncomputable def forgetToGeneric {Sem : ITVConstructor} (x : TypedITV Sem) :
    TypedITV genericITVConstructor := fromGeneric x.value

@[simp] theorem value_forgetToGeneric {Sem : ITVConstructor} (x : TypedITV Sem) :
    (forgetToGeneric x).value = x.value := rfl

/-- The canonical explicit bridge that discards constructor provenance from two
possibly different source semantics. -/
noncomputable def genericBridge (Sem₁ : ITVConstructor.{u}) (Sem₂ : ITVConstructor.{v}) :
    Bridge Sem₁ Sem₂ genericITVConstructor := ⟨forgetToGeneric, forgetToGeneric⟩

/-- Apply a binary operation across two source semantics only after an explicit
bridge has converted both inputs to a shared target semantics. -/
noncomputable def applyBinaryViaBridge
    {Sem₁ Sem₂ Target : ITVConstructor} (op : ITVBinaryOperation)
    (B : Bridge Sem₁ Sem₂ Target) (x : TypedITV Sem₁) (y : TypedITV Sem₂) :
    TypedITV (derivedBinaryITVConstructor Target op) :=
  applyBinarySameSemantics op (B.left x) (B.right y)

/-- Conjunction across source semantics, via an explicit bridge. -/
noncomputable def conjunctionViaBridge
    {Sem₁ Sem₂ Target : ITVConstructor} (B : Bridge Sem₁ Sem₂ Target)
    (x : TypedITV Sem₁) (y : TypedITV Sem₂) :
    TypedITV (derivedBinaryITVConstructor Target conjunctionOperation) :=
  applyBinaryViaBridge conjunctionOperation B x y

@[simp] theorem value_applyBinaryViaBridge
    {Sem₁ Sem₂ Target : ITVConstructor} (op : ITVBinaryOperation)
    (B : Bridge Sem₁ Sem₂ Target) (x : TypedITV Sem₁) (y : TypedITV Sem₂) :
    (applyBinaryViaBridge op B x y).value = op.eval (B.left x).value (B.right y).value := rfl

@[simp] theorem value_conjunctionViaBridge
    {Sem₁ Sem₂ Target : ITVConstructor} (B : Bridge Sem₁ Sem₂ Target)
    (x : TypedITV Sem₁) (y : TypedITV Sem₂) :
    (conjunctionViaBridge B x y).value = ITV.conjunction (B.left x).value (B.right y).value := rfl

/-- The Walley binary typed constructor carries the width-complement law. -/
theorem walleyBinary_width_add_credibility (s : ℝ) (hs : 0 < s) (e : BinaryEvidence) :
    (fromWalleyBinary s hs e).width + (fromWalleyBinary s hs e).credibility = 1 :=
  ITV.fromWalleyIDMPredictive_width_add_credibility e s hs

/-- The Walley categorical typed constructor carries the same
width-complement law as the binary slice. -/
theorem walleyCategorical_width_add_credibility {k : ℕ}
    (ctx : EvidenceDirichlet.IDMPredictiveContext)
    (e : EvidenceDirichlet.MultiEvidence k) (i : Fin k) :
    (fromWalleyCategorical ctx e i).width + (fromWalleyCategorical ctx e i).credibility = 1 :=
  walleyCategoricalITV_width_add_credibility ctx e i

/-- The Walley categorical typed constructor's credibility is the IDM
precision proxy determined by total categorical evidence and IDM strength. -/
theorem walleyCategorical_credibility_eq {k : ℕ}
    (ctx : EvidenceDirichlet.IDMPredictiveContext)
    (e : EvidenceDirichlet.MultiEvidence k) (i : Fin k) :
    (fromWalleyCategorical ctx e i).credibility =
      (e.total : ℝ) / EvidenceDirichlet.idmDenom ctx e := rfl

/-- In a nondegenerate categorical carrier, the typed Walley categorical ITV
width agrees with the corresponding credal-set lower/upper envelope width. -/
theorem walleyCategorical_width_eq_credal_width_of_other {k : ℕ}
    (ctx : EvidenceDirichlet.IDMPredictiveContext)
    (e : EvidenceDirichlet.MultiEvidence k) (i j : Fin k) (hji : j ≠ i) :
    (fromWalleyCategorical ctx e i).width =
      upperProb (WalleyMultinomialIDM.credalSet e ctx.s ctx.s_pos) (WalleyMultinomialIDM.categoryGamble i) -
        lowerProb (WalleyMultinomialIDM.credalSet e ctx.s ctx.s_pos) (WalleyMultinomialIDM.categoryGamble i) :=
  walleyCategoricalITV_width_eq_credal_width_of_other ctx e i j hji

/-- The Bayesian typed constructor keeps credibility tied to evidence
concentration and independent of interval backend internals. -/
theorem bayesCredible_credibility_eq
    (backend : EvidenceBeta.CredibleIntervalBackend)
    (ctx : EvidenceClass.BinaryContext)
    (level : ℝ) (hlevel : 0 < level ∧ level < 1) (e : BinaryEvidence) :
    (fromBayesCredible backend ctx level hlevel e).credibility =
      (BinaryEvidence.toConfidence (ctx.α₀ + ctx.β₀) e).toReal :=
  ITV.fromBayesCredibleWithBackend_credibility backend e ctx level hlevel

/-- A same raw display can be available under different constructor semantics.
The type tag records which constructor semantics is being used; raw field
equality alone is not provenance equality. -/
theorem generic_and_walley_zero_can_share_raw_fields :
    let raw := ITV.fullWidthWithCredibility 0 (by norm_num)
    let generic : TypedITV genericITVConstructor := fromGeneric raw
    let walley : TypedITV (walleyBinaryITVConstructor 1) :=
      fromWalleyBinary 1 (by norm_num) BinaryEvidence.zero
    generic.lower = walley.lower ∧ generic.upper = walley.upper ∧ generic.credibility = walley.credibility := by
  dsimp [fromGeneric, fromWalleyBinary, value, lower, upper, credibility,
    genericITVConstructor, walleyBinaryITVConstructor, BinaryEvidence.zero]
  simp [ITV.fullWidthWithCredibility, ITV.fromWalleyIDMPredictive]

end TypedITV

/-! ## Forced queries versus chosen point projections -/

/-- If a query projection factors through a retained statistic, then equal
statistics force equal answers.  This is the generic "natural query" boundary:
what factors through the statistic is determined by it; anything else needs an
extra selector or model choice. -/
theorem forcedQuery_same_statistic_same_value
    {World Stat Val : Type*} (F : PLNForcedQueries.ForcedByStatistic World Stat Val)
    {W₁ W₂ : World} (h : F.stat W₁ = F.stat W₂) : F.eval W₁ = F.eval W₂ :=
  PLNForcedQueries.ForcedByStatistic.eval_eq_of_same_stat F h

/-- Binary world-model query strength is forced by extracted `BinaryEvidence`;
states with the same extracted evidence for a query cannot differ in strength
for that query. -/
theorem worldModel_queryStrength_forced_by_evidence
    {State Query : Type*} [EvidenceClass.EvidenceType State] [BinaryWorldModel State Query]
    {W₁ W₂ : State} {q : Query}
    (h : BinaryWorldModel.evidence (State := State) (Query := Query) W₁ q =
      BinaryWorldModel.evidence (State := State) (Query := Query) W₂ q) :
    BinaryWorldModel.queryStrength (State := State) (Query := Query) W₁ q =
      BinaryWorldModel.queryStrength (State := State) (Query := Query) W₂ q :=
  PLNForcedQueries.queryStrength_eq_of_same_evidence h

/-- Binary world-model query confidence is forced by extracted
`BinaryEvidence` once the scale `κ` is fixed. -/
theorem worldModel_queryConfidence_forced_by_evidence
    {State Query : Type*} [EvidenceClass.EvidenceType State] [BinaryWorldModel State Query]
    (κ : ℝ≥0∞) {W₁ W₂ : State} {q : Query}
    (h : BinaryWorldModel.evidence (State := State) (Query := Query) W₁ q =
      BinaryWorldModel.evidence (State := State) (Query := Query) W₂ q) :
    BinaryWorldModel.queryConfidence (State := State) (Query := Query) κ W₁ q =
      BinaryWorldModel.queryConfidence (State := State) (Query := Query) κ W₂ q :=
  PLNForcedQueries.queryConfidence_eq_of_same_evidence κ h

/-- Categorical sufficient-statistic interface query means are forced by the
aggregate `MultiEvidence`: two observation multisets with the same aggregate
evidence cannot differ in the selected category's empirical mean. -/
theorem categoricalEncoder_queryMean_forced_by_aggregate
    {Obs Query : Type*} {k : ℕ}
    (S : SufficientStatisticEncoder Obs Query (EvidenceDirichlet.MultiEvidence k))
    {σ₁ σ₂ : Multiset Obs} {q : Query} (i : Fin k)
    (h : SufficientStatisticEncoder.aggregate S σ₁ q = SufficientStatisticEncoder.aggregate S σ₂ q) :
    ((SufficientStatisticEncoder.aggregate S σ₁ q).counts i : ℝ) /
        ((SufficientStatisticEncoder.aggregate S σ₁ q).total : ℝ) =
      ((SufficientStatisticEncoder.aggregate S σ₂ q).counts i : ℝ) /
        ((SufficientStatisticEncoder.aggregate S σ₂ q).total : ℝ) :=
  PLNForcedQueries.categoricalEncoder_mean_eq_of_same_aggregate S i h

/-- Categorical IDM lower, upper, and width projections are forced by the
aggregate `MultiEvidence` once the IDM context and category are chosen. -/
theorem categoricalEncoder_idmEnvelope_forced_by_aggregate
    {Obs Query : Type*} {k : ℕ}
    (S : SufficientStatisticEncoder Obs Query (EvidenceDirichlet.MultiEvidence k))
    (ctx : EvidenceDirichlet.IDMPredictiveContext)
    {σ₁ σ₂ : Multiset Obs} {q : Query} (i : Fin k)
    (h : SufficientStatisticEncoder.aggregate S σ₁ q = SufficientStatisticEncoder.aggregate S σ₂ q) :
    EvidenceDirichlet.idmLower ctx (SufficientStatisticEncoder.aggregate S σ₁ q) i =
        EvidenceDirichlet.idmLower ctx (SufficientStatisticEncoder.aggregate S σ₂ q) i ∧
      EvidenceDirichlet.idmUpper ctx (SufficientStatisticEncoder.aggregate S σ₁ q) i =
        EvidenceDirichlet.idmUpper ctx (SufficientStatisticEncoder.aggregate S σ₂ q) i ∧
      EvidenceDirichlet.idmWidth ctx (SufficientStatisticEncoder.aggregate S σ₁ q) =
        EvidenceDirichlet.idmWidth ctx (SufficientStatisticEncoder.aggregate S σ₂ q) :=
  ⟨PLNForcedQueries.categoricalEncoder_idmLower_eq_of_same_aggregate S ctx i h,
   PLNForcedQueries.categoricalEncoder_idmUpper_eq_of_same_aggregate S ctx i h,
   PLNForcedQueries.categoricalEncoder_idmWidth_eq_of_same_aggregate S ctx h⟩

/-- Generic interval endpoints do not force a single point-valued projection:
lower, midpoint, and upper can all be distinct on the same ITV. -/
theorem genericITV_point_projection_not_forced :
    ∃ itv : ITV,
      PLNForcedQueries.ITVSelector.eval .lower itv ≠ PLNForcedQueries.ITVSelector.eval .midpoint itv ∧
        PLNForcedQueries.ITVSelector.eval .midpoint itv ≠ PLNForcedQueries.ITVSelector.eval .upper itv ∧
          PLNForcedQueries.ITVSelector.eval .lower itv ≠ PLNForcedQueries.ITVSelector.eval .upper itv :=
  PLNForcedQueries.sameITV_has_three_distinct_selector_values

/-! ## Walley IDM bridge: an extra law that narrows coordinate freedom -/

/-- The explicit bridge law identifying the displayed confidence coordinate
with the complement of Walley's binary IDM predictive imprecision width. -/
def WidthComplementCompatible (χ : EvidenceWeightCoordinate) (s : ℝ) : Prop :=
  ∀ {n : ℝ}, 0 ≤ n → walleyPredictiveWidth n s + χ.encode n = 1

/-- PLN's odds coordinate is compatible with the binary IDM width-complement
bridge. -/
theorem plnOdds_widthComplementCompatible (s : ℝ) (hs : 0 < s) :
    WidthComplementCompatible (plnOddsCoordinate s hs) s := by
  intro n hn
  exact walley_width_add_plnOdds s hs hn

/-- The binary IDM width-complement bridge forces the PLN/NARS odds coordinate.

This theorem is the narrow forcing claim: the generic evidence-coordinate
space is large, but the selected Walley binary-predictive bridge collapses it
to `n / (n+s)`. -/
theorem widthComplementCompatible_forces_plnOdds
    (χ : EvidenceWeightCoordinate) (s : ℝ) (hs : 0 < s)
    (hχ : WidthComplementCompatible χ s)
    {n : ℝ} (hn : 0 ≤ n) :
    χ.encode n = (plnOddsCoordinate s hs).encode n :=
  walley_width_complement_forces_plnOdds χ s hs hχ hn

/-- A valid reconstructive coordinate can still fail the Walley-IDM bridge. -/
theorem reserveHalf_not_widthComplementCompatible
    (s : ℝ) (hs : 0 < s) :
    ¬ WidthComplementCompatible (reserveHalfCoordinate s hs) s :=
  reserveHalfCoordinate_not_walley_width_complement s hs

/-- A binary-IDM slice packages the evidence counts with Walley's strength
parameter `s`. -/
structure WalleyBinaryIDMSlice extends BinaryCounts where
  s : ℝ
  s_pos : 0 < s

namespace WalleyBinaryIDMSlice

/-- Walley's binary predictive interval width for this slice. -/
noncomputable def width (x : WalleyBinaryIDMSlice) : ℝ :=
  walleyPredictiveWidth x.total x.s

/-- The forced PLN/NARS confidence coordinate for this slice. -/
noncomputable def credibility (x : WalleyBinaryIDMSlice) : ℝ :=
  (plnOddsCoordinate x.s x.s_pos).encode x.total

/-- On the binary IDM bridge, width and PLN/NARS credibility are complements. -/
theorem width_add_credibility (x : WalleyBinaryIDMSlice) :
    x.width + x.credibility = 1 := by
  exact walley_width_add_plnOdds x.s x.s_pos x.toBinaryCounts.total_nonneg

/-- Any coordinate compatible with this slice's width-complement bridge agrees
with the forced PLN/NARS coordinate at the slice's total evidence. -/
theorem compatible_coordinate_eq_credibility
    (x : WalleyBinaryIDMSlice) (χ : EvidenceWeightCoordinate)
    (hχ : WidthComplementCompatible χ x.s) :
    χ.encode x.total = x.credibility := by
  exact widthComplementCompatible_forces_plnOdds χ x.s x.s_pos hχ x.toBinaryCounts.total_nonneg

end WalleyBinaryIDMSlice

/-! ## Credal/lower-prevision precision layer -/

/-- Source data for a raw ITV view obtained from a finite credal set.

The credal set and unit-bounded gamble force the lower/upper envelope.  The
credibility field is deliberately supplied separately: a credal envelope is an
imprecision object, while confidence is an evidence-concentration coordinate. -/
structure CredalEnvelopeITVSource (Ω : Type u) [Fintype Ω] where
  credal : CredalSetFinite Ω
  gamble : Gamble Ω
  credal_nonempty : credal.Nonempty
  gamble_in_unit : ∀ ω, gamble ω ∈ Set.Icc 0 1
  credibility : ℝ
  credibility_in_unit : credibility ∈ Set.Icc 0 1

/-- The ITV projection of a finite credal-set envelope with an explicitly
chosen credibility coordinate. -/
noncomputable def credalEnvelopeITV {Ω : Type u} [Fintype Ω]
    (src : CredalEnvelopeITVSource Ω) : ITV where
  lower := lowerProb src.credal src.gamble
  upper := upperProb src.credal src.gamble
  credibility := src.credibility
  lower_le_upper :=
    DesirableGambles.lowerProb_le_upperProb_of_unit_gamble
      src.credal src.credal_nonempty src.gamble src.gamble_in_unit
  lower_in_unit :=
    DesirableGambles.lowerProb_mem_unit_of_unit_gamble
      src.credal src.credal_nonempty src.gamble src.gamble_in_unit
  upper_in_unit :=
    DesirableGambles.upperProb_mem_unit_of_unit_gamble
      src.credal src.credal_nonempty src.gamble src.gamble_in_unit
  credibility_in_unit := src.credibility_in_unit

@[simp] theorem credalEnvelopeITV_lower {Ω : Type u} [Fintype Ω]
    (src : CredalEnvelopeITVSource Ω) :
    (credalEnvelopeITV src).lower = lowerProb src.credal src.gamble := rfl

@[simp] theorem credalEnvelopeITV_upper {Ω : Type u} [Fintype Ω]
    (src : CredalEnvelopeITVSource Ω) :
    (credalEnvelopeITV src).upper = upperProb src.credal src.gamble := rfl

@[simp] theorem credalEnvelopeITV_credibility {Ω : Type u} [Fintype Ω]
    (src : CredalEnvelopeITVSource Ω) :
    (credalEnvelopeITV src).credibility = src.credibility := rfl

/-- The typed semantics whose source is the full finite credal envelope data. -/
noncomputable def credalEnvelopeITVConstructor (Ω : Type u) [Fintype Ω] : ITVConstructor.{u} where
  Source := CredalEnvelopeITVSource Ω
  toITV := credalEnvelopeITV

namespace TypedITV

/-- Build a typed ITV from a finite credal-set envelope. -/
noncomputable def fromCredalEnvelope {Ω : Type u} [Fintype Ω]
    (src : CredalEnvelopeITVSource Ω) : TypedITV (credalEnvelopeITVConstructor Ω) := ⟨src⟩

@[simp] theorem value_fromCredalEnvelope {Ω : Type u} [Fintype Ω]
    (src : CredalEnvelopeITVSource Ω) :
    (fromCredalEnvelope src).value = credalEnvelopeITV src := rfl

@[simp] theorem fromCredalEnvelope_lower {Ω : Type u} [Fintype Ω]
    (src : CredalEnvelopeITVSource Ω) :
    (fromCredalEnvelope src).lower = lowerProb src.credal src.gamble := rfl

@[simp] theorem fromCredalEnvelope_upper {Ω : Type u} [Fintype Ω]
    (src : CredalEnvelopeITVSource Ω) :
    (fromCredalEnvelope src).upper = upperProb src.credal src.gamble := rfl

@[simp] theorem fromCredalEnvelope_credibility {Ω : Type u} [Fintype Ω]
    (src : CredalEnvelopeITVSource Ω) :
    (fromCredalEnvelope src).credibility = src.credibility := rfl

end TypedITV

/-! ### Projective credal envelopes as width-complement ITVs -/

/-- Source data for the PLN interval view obtained from a projective global
credal envelope under the width-complement convention.

Unlike `CredalEnvelopeITVSource`, this source does not allow an arbitrary
credibility coordinate: the credibility is specifically the complement of the
compatible-completion envelope width.  This is a named bridge law, not a generic
fact about every credal interval. -/
structure ProjectiveCredalWidthComplementITVSource
    (Window : Type u) (Global : Type v) [LE Window] where
  spec : ProjectiveLocalCredalSpec.{u, v} Window Global
  compatible : spec.hasCompatibleCompletion
  gamble : Gamble Global
  gamble_in_unit : ∀ ω, gamble ω ∈ Set.Icc (0 : ℝ) 1
  bddBelow : BddBelow ((fun P : PrecisePrevision Global => P gamble) '' spec.projectiveLimitCredalSet)
  bddAbove : BddAbove ((fun P : PrecisePrevision Global => P gamble) '' spec.projectiveLimitCredalSet)

namespace ProjectiveCredalWidthComplementITVSource

/-- In finite global state spaces, boundedness of the projective credal range is
automatic, so the source only needs the coherent-completion and unit-gamble
gates. -/
noncomputable def finite
    {Window : Type u} {Global : Type v} [LE Window] [Fintype Global] [Nonempty Global]
    (spec : ProjectiveLocalCredalSpec.{u, v} Window Global)
    (compatible : spec.hasCompatibleCompletion)
    (gamble : Gamble Global) (gamble_in_unit : ∀ ω, gamble ω ∈ Set.Icc (0 : ℝ) 1) :
    ProjectiveCredalWidthComplementITVSource Window Global where
  spec := spec
  compatible := compatible
  gamble := gamble
  gamble_in_unit := gamble_in_unit
  bddBelow := finite_credalRange_bddBelow spec.projectiveLimitCredalSet gamble
  bddAbove := finite_credalRange_bddAbove spec.projectiveLimitCredalSet gamble

end ProjectiveCredalWidthComplementITVSource

/-- Projective lower/upper envelope compressed to an ITV by the
width-complement law. -/
noncomputable def projectiveCredalWidthComplementITV
    {Window : Type u} {Global : Type v} [LE Window]
    (src : ProjectiveCredalWidthComplementITVSource.{u, v} Window Global) : ITV where
  lower := src.spec.globalNaturalExtension src.gamble
  upper := upperEnvelope src.spec.projectiveLimitCredalSet src.gamble
  credibility := src.spec.globalEnvelopeWidthComplement src.gamble
  lower_le_upper :=
    lowerEnvelope_le_upperEnvelope_of_nonempty src.spec.projectiveLimitCredalSet
      src.gamble src.compatible src.bddBelow src.bddAbove
  lower_in_unit :=
    lowerEnvelope_in_unit_of_unit src.spec.projectiveLimitCredalSet src.gamble
      src.compatible src.bddBelow src.gamble_in_unit
  upper_in_unit :=
    upperEnvelope_in_unit_of_unit src.spec.projectiveLimitCredalSet src.gamble
      src.compatible src.bddAbove src.gamble_in_unit
  credibility_in_unit :=
    src.spec.globalEnvelopeWidthComplement_in_unit_of_unit src.compatible
      src.gamble src.bddBelow src.bddAbove src.gamble_in_unit

@[simp] theorem projectiveCredalWidthComplementITV_lower
    {Window : Type u} {Global : Type v} [LE Window]
    (src : ProjectiveCredalWidthComplementITVSource.{u, v} Window Global) :
    (projectiveCredalWidthComplementITV src).lower =
      src.spec.globalNaturalExtension src.gamble := rfl

@[simp] theorem projectiveCredalWidthComplementITV_upper
    {Window : Type u} {Global : Type v} [LE Window]
    (src : ProjectiveCredalWidthComplementITVSource.{u, v} Window Global) :
    (projectiveCredalWidthComplementITV src).upper =
      upperEnvelope src.spec.projectiveLimitCredalSet src.gamble := rfl

@[simp] theorem projectiveCredalWidthComplementITV_credibility
    {Window : Type u} {Global : Type v} [LE Window]
    (src : ProjectiveCredalWidthComplementITVSource.{u, v} Window Global) :
    (projectiveCredalWidthComplementITV src).credibility =
      src.spec.globalEnvelopeWidthComplement src.gamble := rfl

@[simp] theorem projectiveCredalWidthComplementITV_width
    {Window : Type u} {Global : Type v} [LE Window]
    (src : ProjectiveCredalWidthComplementITVSource.{u, v} Window Global) :
    (projectiveCredalWidthComplementITV src).width =
      src.spec.globalEnvelopeWidth src.gamble := rfl

@[simp] theorem projectiveCredalWidthComplementITV_strength
    {Window : Type u} {Global : Type v} [LE Window]
    (src : ProjectiveCredalWidthComplementITVSource.{u, v} Window Global) :
    (projectiveCredalWidthComplementITV src).strength =
      src.spec.globalEnvelopeMidpoint src.gamble := rfl

/-- The projective width-complement bridge makes ITV width plus credibility add
to one. -/
theorem projectiveCredalWidthComplementITV_width_add_credibility
    {Window : Type u} {Global : Type v} [LE Window]
    (src : ProjectiveCredalWidthComplementITVSource.{u, v} Window Global) :
    (projectiveCredalWidthComplementITV src).width +
        (projectiveCredalWidthComplementITV src).credibility = 1 := by
  simp [projectiveCredalWidthComplementITV, ITV.width,
    ProjectiveLocalCredalSpec.globalEnvelopeWidthComplement,
    ProjectiveLocalCredalSpec.globalNaturalExtension,
    credalEnvelopeWidth, credalEnvelopeWidthComplement]

/-- The typed semantics for projective credal envelopes with the
width-complement credibility convention. -/
noncomputable def projectiveCredalWidthComplementITVConstructor
    (Window : Type u) (Global : Type v) [LE Window] :
    ITVConstructor.{max u (v + 1)} where
  Source := ProjectiveCredalWidthComplementITVSource.{u, v} Window Global
  toITV := projectiveCredalWidthComplementITV

namespace TypedITV

/-- Build a typed ITV from a projective credal envelope under the
width-complement bridge law. -/
noncomputable def fromProjectiveCredalWidthComplement
    {Window : Type u} {Global : Type v} [LE Window]
    (src : ProjectiveCredalWidthComplementITVSource.{u, v} Window Global) :
    TypedITV (projectiveCredalWidthComplementITVConstructor.{u, v} Window Global) := ⟨src⟩

@[simp] theorem value_fromProjectiveCredalWidthComplement
    {Window : Type u} {Global : Type v} [LE Window]
    (src : ProjectiveCredalWidthComplementITVSource.{u, v} Window Global) :
    (fromProjectiveCredalWidthComplement src).value =
      projectiveCredalWidthComplementITV src := rfl

@[simp] theorem fromProjectiveCredalWidthComplement_lower
    {Window : Type u} {Global : Type v} [LE Window]
    (src : ProjectiveCredalWidthComplementITVSource.{u, v} Window Global) :
    (fromProjectiveCredalWidthComplement src).lower =
      src.spec.globalNaturalExtension src.gamble := rfl

@[simp] theorem fromProjectiveCredalWidthComplement_upper
    {Window : Type u} {Global : Type v} [LE Window]
    (src : ProjectiveCredalWidthComplementITVSource.{u, v} Window Global) :
    (fromProjectiveCredalWidthComplement src).upper =
      upperEnvelope src.spec.projectiveLimitCredalSet src.gamble := rfl

@[simp] theorem fromProjectiveCredalWidthComplement_credibility
    {Window : Type u} {Global : Type v} [LE Window]
    (src : ProjectiveCredalWidthComplementITVSource.{u, v} Window Global) :
    (fromProjectiveCredalWidthComplement src).credibility =
      src.spec.globalEnvelopeWidthComplement src.gamble := rfl

@[simp] theorem fromProjectiveCredalWidthComplement_width
    {Window : Type u} {Global : Type v} [LE Window]
    (src : ProjectiveCredalWidthComplementITVSource.{u, v} Window Global) :
    (fromProjectiveCredalWidthComplement src).width =
      src.spec.globalEnvelopeWidth src.gamble := rfl

@[simp] theorem fromProjectiveCredalWidthComplement_midpoint
    {Window : Type u} {Global : Type v} [LE Window]
    (src : ProjectiveCredalWidthComplementITVSource.{u, v} Window Global) :
    (fromProjectiveCredalWidthComplement src).midpoint =
      src.spec.globalEnvelopeMidpoint src.gamble := rfl

end TypedITV

/-- A finite credal envelope fixes lower/upper bounds but does not determine
the credibility coordinate. -/
theorem credalEnvelope_bounds_do_not_force_credibility
    {Ω : Type u} [Fintype Ω]
    (K : CredalSetFinite Ω) (hK : K.Nonempty)
    (f : Gamble Ω) (hf : ∀ ω, f ω ∈ Set.Icc 0 1) :
    let x : TypedITV (credalEnvelopeITVConstructor Ω) :=
      TypedITV.fromCredalEnvelope ⟨K, f, hK, hf, 0, by norm_num⟩
    let y : TypedITV (credalEnvelopeITVConstructor Ω) :=
      TypedITV.fromCredalEnvelope ⟨K, f, hK, hf, 1, by norm_num⟩
    x.lower = y.lower ∧ x.upper = y.upper ∧ x.credibility ≠ y.credibility := by
  dsimp; norm_num

/-! ## Abstract lower-prevision ITV views -/

/-- Every coherent lower prevision is below its conjugate upper prevision on
the same gamble. -/
theorem lowerPrevision_le_conjugate {Ω : Type u} (P : LowerPrevision Ω) (X : Gamble Ω) :
    P X ≤ P.conjugate X := by
  have h := ImpreciseProbability.imprecision_nonneg P X
  dsimp [ImpreciseProbability.imprecision] at h; linarith

/-- The conjugate upper prevision of a unit-bounded gamble is at most one. -/
theorem lowerPrevision_conjugate_le_one_of_unit
    {Ω : Type u} (P : LowerPrevision Ω) (X : Gamble Ω) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) :
    P.conjugate X ≤ 1 := by
  have hP : (-1 : ℝ) ≤ P (-X) := P.lower_bound (-X) (-1) (fun ω => neg_le_neg (hX ω).2)
  dsimp [LowerPrevision.conjugate]; linarith

/-- Source data for a raw ITV view obtained from an abstract coherent lower
prevision.

The lower prevision and unit-bounded gamble force the lower endpoint and the
conjugate upper endpoint.  The credibility coordinate is supplied separately,
because evidence concentration is not a function of lower/upper imprecision in
general. -/
structure LowerPrevisionITVSource (Ω : Type u) where
  prevision : LowerPrevision Ω
  gamble : Gamble Ω
  gamble_in_unit : ∀ ω, gamble ω ∈ Set.Icc 0 1
  credibility : ℝ
  credibility_in_unit : credibility ∈ Set.Icc 0 1

/-- The lower endpoint forced by an abstract lower prevision lies in `[0,1]`
for unit-bounded gambles. -/
theorem LowerPrevisionITVSource.lower_in_unit
    {Ω : Type u} (src : LowerPrevisionITVSource Ω) :
    src.prevision src.gamble ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨src.prevision.nonneg_of_nonneg (fun ω => (src.gamble_in_unit ω).1),
   (lowerPrevision_le_conjugate src.prevision src.gamble).trans
     (lowerPrevision_conjugate_le_one_of_unit src.prevision src.gamble src.gamble_in_unit)⟩

/-- The conjugate upper endpoint forced by an abstract lower prevision lies in
`[0,1]` for unit-bounded gambles. -/
theorem LowerPrevisionITVSource.upper_in_unit
    {Ω : Type u} (src : LowerPrevisionITVSource Ω) :
    src.prevision.conjugate src.gamble ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(src.prevision.nonneg_of_nonneg (fun ω => (src.gamble_in_unit ω).1)).trans
     (lowerPrevision_le_conjugate src.prevision src.gamble),
   lowerPrevision_conjugate_le_one_of_unit src.prevision src.gamble src.gamble_in_unit⟩

/-- The ITV projection of an abstract lower prevision with an explicitly chosen
credibility coordinate. -/
noncomputable def lowerPrevisionITV {Ω : Type u} (src : LowerPrevisionITVSource Ω) : ITV where
  lower := src.prevision src.gamble
  upper := src.prevision.conjugate src.gamble
  credibility := src.credibility
  lower_le_upper := lowerPrevision_le_conjugate src.prevision src.gamble
  lower_in_unit := src.lower_in_unit
  upper_in_unit := src.upper_in_unit
  credibility_in_unit := src.credibility_in_unit

@[simp] theorem lowerPrevisionITV_lower {Ω : Type u} (src : LowerPrevisionITVSource Ω) :
    (lowerPrevisionITV src).lower = src.prevision src.gamble := rfl

@[simp] theorem lowerPrevisionITV_upper {Ω : Type u} (src : LowerPrevisionITVSource Ω) :
    (lowerPrevisionITV src).upper = src.prevision.conjugate src.gamble := rfl

@[simp] theorem lowerPrevisionITV_credibility {Ω : Type u} (src : LowerPrevisionITVSource Ω) :
    (lowerPrevisionITV src).credibility = src.credibility := rfl

/-- The typed semantics whose source is an abstract lower prevision plus the
queried gamble. -/
noncomputable def lowerPrevisionITVConstructor (Ω : Type u) : ITVConstructor.{u} where
  Source := LowerPrevisionITVSource Ω
  toITV := lowerPrevisionITV

namespace TypedITV

/-- Build a typed ITV from an abstract lower-prevision envelope. -/
noncomputable def fromLowerPrevision {Ω : Type u}
    (src : LowerPrevisionITVSource Ω) : TypedITV (lowerPrevisionITVConstructor Ω) := ⟨src⟩

@[simp] theorem value_fromLowerPrevision {Ω : Type u} (src : LowerPrevisionITVSource Ω) :
    (fromLowerPrevision src).value = lowerPrevisionITV src := rfl

@[simp] theorem fromLowerPrevision_lower {Ω : Type u} (src : LowerPrevisionITVSource Ω) :
    (fromLowerPrevision src).lower = src.prevision src.gamble := rfl

@[simp] theorem fromLowerPrevision_upper {Ω : Type u} (src : LowerPrevisionITVSource Ω) :
    (fromLowerPrevision src).upper = src.prevision.conjugate src.gamble := rfl

@[simp] theorem fromLowerPrevision_credibility {Ω : Type u} (src : LowerPrevisionITVSource Ω) :
    (fromLowerPrevision src).credibility = src.credibility := rfl

end TypedITV

/-- An abstract lower-prevision envelope fixes lower/upper bounds but does not
determine the credibility coordinate. -/
theorem lowerPrevision_bounds_do_not_force_credibility
    {Ω : Type u} (P : LowerPrevision Ω) (X : Gamble Ω) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) :
    let x : TypedITV (lowerPrevisionITVConstructor Ω) :=
      TypedITV.fromLowerPrevision ⟨P, X, hX, 0, by norm_num⟩
    let y : TypedITV (lowerPrevisionITVConstructor Ω) :=
      TypedITV.fromLowerPrevision ⟨P, X, hX, 1, by norm_num⟩
    x.lower = y.lower ∧ x.upper = y.upper ∧ x.credibility ≠ y.credibility := by
  dsimp; norm_num

/-! ## Precise singleton-credal bridge into lower-prevision ITVs -/

namespace SingletonCredalLowerPrevision

/-- Expected value is positively homogeneous in the gamble. -/
theorem expectedValue_smul {Ω : Type u} [Fintype Ω] (P : ProbDist Ω) (r : ℝ) (X : Gamble Ω) :
    expectedValue P (r • X) = r * expectedValue P X := by
  unfold expectedValue
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by simp [mul_assoc, mul_comm]

/-- Expected value of a negated gamble is the negated expected value. -/
theorem expectedValue_neg {Ω : Type u} [Fintype Ω] (P : ProbDist Ω) (X : Gamble Ω) :
    expectedValue P (-X) = -expectedValue P X := by
  simpa using expectedValue_smul P (-1 : ℝ) X

/-- Expected value respects pointwise lower bounds. -/
theorem expectedValue_lower_bound {Ω : Type u} [Fintype Ω]
    (P : ProbDist Ω) (X : Gamble Ω) (c : ℝ) (hc : ∀ ω, c ≤ X ω) :
    c ≤ expectedValue P X := by
  unfold expectedValue
  calc c = (∑ ω : Ω, P.prob ω) * c := by rw [P.sum_one]; ring
    _ = ∑ ω : Ω, P.prob ω * c := Finset.sum_mul _ _ _
    _ ≤ ∑ ω : Ω, P.prob ω * X ω :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hc ω) (P.non_neg ω)

/-- A precise probability distribution induces a coherent lower prevision by
ordinary expectation.  This is the singleton-credal special case of the lower
envelope construction. -/
noncomputable def probDistLowerPrevision {Ω : Type u} [Fintype Ω]
    (P : ProbDist Ω) : LowerPrevision Ω where
  toFun := fun X => expectedValue P X
  lower_bound := expectedValue_lower_bound P
  pos_homog := fun r X _ => expectedValue_smul P r X
  superadd := fun X Y => le_of_eq (DesirableGambles.expectedValue_add P X Y).symm

@[simp] theorem probDistLowerPrevision_apply {Ω : Type u} [Fintype Ω]
    (P : ProbDist Ω) (X : Gamble Ω) :
    probDistLowerPrevision P X = expectedValue P X := rfl

@[simp] theorem probDistLowerPrevision_conjugate_apply {Ω : Type u} [Fintype Ω]
    (P : ProbDist Ω) (X : Gamble Ω) :
    (probDistLowerPrevision P).conjugate X = expectedValue P X := by
  dsimp [LowerPrevision.conjugate, probDistLowerPrevision]
  rw [expectedValue_neg P X]; ring

/-- The lower-prevision source associated with a singleton precise
distribution. -/
noncomputable def source {Ω : Type u} [Fintype Ω]
    (P : ProbDist Ω) (X : Gamble Ω) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (credibility : ℝ) (hc : credibility ∈ Set.Icc (0 : ℝ) 1) :
    LowerPrevisionITVSource Ω :=
  ⟨probDistLowerPrevision P, X, hX, credibility, hc⟩

/-- The finite singleton-credal envelope source with the same query and
credibility coordinate. -/
noncomputable def credalEnvelopeSource {Ω : Type u} [Fintype Ω]
    (P : ProbDist Ω) (X : Gamble Ω) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (credibility : ℝ) (hc : credibility ∈ Set.Icc (0 : ℝ) 1) :
    CredalEnvelopeITVSource Ω :=
  ⟨Set.singleton P, X, ⟨P, rfl⟩, hX, credibility, hc⟩

/-- For a singleton credal set, the lower-prevision ITV view and finite
credal-envelope ITV view agree on both forced endpoints and on the selected
credibility coordinate. -/
theorem typedLowerPrevision_agrees_with_singletonCredalEnvelope
    {Ω : Type u} [Fintype Ω]
    (P : ProbDist Ω) (X : Gamble Ω) (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (credibility : ℝ) (hc : credibility ∈ Set.Icc (0 : ℝ) 1) :
    let lp : TypedITV (lowerPrevisionITVConstructor Ω) :=
      TypedITV.fromLowerPrevision (source P X hX credibility hc);
    let ce : TypedITV (credalEnvelopeITVConstructor Ω) :=
      TypedITV.fromCredalEnvelope (credalEnvelopeSource P X hX credibility hc);
    lp.lower = ce.lower ∧ lp.upper = ce.upper ∧ lp.credibility = ce.credibility := by
  refine ⟨?_, ?_, rfl⟩
  · change expectedValue P X = lowerProb (Set.singleton P) X
    rw [DesirableGambles.lowerProb_singleton_eq_expectedValue]
  · change (probDistLowerPrevision P).conjugate X = upperProb (Set.singleton P) X
    rw [probDistLowerPrevision_conjugate_apply, DesirableGambles.upperProb_singleton_eq_expectedValue]

end SingletonCredalLowerPrevision

/-! ## Finite credal sets as lower-prevision sources -/

namespace FiniteCredalLowerPrevision

/-- A finite probability mass is bounded above by one. -/
theorem prob_le_one {Ω : Type u} [Fintype Ω] (P : ProbDist Ω) (ω : Ω) : P.prob ω ≤ 1 :=
  (Finset.single_le_sum (fun x _ => P.non_neg x) (Finset.mem_univ ω)).trans_eq P.sum_one

/-- Expected values over finite probability distributions are bounded below by
the negative `ℓ₁` size of the gamble. -/
theorem expectedValue_ge_neg_sum_abs {Ω : Type u} [Fintype Ω]
    (P : ProbDist Ω) (X : Gamble Ω) :
    -(∑ ω : Ω, |X ω|) ≤ expectedValue P X := by
  unfold expectedValue
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hscale : -|X ω| ≤ P.prob ω * (-|X ω|) := by
    have hm := mul_le_mul_of_nonneg_right (prob_le_one P ω) (abs_nonneg (X ω))
    simpa [mul_neg, one_mul] using neg_le_neg hm
  exact hscale.trans (mul_le_mul_of_nonneg_left (neg_abs_le (X ω)) (P.non_neg ω))

/-- The expectation image of a finite credal set is bounded below for every
gamble. -/
theorem expectedValue_image_bddBelow {Ω : Type u} [Fintype Ω]
    (K : CredalSetFinite Ω) (X : Gamble Ω) :
    BddBelow (Set.image (fun P => expectedValue P X) K) :=
  ⟨-(∑ ω : Ω, |X ω|), by rintro _ ⟨P, _, rfl⟩; exact expectedValue_ge_neg_sum_abs P X⟩

/-- Finite credal lower probability is positively homogeneous. -/
theorem lowerProb_smul_of_nonneg {Ω : Type u} [Fintype Ω]
    (K : CredalSetFinite Ω) (r : ℝ) (hr : 0 ≤ r) (X : Gamble Ω) :
    lowerProb K (r • X) = r * lowerProb K X := by
  unfold lowerProb
  have hset : Set.image (fun P => expectedValue P (r • X)) K =
      r • Set.image (fun P => expectedValue P X) K := by
    ext y
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul,
      SingletonCredalLowerPrevision.expectedValue_smul]
    exact ⟨fun ⟨P, hP, h⟩ => ⟨_, ⟨P, hP, rfl⟩, h⟩,
           fun ⟨_, ⟨P, hP, rfl⟩, h⟩ => ⟨P, hP, h⟩⟩
  rw [hset, Real.sInf_smul_of_nonneg (a := r) hr]; rfl

/-- The finite credal lower envelope as a coherent lower prevision. -/
noncomputable def credalLowerPrevision {Ω : Type u} [Fintype Ω]
    (K : CredalSetFinite Ω) (hK : K.Nonempty) : LowerPrevision Ω where
  toFun := fun X => lowerProb K X
  lower_bound := fun X c hc =>
    le_csInf (hK.image _) fun _ ⟨P, _, hP⟩ =>
      hP ▸ SingletonCredalLowerPrevision.expectedValue_lower_bound P X c hc
  pos_homog := fun r X hr => lowerProb_smul_of_nonneg K r hr X
  superadd := fun X Y =>
    DesirableGambles.lowerProb_superadditive K hK X Y
      (expectedValue_image_bddBelow K X)
      (expectedValue_image_bddBelow K Y)
      (expectedValue_image_bddBelow K (X + Y))

@[simp] theorem credalLowerPrevision_apply {Ω : Type u} [Fintype Ω]
    (K : CredalSetFinite Ω) (hK : K.Nonempty) (X : Gamble Ω) :
    credalLowerPrevision K hK X = lowerProb K X := rfl

/-- The conjugate of the finite credal lower prevision is the finite credal
upper envelope. -/
theorem credalLowerPrevision_conjugate_apply {Ω : Type u} [Fintype Ω]
    (K : CredalSetFinite Ω) (hK : K.Nonempty) (X : Gamble Ω) :
    (credalLowerPrevision K hK).conjugate X = upperProb K X := by
  dsimp [LowerPrevision.conjugate, credalLowerPrevision, lowerProb, upperProb]
  have hset : Set.image (fun P => expectedValue P (-X)) K =
      -Set.image (fun P => expectedValue P X) K := by
    ext y
    simp only [Set.mem_image, Set.mem_neg, SingletonCredalLowerPrevision.expectedValue_neg]
    exact ⟨fun ⟨P, hP, h⟩ => ⟨P, hP, by linarith⟩, fun ⟨P, hP, h⟩ => ⟨P, hP, by linarith⟩⟩
  rw [hset, Real.sInf_neg]; ring

/-- The lower-prevision source associated with a finite credal set. -/
noncomputable def source {Ω : Type u} [Fintype Ω]
    (K : CredalSetFinite Ω) (hK : K.Nonempty) (X : Gamble Ω)
    (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (credibility : ℝ) (hc : credibility ∈ Set.Icc (0 : ℝ) 1) :
    LowerPrevisionITVSource Ω :=
  ⟨credalLowerPrevision K hK, X, hX, credibility, hc⟩

/-- For finite credal sets, the lower-prevision ITV view and finite
credal-envelope ITV view agree on both forced endpoints and on the selected
credibility coordinate. -/
theorem typedLowerPrevision_agrees_with_credalEnvelope {Ω : Type u} [Fintype Ω]
    (K : CredalSetFinite Ω) (hK : K.Nonempty) (X : Gamble Ω)
    (hX : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (credibility : ℝ) (hc : credibility ∈ Set.Icc (0 : ℝ) 1) :
    let lp : TypedITV (lowerPrevisionITVConstructor Ω) :=
      TypedITV.fromLowerPrevision (source K hK X hX credibility hc);
    let ce : TypedITV (credalEnvelopeITVConstructor Ω) :=
      TypedITV.fromCredalEnvelope ⟨K, X, hK, hX, credibility, hc⟩;
    lp.lower = ce.lower ∧ lp.upper = ce.upper ∧ lp.credibility = ce.credibility :=
  ⟨rfl, credalLowerPrevision_conjugate_apply K hK X, rfl⟩

end FiniteCredalLowerPrevision

/-! ## Finite desirable-gamble natural extension -/

namespace DesirableLowerPrevisionBridge

/-- Finite pointwise minimum of a gamble on a nonempty finite outcome space. -/
noncomputable def finiteMinimum {Ω : Type u} [Fintype Ω] [Nonempty Ω] (X : Gamble Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty X

theorem finiteMinimum_le_apply {Ω : Type u} [Fintype Ω] [Nonempty Ω] (X : Gamble Ω) (ω : Ω) :
    finiteMinimum X ≤ X ω :=
  Finset.inf'_le X (Finset.mem_univ ω)

theorem exists_apply_eq_finiteMinimum {Ω : Type u} [Fintype Ω] [Nonempty Ω] (X : Gamble Ω) :
    ∃ ω, X ω = finiteMinimum X := by
  obtain ⟨ω₀, _, hω₀_min⟩ := Finset.exists_min_image Finset.univ X Finset.univ_nonempty
  exact ⟨ω₀, (le_antisymm (finiteMinimum_le_apply X ω₀)
    (Finset.le_inf' _ _ fun ω _ => hω₀_min ω (Finset.mem_univ ω))).symm⟩

/-- The scalar set whose supremum defines the lower prevision induced by a
coherent desirable-gamble set.

`α` is acceptable exactly when buying `X` for price `α` leaves a desirable
gamble. -/
noncomputable def acceptablePrices {Ω : Type u}
    (C : CoherentDesirableSet Ω) (X : Gamble Ω) : Set ℝ :=
  {α : ℝ | (X - (fun _ => α)) ∈ C.D}

@[simp] theorem acceptablePrices_mem {Ω : Type u}
    (C : CoherentDesirableSet Ω) (X : Gamble Ω) (α : ℝ) :
    α ∈ acceptablePrices C X ↔ (X - (fun _ => α)) ∈ C.D := Iff.rfl

/-- On a finite nonempty outcome space, the acceptable price set is nonempty:
any price strictly below the finite minimum of the gamble leaves a sure gain. -/
theorem acceptablePrices_nonempty {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (X : Gamble Ω) :
    (acceptablePrices C X).Nonempty :=
  ⟨finiteMinimum X - 1, C.D2 _ fun ω => by
    have hm := finiteMinimum_le_apply X ω; dsimp; linarith⟩

/-- On a finite nonempty outcome space, the acceptable price set is bounded
above by the finite maximum of the gamble.  Otherwise the residual gamble would
be strictly negative everywhere, contradicting desirable-gamble coherence. -/
theorem acceptablePrices_bddAbove {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (X : Gamble Ω) :
    BddAbove (acceptablePrices C X) := by
  let M := Finset.univ.sup' Finset.univ_nonempty X
  refine ⟨M, fun α hα => by_contra fun hnot => ?_⟩
  have hlt : M < α := lt_of_not_ge hnot
  exact DesirableGambles.avoid_sure_loss C (X - (fun _ => α)) (fun ω => by
    have hXle : X ω ≤ M := Finset.le_sup' X (Finset.mem_univ ω); dsimp; linarith) hα

/-- The induced lower prevision satisfies Walley's lower-bound axiom on finite
nonempty outcome spaces.

The non-strict boundary price is recovered as the supremum of all strictly
lower acceptable prices. -/
theorem lowerPrevision_lower_bound {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (X : Gamble Ω) (c : ℝ) (hc : ∀ ω, c ≤ X ω) :
    c ≤ DesirableGambles.lowerPrevision C X := by
  change c ≤ sSup (acceptablePrices C X)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hle := le_csSup (acceptablePrices_bddAbove C X)
    (C.D2 (X - fun _ => c - ε) fun ω => by have := hc ω; dsimp; linarith)
  linarith

/-- The zero gamble has induced lower prevision zero. -/
theorem lowerPrevision_zero {Ω : Type u} (C : CoherentDesirableSet Ω) :
    DesirableGambles.lowerPrevision C (0 : Gamble Ω) = 0 := by
  change sSup (acceptablePrices C (0 : Gamble Ω)) = 0
  have hupper : ∀ α ∈ acceptablePrices C (0 : Gamble Ω), α ≤ 0 := fun α hα =>
    by_contra fun hnot =>
      have hαpos : 0 < α := lt_of_not_ge hnot
      DesirableGambles.avoid_sure_loss C ((0 : Gamble Ω) - fun _ => α)
        (fun ω => by dsimp; linarith) hα
  refine le_antisymm (csSup_le ⟨-1, C.D2 _ fun _ => by dsimp; norm_num⟩ hupper) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hle := le_csSup ⟨0, hupper⟩ (C.D2 ((0 : Gamble Ω) - fun _ => -ε) fun _ => by dsimp; linarith)
  linarith

/-- Positive scaling of a gamble scales its acceptable-price set. -/
theorem acceptablePrices_smul_eq {Ω : Type u}
    (C : CoherentDesirableSet Ω) (X : Gamble Ω) {r : ℝ} (hr : 0 < r) :
    acceptablePrices C (r • X) = r • acceptablePrices C X := by
  ext α
  constructor
  · intro hα
    refine ⟨α / r, ?_, by simpa [smul_eq_mul] using mul_div_cancel₀ α (ne_of_gt hr)⟩
    dsimp [acceptablePrices]
    convert C.D4 ((r • X) - fun _ => α) r⁻¹ hα (inv_pos.mpr hr) using 1
    funext ω; dsimp; field_simp [ne_of_gt hr]
  · rintro ⟨β, hβ, hβα⟩
    dsimp [acceptablePrices] at hβ ⊢
    convert C.D4 (X - fun _ => β) r hβ hr using 1
    funext ω; dsimp at hβα ⊢; rw [← hβα]; ring

/-- The induced lower prevision is positively homogeneous on finite nonempty
outcome spaces. -/
theorem lowerPrevision_pos_homog {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (r : ℝ) (X : Gamble Ω) (hr : 0 ≤ r) :
    DesirableGambles.lowerPrevision C (r • X) = r * DesirableGambles.lowerPrevision C X := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp [lowerPrevision_zero]
  · change sSup (acceptablePrices C (r • X)) = r * sSup (acceptablePrices C X)
    rw [acceptablePrices_smul_eq C X hrpos, Real.sSup_smul_of_nonneg hr]; simp [smul_eq_mul]

/-- Addition of acceptable prices is sound for the acceptable-price set of the
sum gamble. -/
theorem acceptablePrices_add_subset {Ω : Type u}
    (C : CoherentDesirableSet Ω) (X Y : Gamble Ω) :
    acceptablePrices C X + acceptablePrices C Y ⊆ acceptablePrices C (X + Y) := by
  rintro γ hγ
  rw [Set.mem_add] at hγ
  rcases hγ with ⟨a, ha, b, hb, hsum⟩
  dsimp [acceptablePrices] at ha hb ⊢
  rw [← hsum]
  convert C.D3 (X - fun _ => a) (Y - fun _ => b) ha hb using 1
  funext ω; dsimp; ring

/-- The induced lower prevision is superadditive on finite nonempty outcome
spaces. -/
theorem lowerPrevision_superadd {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (X Y : Gamble Ω) :
    DesirableGambles.lowerPrevision C X + DesirableGambles.lowerPrevision C Y ≤
      DesirableGambles.lowerPrevision C (X + Y) := by
  change sSup (acceptablePrices C X) + sSup (acceptablePrices C Y) ≤
    sSup (acceptablePrices C (X + Y))
  have hXne := acceptablePrices_nonempty C X
  have hYne := acceptablePrices_nonempty C Y
  rw [← csSup_add hXne (acceptablePrices_bddAbove C X) hYne (acceptablePrices_bddAbove C Y)]
  exact csSup_le (hXne.add hYne) fun _ hγ =>
    le_csSup (acceptablePrices_bddAbove C (X + Y)) (acceptablePrices_add_subset C X Y hγ)

/-- Finite coherent desirable-gamble sets induce genuine lower previsions via
Walley's natural-extension `sSup` formula.  This is the finite reverse
direction to the lower-prevision-to-desirable-set construction; it intentionally
does not assert the full infinite-dimensional natural-extension theorem. -/
noncomputable def finiteLowerPrevision {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) : LowerPrevision Ω where
  toFun := DesirableGambles.lowerPrevision C
  lower_bound := lowerPrevision_lower_bound C
  pos_homog := lowerPrevision_pos_homog C
  superadd := lowerPrevision_superadd C

@[simp] theorem finiteLowerPrevision_apply {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (X : Gamble Ω) :
    finiteLowerPrevision C X = DesirableGambles.lowerPrevision C X := rfl

end DesirableLowerPrevisionBridge

/-! ## Lower previsions as desirable-gamble sources -/

namespace LowerPrevisionDesirableBridge

/-- Regularity is the extra condition needed to turn the strict-positive
desirable-gamble axiom into a theorem for an arbitrary lower prevision.  It is
not a consequence of Walley's A1-A3 on infinite outcome spaces. -/
def Regular {Ω : Type u} (P : LowerPrevision Ω) : Prop :=
  ∀ X : Gamble Ω, (∀ ω, X ω > 0) → P X > 0

/-- A regular lower prevision induces a coherent desirable-gamble set by taking
desirable gambles to be exactly those with strictly positive lower prevision. -/
noncomputable def coherentDesirableSet {Ω : Type u}
    (P : LowerPrevision Ω) (hReg : Regular P) : CoherentDesirableSet Ω where
  D := {X | P X > 0}
  D1 := fun h => by change P (0 : Gamble Ω) > 0 at h; simp at h
  D2 := hReg
  D3 := fun X Y hX hY => by
    change P X > 0 at hX; change P Y > 0 at hY; change P (X + Y) > 0
    have := P.superadd X Y; linarith
  D4 := fun X c hX hc => by
    change P X > 0 at hX; change P (c • X) > 0
    rw [show P.toFun (c • X) = c * P.toFun X from P.pos_homog c X (le_of_lt hc)]
    exact mul_pos hc hX

@[simp] theorem coherentDesirableSet_mem {Ω : Type u}
    (P : LowerPrevision Ω) (hReg : Regular P) (X : Gamble Ω) :
    X ∈ (coherentDesirableSet P hReg).D ↔ P X > 0 := Iff.rfl

/-- On finite nonempty outcome spaces, every lower prevision is regular:
strict positivity has a positive finite minimum, and Walley's lower-bound axiom
pushes that minimum through the lower prevision. -/
theorem finite_regular {Ω : Type u} [Fintype Ω] [Nonempty Ω] (P : LowerPrevision Ω) :
    Regular P := fun X hX => by
  rcases DesirableLowerPrevisionBridge.exists_apply_eq_finiteMinimum X with ⟨ω₀, hω₀⟩
  have hPge := P.lower_bound X (DesirableLowerPrevisionBridge.finiteMinimum X)
    (DesirableLowerPrevisionBridge.finiteMinimum_le_apply X)
  have := hX ω₀; linarith

/-- The coherent desirable-gamble set induced by a lower prevision on a finite
nonempty outcome space. -/
noncomputable def finiteCoherentDesirableSet {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : LowerPrevision Ω) : CoherentDesirableSet Ω :=
  coherentDesirableSet P (finite_regular P)

@[simp] theorem finiteCoherentDesirableSet_mem {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : LowerPrevision Ω) (X : Gamble Ω) :
    X ∈ (finiteCoherentDesirableSet P).D ↔ P X > 0 := Iff.rfl

/-- A nonempty finite credal set therefore also induces a coherent
desirable-gamble set, through its finite lower envelope lower prevision. -/
noncomputable def finiteCredalCoherentDesirableSet {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (K : CredalSetFinite Ω) (hK : K.Nonempty) : CoherentDesirableSet Ω :=
  finiteCoherentDesirableSet (FiniteCredalLowerPrevision.credalLowerPrevision K hK)

@[simp] theorem finiteCredalCoherentDesirableSet_mem {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (K : CredalSetFinite Ω) (hK : K.Nonempty) (X : Gamble Ω) :
    X ∈ (finiteCredalCoherentDesirableSet K hK).D ↔ lowerProb K X > 0 := Iff.rfl

/-- Lower previsions assign a constant gamble its constant value.  This is the
cash-invariance part of Walley's A1-A3 package, derived rather than assumed. -/
theorem lowerPrevision_const {Ω : Type u} (P : LowerPrevision Ω) (c : ℝ) :
    P (Gamble.const c) = c := by
  apply le_antisymm
  · have hsup := P.superadd (Gamble.const c) (Gamble.const (-c))
    have hzero : (Gamble.const c : Gamble Ω) + Gamble.const (-c) = 0 := by
      funext ω; change c + -c = 0; ring
    rw [hzero, LowerPrevision.map_zero] at hsup
    have := P.lower_bound (Gamble.const (-c)) (-c) (fun _ => le_rfl)
    linarith
  · exact P.lower_bound (Gamble.const c) c (fun _ => le_rfl)

/-- Adding a constant gamble translates a lower prevision by that constant.
This is another cash-invariance consequence of A1-A3. -/
theorem lowerPrevision_add_const {Ω : Type u} (P : LowerPrevision Ω) (X : Gamble Ω) (c : ℝ) :
    P (X + Gamble.const c) = P X + c := by
  apply le_antisymm
  · have hsup := P.superadd (X + Gamble.const c) (Gamble.const (-c))
    have hback : (X + Gamble.const c) + Gamble.const (-c) = X := by
      funext ω; change (X ω + c) + -c = X ω; ring
    rw [hback, lowerPrevision_const] at hsup; linarith
  · have hsup := P.superadd X (Gamble.const c)
    rw [lowerPrevision_const] at hsup; linarith

/-- Subtracting a constant gamble translates a lower prevision by the negative
of that constant. -/
theorem lowerPrevision_sub_const {Ω : Type u} (P : LowerPrevision Ω) (X : Gamble Ω) (c : ℝ) :
    P (X - Gamble.const c) = P X - c := by
  have hsub : X - Gamble.const c = X + Gamble.const (-c) := by
    funext ω; change X ω - c = X ω + -c; ring
  rw [hsub, lowerPrevision_add_const]; ring

/-- The acceptable prices induced by the desirable set `{X | P X > 0}` are
exactly the open ray of prices below `P X`. -/
theorem coherentDesirableSet_acceptablePrices_eq_Iio {Ω : Type u}
    (P : LowerPrevision Ω) (hReg : Regular P) (X : Gamble Ω) :
    DesirableLowerPrevisionBridge.acceptablePrices (coherentDesirableSet P hReg) X =
      Set.Iio (P X) := by
  ext α
  rw [Set.mem_Iio,
    show (α ∈ DesirableLowerPrevisionBridge.acceptablePrices (coherentDesirableSet P hReg) X)
        = (P (X - Gamble.const α) > 0) from rfl,
    lowerPrevision_sub_const]
  constructor <;> intro h <;> linarith

/-- Regular lower previsions round-trip through their induced desirable-gamble
set and Walley's acceptable-price supremum. -/
theorem coherentDesirableSet_lowerPrevision_roundtrip {Ω : Type u}
    (P : LowerPrevision Ω) (hReg : Regular P) (X : Gamble Ω) :
    DesirableGambles.lowerPrevision (coherentDesirableSet P hReg) X = P X := by
  change sSup (DesirableLowerPrevisionBridge.acceptablePrices (coherentDesirableSet P hReg) X) = P X
  rw [coherentDesirableSet_acceptablePrices_eq_Iio P hReg X, csSup_Iio]

/-- On finite nonempty outcome spaces, the lower-prevision → desirable-set →
finite-natural-extension round-trip recovers the original lower prevision
pointwise. -/
theorem finiteCoherentDesirableSet_lowerPrevision_roundtrip_apply
    {Ω : Type u} [Fintype Ω] [Nonempty Ω] (P : LowerPrevision Ω) (X : Gamble Ω) :
    DesirableLowerPrevisionBridge.finiteLowerPrevision (finiteCoherentDesirableSet P) X = P X :=
  coherentDesirableSet_lowerPrevision_roundtrip P (finite_regular P) X

/-- On finite nonempty outcome spaces, the round-trip recovers the original
lower prevision as a structure, not merely as an informal correspondence. -/
theorem finiteCoherentDesirableSet_lowerPrevision_roundtrip
    {Ω : Type u} [Fintype Ω] [Nonempty Ω] (P : LowerPrevision Ω) :
    DesirableLowerPrevisionBridge.finiteLowerPrevision (finiteCoherentDesirableSet P) = P := by
  ext X; exact finiteCoherentDesirableSet_lowerPrevision_roundtrip_apply P X

/-- The finite strict reconstruction of a coherent desirable-gamble set:
project to the finite lower prevision, then reconstruct the strict desirable
set `{X | P X > 0}`.  This is the canonical finite representative retained by
the lower-prevision projection. -/
noncomputable def finiteStrictRoundTrip {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) : CoherentDesirableSet Ω :=
  finiteCoherentDesirableSet (DesirableLowerPrevisionBridge.finiteLowerPrevision C)

@[simp] theorem finiteStrictRoundTrip_mem {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (X : Gamble Ω) :
    X ∈ (finiteStrictRoundTrip C).D ↔ DesirableGambles.lowerPrevision C X > 0 := Iff.rfl

/-- Strict finite reconstruction preserves exactly the finite lower prevision
that it was built from. -/
theorem finiteStrictRoundTrip_finiteLowerPrevision_eq {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) :
    DesirableLowerPrevisionBridge.finiteLowerPrevision (finiteStrictRoundTrip C) =
      DesirableLowerPrevisionBridge.finiteLowerPrevision C :=
  finiteCoherentDesirableSet_lowerPrevision_roundtrip
    (DesirableLowerPrevisionBridge.finiteLowerPrevision C)

/-- Strict finite reconstruction factors through the lower-prevision
projection: if two coherent desirable-gamble sets induce the same finite lower
prevision, the strict desirable sets reconstructed from that projection have
the same membership set. -/
theorem same_finiteLowerPrevision_same_strictRoundTrip_D {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C D : CoherentDesirableSet Ω)
    (h : DesirableLowerPrevisionBridge.finiteLowerPrevision C =
      DesirableLowerPrevisionBridge.finiteLowerPrevision D) :
    (finiteCoherentDesirableSet (DesirableLowerPrevisionBridge.finiteLowerPrevision C)).D =
      (finiteCoherentDesirableSet (DesirableLowerPrevisionBridge.finiteLowerPrevision D)).D := by
  rw [h]

/-- Membership form of strict reconstruction factorization through the finite
lower-prevision projection. -/
theorem same_finiteLowerPrevision_same_strictRoundTrip_mem_iff
    {Ω : Type u} [Fintype Ω] [Nonempty Ω] (C D : CoherentDesirableSet Ω)
    (h : DesirableLowerPrevisionBridge.finiteLowerPrevision C =
      DesirableLowerPrevisionBridge.finiteLowerPrevision D) (X : Gamble Ω) :
    X ∈ (finiteCoherentDesirableSet (DesirableLowerPrevisionBridge.finiteLowerPrevision C)).D ↔
      X ∈ (finiteCoherentDesirableSet (DesirableLowerPrevisionBridge.finiteLowerPrevision D)).D := by
  rw [same_finiteLowerPrevision_same_strictRoundTrip_D C D h]

/-- Finite strict reconstruction is idempotent at the membership-set level:
once the lower-prevision projection has chosen its strict representative,
reconstructing again changes nothing. -/
theorem finiteStrictRoundTrip_idempotent_D {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) :
    (finiteStrictRoundTrip (finiteStrictRoundTrip C)).D = (finiteStrictRoundTrip C).D :=
  same_finiteLowerPrevision_same_strictRoundTrip_D (finiteStrictRoundTrip C) C
    (finiteStrictRoundTrip_finiteLowerPrevision_eq C)

/-- Membership form of finite strict reconstruction idempotence. -/
theorem finiteStrictRoundTrip_idempotent_mem_iff {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (X : Gamble Ω) :
    X ∈ (finiteStrictRoundTrip (finiteStrictRoundTrip C)).D ↔ X ∈ (finiteStrictRoundTrip C).D := by
  rw [finiteStrictRoundTrip_idempotent_D C]

/-- Coherent desirable-gamble sets are equal once their membership sets are
equal; the remaining fields are proof witnesses of the same D1-D4 laws. -/
theorem coherentDesirableSet_ext_D {Ω : Type u} {C D : CoherentDesirableSet Ω} (hD : C.D = D.D) :
    C = D := by
  cases C; cases D; simp at hD; subst hD; rfl

/-- A coherent desirable-gamble set is Archimedean/open when every desirable
gamble remains desirable after subtracting some strictly positive constant.

This is the extra condition needed for the strict lower-prevision view
`{X | P X > 0}` to recover the original desirable set, rather than only its
strict interior. -/
def ArchimedeanDesirableSet {Ω : Type u} (C : CoherentDesirableSet Ω) : Prop :=
  ∀ X : Gamble Ω, X ∈ C.D → ∃ ε : ℝ, 0 < ε ∧ X - Gamble.const ε ∈ C.D

/-- The strict desirable set induced by the finite natural extension is always
contained in the original coherent desirable set.  No openness hypothesis is
needed in this direction. -/
theorem finiteDesirableRoundTrip_subset_original {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) :
    (finiteCoherentDesirableSet (DesirableLowerPrevisionBridge.finiteLowerPrevision C)).D ⊆ C.D := by
  intro X hX
  have hsup : 0 < sSup (DesirableLowerPrevisionBridge.acceptablePrices C X) := hX
  rcases exists_lt_of_lt_csSup
    (DesirableLowerPrevisionBridge.acceptablePrices_nonempty C X) hsup with ⟨α, hα, hαpos⟩
  have hadd := C.D3 (X - fun _ => α) (fun _ => α) hα (C.D2 _ fun _ => hαpos)
  convert hadd using 1; funext ω; change X ω = (X ω - α) + α; ring

/-- Negative canary schema for the opposite round-trip: the strict
lower-prevision view cannot recover any gamble whose induced lower prevision is
nonpositive.  Thus a coherent desirable set with boundary desirable gambles is
not recovered by `{X | P X > 0}` without an openness/Archimedean hypothesis. -/
theorem nonpositive_lowerPrevision_not_recovered_by_strict_roundtrip
    {Ω : Type u} [Fintype Ω] [Nonempty Ω] (C : CoherentDesirableSet Ω) (X : Gamble Ω)
    (hBoundary : DesirableGambles.lowerPrevision C X ≤ 0) :
    X ∉ (finiteCoherentDesirableSet (DesirableLowerPrevisionBridge.finiteLowerPrevision C)).D :=
  fun hX => not_lt_of_ge hBoundary hX

/-- Under the Archimedean/open desirability condition, the original coherent
desirable set is contained in the strict desirable set induced by the finite
natural extension. -/
theorem original_subset_finiteDesirableRoundTrip_of_archimedean
    {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (hArch : ArchimedeanDesirableSet C) :
    C.D ⊆ (finiteCoherentDesirableSet (DesirableLowerPrevisionBridge.finiteLowerPrevision C)).D := by
  intro X hX
  rcases hArch X hX with ⟨ε, hεpos, hε⟩
  exact lt_of_lt_of_le hεpos (le_csSup (DesirableLowerPrevisionBridge.acceptablePrices_bddAbove C X) hε)

/-- For Archimedean/open coherent desirable sets, the finite
desirable-set → lower-prevision → strict-desirable-set round-trip recovers
membership exactly. -/
theorem finiteDesirableRoundTrip_mem_iff_of_archimedean {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (hArch : ArchimedeanDesirableSet C) (X : Gamble Ω) :
    X ∈ (finiteCoherentDesirableSet (DesirableLowerPrevisionBridge.finiteLowerPrevision C)).D ↔
      X ∈ C.D :=
  ⟨fun hX => finiteDesirableRoundTrip_subset_original C hX,
   fun hX => original_subset_finiteDesirableRoundTrip_of_archimedean C hArch hX⟩

/-- For Archimedean/open coherent desirable sets, the finite round-trip
recovers the original desirable-gamble membership set. -/
theorem finiteDesirableRoundTrip_D_eq_of_archimedean {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (hArch : ArchimedeanDesirableSet C) :
    (finiteCoherentDesirableSet (DesirableLowerPrevisionBridge.finiteLowerPrevision C)).D = C.D :=
  Set.ext (finiteDesirableRoundTrip_mem_iff_of_archimedean C hArch)

/-- Operator-named version of the one-way finite strict reconstruction law:
the canonical strict representative is always contained in the original
coherent desirable set. -/
theorem finiteStrictRoundTrip_subset_original {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) :
    (finiteStrictRoundTrip C).D ⊆ C.D :=
  finiteDesirableRoundTrip_subset_original C

/-- Operator-named boundary canary: a gamble whose induced lower prevision is
nonpositive is not recovered by finite strict reconstruction. -/
theorem finiteStrictRoundTrip_not_mem_of_nonpositive_lowerPrevision
    {Ω : Type u} [Fintype Ω] [Nonempty Ω] (C : CoherentDesirableSet Ω) (X : Gamble Ω)
    (hBoundary : DesirableGambles.lowerPrevision C X ≤ 0) :
    X ∉ (finiteStrictRoundTrip C).D :=
  nonpositive_lowerPrevision_not_recovered_by_strict_roundtrip C X hBoundary

/-- Under the Archimedean/open condition, finite strict reconstruction contains
the original coherent desirable set. -/
theorem original_subset_finiteStrictRoundTrip_of_archimedean {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (hArch : ArchimedeanDesirableSet C) :
    C.D ⊆ (finiteStrictRoundTrip C).D :=
  original_subset_finiteDesirableRoundTrip_of_archimedean C hArch

/-- Operator-named membership recovery law: Archimedean/open coherent desirable
sets are exactly the fixed points of finite strict reconstruction at the
membership level. -/
theorem finiteStrictRoundTrip_mem_iff_of_archimedean {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (hArch : ArchimedeanDesirableSet C) (X : Gamble Ω) :
    X ∈ (finiteStrictRoundTrip C).D ↔ X ∈ C.D :=
  finiteDesirableRoundTrip_mem_iff_of_archimedean C hArch X

/-- Operator-named set recovery law for Archimedean/open coherent desirable
sets. -/
theorem finiteStrictRoundTrip_D_eq_of_archimedean {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (hArch : ArchimedeanDesirableSet C) :
    (finiteStrictRoundTrip C).D = C.D :=
  finiteDesirableRoundTrip_D_eq_of_archimedean C hArch

/-- Full structure-level fixed-point law: on finite nonempty outcome spaces,
Archimedean/open coherent desirable-gamble sets are fixed by finite strict
reconstruction. -/
theorem finiteStrictRoundTrip_eq_of_archimedean {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) (hArch : ArchimedeanDesirableSet C) :
    finiteStrictRoundTrip C = C :=
  coherentDesirableSet_ext_D (finiteStrictRoundTrip_D_eq_of_archimedean C hArch)

/-- The strict desirable set induced by a finite lower prevision is always
Archimedean/open. -/
theorem finiteCoherentDesirableSet_archimedean {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : LowerPrevision Ω) :
    ArchimedeanDesirableSet (finiteCoherentDesirableSet P) := fun X hX => by
  replace hX : P X > 0 := hX
  refine ⟨P X / 2, by linarith, ?_⟩
  show P (X - Gamble.const (P X / 2)) > 0
  rw [lowerPrevision_sub_const]; linarith

/-- The finite strict reconstruction always lands in the Archimedean/open
desirable-gamble sets. -/
theorem finiteStrictRoundTrip_archimedean {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) :
    ArchimedeanDesirableSet (finiteStrictRoundTrip C) :=
  finiteCoherentDesirableSet_archimedean (DesirableLowerPrevisionBridge.finiteLowerPrevision C)

/-- Exact fixed-point characterization: a finite coherent desirable-gamble set
is fixed by strict lower-prevision reconstruction iff it is Archimedean/open. -/
theorem finiteStrictRoundTrip_eq_iff_archimedean {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C : CoherentDesirableSet Ω) :
    finiteStrictRoundTrip C = C ↔ ArchimedeanDesirableSet C :=
  ⟨fun h => h ▸ finiteStrictRoundTrip_archimedean C, finiteStrictRoundTrip_eq_of_archimedean C⟩

/-- Desirable-set inclusion makes the induced finite lower prevision monotone:
more accepted gambles give weakly larger acceptable prices. -/
theorem finiteLowerPrevision_mono_of_desirable_subset {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C D : CoherentDesirableSet Ω) (hCD : C.D ⊆ D.D) (X : Gamble Ω) :
    DesirableGambles.lowerPrevision C X ≤ DesirableGambles.lowerPrevision D X :=
  csSup_le (DesirableLowerPrevisionBridge.acceptablePrices_nonempty C X) fun _ hα =>
    le_csSup (DesirableLowerPrevisionBridge.acceptablePrices_bddAbove D X) (hCD hα)

/-- The finite strict reconstruction is monotone with respect to desirable-set
inclusion.  Together with subset and idempotence, this is the finite interior
operator law for the open/Archimedean representative retained by lower
prevision. -/
theorem finiteStrictRoundTrip_mono_D {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C D : CoherentDesirableSet Ω) (hCD : C.D ⊆ D.D) :
    (finiteStrictRoundTrip C).D ⊆ (finiteStrictRoundTrip D).D := fun X hX =>
  lt_of_lt_of_le (show 0 < DesirableGambles.lowerPrevision C X from hX)
    (finiteLowerPrevision_mono_of_desirable_subset C D hCD X)

/-- Universal property of finite strict reconstruction: it is the greatest
Archimedean/open coherent desirable-gamble subset retained below the original
coherent desirable set. -/
theorem finiteStrictRoundTrip_greatest_archimedean_subset_D {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C D : CoherentDesirableSet Ω) (hDArch : ArchimedeanDesirableSet D) (hDC : D.D ⊆ C.D) :
    D.D ⊆ (finiteStrictRoundTrip C).D := fun _ hX =>
  finiteStrictRoundTrip_mono_D D C hDC
    ((finiteStrictRoundTrip_D_eq_of_archimedean D hDArch).symm ▸ hX)

/-- Adjunction-style form of the finite strict reconstruction universal property:
for an Archimedean/open desirable set `D`, being below the canonical strict
representative of `C` is equivalent to being below `C` itself. -/
theorem finiteStrictRoundTrip_archimedean_subset_iff {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (C D : CoherentDesirableSet Ω) (hDArch : ArchimedeanDesirableSet D) :
    D.D ⊆ (finiteStrictRoundTrip C).D ↔ D.D ⊆ C.D :=
  ⟨fun hDC => hDC.trans (finiteStrictRoundTrip_subset_original C),
   finiteStrictRoundTrip_greatest_archimedean_subset_D C D hDArch⟩

/-- The strict positive cone of gambles.

Unlike the closed positive cone below, this desirable set is Archimedean/open on
finite nonempty outcome spaces: every strictly positive gamble has a positive
finite minimum, so it can be shifted downward a little while remaining
desirable. -/
def strictlyPositiveDesirableSet (Ω : Type u) [Nonempty Ω] : CoherentDesirableSet Ω where
  D := {X : Gamble Ω | ∀ ω, 0 < X ω}
  D1 := fun h => by have := h (Classical.choice ‹Nonempty Ω›); simp at this
  D2 := fun _ hX => hX
  D3 := fun _ _ hX hY ω => add_pos (hX ω) (hY ω)
  D4 := fun _ _ hX hc ω => by simpa using mul_pos hc (hX ω)

@[simp] theorem strictlyPositiveDesirableSet_mem_iff {Ω : Type u} [Nonempty Ω] (X : Gamble Ω) :
    X ∈ (strictlyPositiveDesirableSet Ω).D ↔ ∀ ω, 0 < X ω := Iff.rfl

/-- On finite nonempty outcome spaces, the strict positive cone is
Archimedean/open. -/
theorem strictlyPositiveDesirableSet_archimedean {Ω : Type u} [Fintype Ω] [Nonempty Ω] :
    ArchimedeanDesirableSet (strictlyPositiveDesirableSet Ω) := fun X hX => by
  rcases DesirableLowerPrevisionBridge.exists_apply_eq_finiteMinimum X with ⟨ω₀, hω₀⟩
  have hm_pos : 0 < DesirableLowerPrevisionBridge.finiteMinimum X := hω₀ ▸ hX ω₀
  refine ⟨DesirableLowerPrevisionBridge.finiteMinimum X / 2, by linarith, fun ω => ?_⟩
  have hm_le := DesirableLowerPrevisionBridge.finiteMinimum_le_apply X ω
  change 0 < X ω - DesirableLowerPrevisionBridge.finiteMinimum X / 2; linarith

/-- Positive contrast to the boundary canary: for the strict positive cone,
the finite desirable-set → lower-prevision → strict-desirable-set round-trip
does recover the original desirable set. -/
theorem strictlyPositiveDesirableSet_roundtrip_D_eq {Ω : Type u} [Fintype Ω] [Nonempty Ω] :
    (finiteCoherentDesirableSet
      (DesirableLowerPrevisionBridge.finiteLowerPrevision (strictlyPositiveDesirableSet Ω))).D =
      (strictlyPositiveDesirableSet Ω).D :=
  finiteDesirableRoundTrip_D_eq_of_archimedean _ strictlyPositiveDesirableSet_archimedean

/-- Membership version of the strict-positive contrast: after the finite
round-trip, a gamble is recovered exactly when it is strictly positive. -/
theorem strictlyPositiveDesirableSet_roundtrip_mem_iff
    {Ω : Type u} [Fintype Ω] [Nonempty Ω] (X : Gamble Ω) :
    X ∈ (finiteCoherentDesirableSet
      (DesirableLowerPrevisionBridge.finiteLowerPrevision (strictlyPositiveDesirableSet Ω))).D ↔
      (∀ ω, 0 < X ω) := by
  rw [strictlyPositiveDesirableSet_roundtrip_D_eq]; rfl

/-- The acceptable prices of a gamble in the strict positive cone are exactly
the open ray below its finite pointwise minimum. -/
theorem strictlyPositiveDesirableSet_acceptablePrices_eq_Iio
    {Ω : Type u} [Fintype Ω] [Nonempty Ω] (X : Gamble Ω) :
    DesirableLowerPrevisionBridge.acceptablePrices (strictlyPositiveDesirableSet Ω) X =
      Set.Iio (DesirableLowerPrevisionBridge.finiteMinimum X) := by
  ext α
  dsimp [DesirableLowerPrevisionBridge.acceptablePrices]
  rw [Set.mem_Iio]
  constructor
  · intro hα
    rcases DesirableLowerPrevisionBridge.exists_apply_eq_finiteMinimum X with ⟨ω₀, hω₀⟩
    have hω := hα ω₀; dsimp at hω; linarith
  · intro hα ω
    have hmle := DesirableLowerPrevisionBridge.finiteMinimum_le_apply X ω; dsimp; linarith

/-- The lower prevision induced by the strict positive cone is the finite
pointwise minimum.  This is the vacuous lower expectation on a finite outcome
space. -/
theorem strictlyPositiveDesirableSet_lowerPrevision_eq_finiteMinimum
    {Ω : Type u} [Fintype Ω] [Nonempty Ω] (X : Gamble Ω) :
    DesirableGambles.lowerPrevision (strictlyPositiveDesirableSet Ω) X =
      DesirableLowerPrevisionBridge.finiteMinimum X := by
  change sSup (DesirableLowerPrevisionBridge.acceptablePrices (strictlyPositiveDesirableSet Ω) X) = _
  rw [strictlyPositiveDesirableSet_acceptablePrices_eq_Iio X, csSup_Iio]

/-- The closed positive cone of nonzero nonnegative gambles.

It is coherent as a D1-D4 desirable set, but it is not Archimedean/open: a
gamble that touches the boundary at zero cannot be shifted downward by any
strictly positive constant while staying nonnegative. -/
def nonnegativeNonzeroDesirableSet (Ω : Type u) [Nonempty Ω] : CoherentDesirableSet Ω where
  D := {X : Gamble Ω | (∀ ω, 0 ≤ X ω) ∧ ∃ ω, 0 < X ω}
  D1 := fun ⟨_, ⟨ω, hpos⟩⟩ => by simp at hpos
  D2 := fun _ hX => ⟨fun ω => le_of_lt (hX ω), Classical.choice ‹Nonempty Ω›, hX _⟩
  D3 := fun _ _ ⟨hXn, ⟨ω, hXp⟩⟩ ⟨hYn, _⟩ =>
    ⟨fun ω' => add_nonneg (hXn ω') (hYn ω'), ω, by have := hYn ω; dsimp; linarith⟩
  D4 := fun _ _ ⟨hXn, ⟨ω, hXp⟩⟩ hc =>
    ⟨fun ω' => by simpa using mul_nonneg (le_of_lt hc) (hXn ω'), ω, by simpa using mul_pos hc hXp⟩

@[simp] theorem nonnegativeNonzeroDesirableSet_mem_iff {Ω : Type u} [Nonempty Ω] (X : Gamble Ω) :
    X ∈ (nonnegativeNonzeroDesirableSet Ω).D ↔ (∀ ω, 0 ≤ X ω) ∧ ∃ ω, 0 < X ω := Iff.rfl

/-- The closed positive cone induces the same finite lower prevision as the
strict positive cone: the finite pointwise minimum.  The lower-prevision
projection therefore forgets the boundary distinction between `X > 0` and
`X ≥ 0` with `X ≠ 0`. -/
theorem nonnegativeNonzeroDesirableSet_lowerPrevision_eq_finiteMinimum
    {Ω : Type u} [Fintype Ω] [Nonempty Ω] (X : Gamble Ω) :
    DesirableGambles.lowerPrevision (nonnegativeNonzeroDesirableSet Ω) X =
      DesirableLowerPrevisionBridge.finiteMinimum X := by
  apply le_antisymm
  · refine csSup_le (DesirableLowerPrevisionBridge.acceptablePrices_nonempty _ X) fun α hα => ?_
    rcases DesirableLowerPrevisionBridge.exists_apply_eq_finiteMinimum X with ⟨ω₀, hω₀⟩
    have hω := hα.1 ω₀; dsimp at hω; linarith
  · change DesirableLowerPrevisionBridge.finiteMinimum X ≤
      sSup (DesirableLowerPrevisionBridge.acceptablePrices (nonnegativeNonzeroDesirableSet Ω) X)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hmem : DesirableLowerPrevisionBridge.finiteMinimum X - ε ∈
        DesirableLowerPrevisionBridge.acceptablePrices (nonnegativeNonzeroDesirableSet Ω) X :=
      ⟨fun ω => by have := DesirableLowerPrevisionBridge.finiteMinimum_le_apply X ω; dsimp; linarith,
       Classical.choice ‹Nonempty Ω›, by
        have := DesirableLowerPrevisionBridge.finiteMinimum_le_apply X (Classical.choice ‹Nonempty Ω›)
        dsimp; linarith⟩
    have hle := le_csSup (DesirableLowerPrevisionBridge.acceptablePrices_bddAbove _ X) hmem
    linarith

/-- Exact mechanism of the strict/open boundary loss: the strict and closed
positive cones induce the same finite lower prevision, even though the closed
cone has extra boundary gambles that the strict reconstruction later drops. -/
theorem positiveCones_induce_same_lowerPrevision
    {Ω : Type u} [Fintype Ω] [Nonempty Ω] (X : Gamble Ω) :
    DesirableGambles.lowerPrevision (strictlyPositiveDesirableSet Ω) X =
      DesirableGambles.lowerPrevision (nonnegativeNonzeroDesirableSet Ω) X := by
  rw [strictlyPositiveDesirableSet_lowerPrevision_eq_finiteMinimum,
    nonnegativeNonzeroDesirableSet_lowerPrevision_eq_finiteMinimum]

/-- The strict/open and closed positive cones are identified by the finite
desirable-set → lower-prevision projection.  This is the projection-level form
of `positiveCones_induce_same_lowerPrevision`: lower previsions remember the
forced buying prices, not every boundary membership decision in the source
desirable-gamble set. -/
theorem positiveCones_induce_same_finiteLowerPrevision {Ω : Type u} [Fintype Ω] [Nonempty Ω] :
    DesirableLowerPrevisionBridge.finiteLowerPrevision (strictlyPositiveDesirableSet Ω) =
      DesirableLowerPrevisionBridge.finiteLowerPrevision (nonnegativeNonzeroDesirableSet Ω) := by
  ext X; exact positiveCones_induce_same_lowerPrevision X

/-- Exact canonicalization result: if the closed positive cone is projected to
a finite lower prevision and then reconstructed by the strict/open
lower-prevision-to-desirable-set rule, the recovered set is exactly the strict
positive cone.  This is the general finite version of the Bool boundary
canary. -/
theorem nonnegativeNonzeroDesirableSet_strictRoundTrip_D_eq_strictlyPositive
    {Ω : Type u} [Fintype Ω] [Nonempty Ω] :
    (finiteCoherentDesirableSet
      (DesirableLowerPrevisionBridge.finiteLowerPrevision (nonnegativeNonzeroDesirableSet Ω))).D =
      (strictlyPositiveDesirableSet Ω).D := by
  rw [← positiveCones_induce_same_finiteLowerPrevision]
  exact strictlyPositiveDesirableSet_roundtrip_D_eq

/-- Membership form of the finite canonicalization result: the strict
round-trip of the closed positive cone recovers precisely the strictly positive
gambles. -/
theorem nonnegativeNonzeroDesirableSet_strictRoundTrip_mem_iff
    {Ω : Type u} [Fintype Ω] [Nonempty Ω] (X : Gamble Ω) :
    X ∈ (finiteCoherentDesirableSet
      (DesirableLowerPrevisionBridge.finiteLowerPrevision (nonnegativeNonzeroDesirableSet Ω))).D ↔
      (∀ ω, 0 < X ω) := by
  rw [nonnegativeNonzeroDesirableSet_strictRoundTrip_D_eq_strictlyPositive]; rfl

/-- The finite Bool boundary gamble: zero at `false`, one at `true`. -/
def boolBoundaryGamble : Gamble Bool := fun b => if b then 1 else 0

@[simp] theorem boolBoundaryGamble_false : boolBoundaryGamble false = 0 := rfl

@[simp] theorem boolBoundaryGamble_true : boolBoundaryGamble true = 1 := rfl

/-- The Bool boundary gamble is desirable in the closed positive cone. -/
theorem boolBoundaryGamble_mem_nonnegativeNonzero :
    boolBoundaryGamble ∈ (nonnegativeNonzeroDesirableSet Bool).D :=
  ⟨fun b => by cases b <;> norm_num [boolBoundaryGamble], ⟨true, by norm_num [boolBoundaryGamble]⟩⟩

/-- The Bool boundary gamble is not desirable in the strict positive cone,
because its `false` coordinate is exactly zero. -/
theorem boolBoundaryGamble_not_mem_strictlyPositive :
    boolBoundaryGamble ∉ (strictlyPositiveDesirableSet Bool).D := fun hmem => by
  have := hmem false; simp [boolBoundaryGamble] at this

/-- The strict/open and closed positive cones are genuinely different on Bool. -/
theorem strictAndClosedPositiveCones_distinct_bool :
    (strictlyPositiveDesirableSet Bool).D ≠ (nonnegativeNonzeroDesirableSet Bool).D := fun hEq =>
  boolBoundaryGamble_not_mem_strictlyPositive (hEq ▸ boolBoundaryGamble_mem_nonnegativeNonzero)

/-- Concrete projection non-injectivity: on Bool, two distinct coherent
desirable-gamble sets induce the same finite lower prevision. -/
theorem bool_positiveCones_projection_not_injective :
    (strictlyPositiveDesirableSet Bool).D ≠ (nonnegativeNonzeroDesirableSet Bool).D ∧
      DesirableLowerPrevisionBridge.finiteLowerPrevision (strictlyPositiveDesirableSet Bool) =
        DesirableLowerPrevisionBridge.finiteLowerPrevision (nonnegativeNonzeroDesirableSet Bool) :=
  ⟨strictAndClosedPositiveCones_distinct_bool, positiveCones_induce_same_finiteLowerPrevision⟩

/-- The boundary gamble's acceptable-price supremum is exactly zero in the
closed positive cone.  Price zero itself is acceptable, but every positive price
makes the `false` coordinate negative. -/
theorem boolBoundaryGamble_lowerPrevision_eq_zero :
    DesirableGambles.lowerPrevision (nonnegativeNonzeroDesirableSet Bool) boolBoundaryGamble = 0 := by
  rw [nonnegativeNonzeroDesirableSet_lowerPrevision_eq_finiteMinimum]
  exact le_antisymm
    (DesirableLowerPrevisionBridge.finiteMinimum_le_apply boolBoundaryGamble false)
    (Finset.le_inf' _ _ fun b _ => by cases b <;> norm_num [boolBoundaryGamble])

/-- Concrete boundary canary: the Bool boundary gamble is genuinely desirable
in the closed positive cone, has induced lower prevision exactly zero, and is
therefore dropped by the strict lower-prevision-to-desirable-set round-trip. -/
theorem concreteBool_boundary_desirable_not_recovered_by_strict_roundtrip :
    boolBoundaryGamble ∈ (nonnegativeNonzeroDesirableSet Bool).D ∧
      DesirableGambles.lowerPrevision (nonnegativeNonzeroDesirableSet Bool) boolBoundaryGamble = 0 ∧
      boolBoundaryGamble ∉ (finiteCoherentDesirableSet
        (DesirableLowerPrevisionBridge.finiteLowerPrevision (nonnegativeNonzeroDesirableSet Bool))).D :=
  ⟨boolBoundaryGamble_mem_nonnegativeNonzero, boolBoundaryGamble_lowerPrevision_eq_zero,
   nonpositive_lowerPrevision_not_recovered_by_strict_roundtrip _ _
     (le_of_eq boolBoundaryGamble_lowerPrevision_eq_zero)⟩

/-- The closed positive cone is not Archimedean/open. -/
theorem nonnegativeNonzeroBool_not_archimedean :
    ¬ ArchimedeanDesirableSet (nonnegativeNonzeroDesirableSet Bool) := fun hArch => by
  rcases hArch boolBoundaryGamble boolBoundaryGamble_mem_nonnegativeNonzero with ⟨ε, hεpos, hεmem⟩
  have hfalse : 0 ≤ -ε := by simpa [boolBoundaryGamble] using hεmem.1 false
  linarith

/-- Concrete set-level canary: without Archimedean openness, the finite
desirable-set → lower-prevision → strict-desirable-set round-trip need not
recover the original desirable-gamble set. -/
theorem concreteBool_boundary_roundtrip_set_ne_original :
    (finiteCoherentDesirableSet
      (DesirableLowerPrevisionBridge.finiteLowerPrevision (nonnegativeNonzeroDesirableSet Bool))).D ≠
      (nonnegativeNonzeroDesirableSet Bool).D := fun hEq =>
  concreteBool_boundary_desirable_not_recovered_by_strict_roundtrip.2.2
    (hEq ▸ boolBoundaryGamble_mem_nonnegativeNonzero)

end LowerPrevisionDesirableBridge

/-! ## Credal projection tower: envelope plus chosen evidence coordinate -/

/-- A finite credal projection tower separates the imprecise-probability object
from the evidence-weight coordinate used as the displayed credibility.

The credal set and gamble force lower/upper endpoints.  The coordinate and
nonnegative evidence weight select the credibility display.  This is the
smallest typed object that makes the tower explicit:

`credal set + query` → forced envelope, and
`coordinate + weight` → selected confidence. -/
structure CredalProjectionTower (Ω : Type u) [Fintype Ω] where
  credal : CredalSetFinite Ω
  credal_nonempty : credal.Nonempty
  gamble : Gamble Ω
  gamble_in_unit : ∀ ω, gamble ω ∈ Set.Icc 0 1
  coordinate : EvidenceWeightCoordinate
  coordinate_unit : UnitIcoOnNonneg coordinate
  weight : ℝ
  weight_nonneg : 0 ≤ weight

namespace CredalProjectionTower

/-- The selected credibility display is the chosen coordinate applied to the
evidence weight. -/
noncomputable def credibilityDisplay {Ω : Type u} [Fintype Ω]
    (t : CredalProjectionTower Ω) : ℝ :=
  t.coordinate.encode t.weight

/-- The same selected display as a typed confidence value retaining coordinate
provenance. -/
noncomputable def typedConfidence {Ω : Type u} [Fintype Ω]
    (t : CredalProjectionTower Ω) : TypedConfidence t.coordinate :=
  TypedConfidence.ofWeight t.coordinate t.weight

@[simp] theorem typedConfidence_display {Ω : Type u} [Fintype Ω] (t : CredalProjectionTower Ω) :
    t.typedConfidence.display = t.credibilityDisplay := rfl

/-- The selected typed confidence decodes back to the tower's evidence weight. -/
@[simp] theorem typedConfidence_weight {Ω : Type u} [Fintype Ω] (t : CredalProjectionTower Ω) :
    t.typedConfidence.weight = t.weight :=
  TypedConfidence.weight_ofWeight t.coordinate t.weight_nonneg

/-- The coordinate admissibility hypothesis makes the selected credibility a
valid raw ITV credibility coordinate. -/
theorem credibilityDisplay_in_unit {Ω : Type u} [Fintype Ω] (t : CredalProjectionTower Ω) :
    t.credibilityDisplay ∈ Set.Icc 0 1 :=
  let h := t.coordinate_unit t.weight_nonneg
  ⟨h.1, le_of_lt h.2⟩

/-- Forget the tower to the finite credal-envelope source expected by the
typed ITV semantics. -/
noncomputable def toEnvelopeSource {Ω : Type u} [Fintype Ω]
    (t : CredalProjectionTower Ω) : CredalEnvelopeITVSource Ω :=
  ⟨t.credal, t.gamble, t.credal_nonempty, t.gamble_in_unit,
   t.credibilityDisplay, t.credibilityDisplay_in_unit⟩

/-- Project the tower to a typed ITV. -/
noncomputable def toTypedITV {Ω : Type u} [Fintype Ω]
    (t : CredalProjectionTower Ω) : TypedITV (credalEnvelopeITVConstructor Ω) :=
  TypedITV.fromCredalEnvelope t.toEnvelopeSource

@[simp] theorem lower_toTypedITV {Ω : Type u} [Fintype Ω] (t : CredalProjectionTower Ω) :
    t.toTypedITV.lower = lowerProb t.credal t.gamble := rfl

@[simp] theorem upper_toTypedITV {Ω : Type u} [Fintype Ω] (t : CredalProjectionTower Ω) :
    t.toTypedITV.upper = upperProb t.credal t.gamble := rfl

@[simp] theorem credibility_toTypedITV {Ω : Type u} [Fintype Ω] (t : CredalProjectionTower Ω) :
    t.toTypedITV.credibility = t.credibilityDisplay := rfl

/-- The tower's midpoint point-estimate view.  Lower/upper are forced by the
credal envelope; this is the current midpoint projection of that envelope. -/
noncomputable def midpointDisplay {Ω : Type u} [Fintype Ω] (t : CredalProjectionTower Ω) : ℝ :=
  t.toTypedITV.midpoint

/-- The midpoint view of a credal projection tower is exactly the average of
the forced lower/upper envelope. -/
@[simp] theorem midpointDisplay_eq_credal_average {Ω : Type u} [Fintype Ω]
    (t : CredalProjectionTower Ω) :
    t.midpointDisplay = (lowerProb t.credal t.gamble + upperProb t.credal t.gamble) / 2 := rfl

/-- The forced lower envelope is below the tower's midpoint view. -/
theorem lower_le_midpointDisplay {Ω : Type u} [Fintype Ω] (t : CredalProjectionTower Ω) :
    t.toTypedITV.lower ≤ t.midpointDisplay :=
  TypedITV.lower_le_midpoint t.toTypedITV

/-- The tower's midpoint view is below the forced upper envelope. -/
theorem midpointDisplay_le_upper {Ω : Type u} [Fintype Ω] (t : CredalProjectionTower Ω) :
    t.midpointDisplay ≤ t.toTypedITV.upper :=
  TypedITV.midpoint_le_upper t.toTypedITV

/-- The bridge law that identifies evidence credibility with the complement of
credal imprecision.  It is deliberately an explicit hypothesis, not a generic
property of credal envelopes. -/
def WidthComplementBridge {Ω : Type u} [Fintype Ω] (t : CredalProjectionTower Ω) : Prop :=
  t.toTypedITV.width + t.toTypedITV.credibility = 1

/-- Once the width-complement bridge is assumed, the selected display is forced
to be the complement of the envelope width. -/
theorem widthComplementBridge_forces_display {Ω : Type u} [Fintype Ω]
    (t : CredalProjectionTower Ω) (h : t.WidthComplementBridge) :
    t.credibilityDisplay = 1 - t.toTypedITV.width := by
  have hsum : t.toTypedITV.width + t.credibilityDisplay = 1 := h
  linarith

/-- Even fixing the credal envelope and evidence weight does not determine the
displayed credibility unless the coordinate is fixed.  PLN odds and the
reserve-half coordinate both decode the same weight `1`, but display different
credibilities for the same lower/upper envelope. -/
theorem same_weight_can_display_different_credibility
    {Ω : Type u} [Fintype Ω]
    (K : CredalSetFinite Ω) (hK : K.Nonempty)
    (f : Gamble Ω) (hf : ∀ ω, f ω ∈ Set.Icc 0 1) :
    let x : CredalProjectionTower Ω :=
      ⟨K, hK, f, hf, plnOddsCoordinate 1 (by norm_num),
       plnOddsCoordinate_encode_in_Ico 1 (by norm_num), 1, by norm_num⟩
    let y : CredalProjectionTower Ω :=
      ⟨K, hK, f, hf, reserveHalfCoordinate 1 (by norm_num),
       reserveHalfCoordinate_encode_in_Ico 1 (by norm_num), 1, by norm_num⟩
    x.toTypedITV.lower = y.toTypedITV.lower ∧
      x.toTypedITV.upper = y.toTypedITV.upper ∧
      x.toTypedITV.credibility ≠ y.toTypedITV.credibility ∧
      x.typedConfidence.weight = y.typedConfidence.weight := by
  dsimp [toTypedITV, toEnvelopeSource, credibilityDisplay, typedConfidence,
    TypedITV.lower, TypedITV.upper, TypedITV.credibility, TypedITV.value,
    TypedITV.fromCredalEnvelope, credalEnvelopeITVConstructor, credalEnvelopeITV,
    TypedConfidence.weight, TypedConfidence.ofWeight, plnOddsCoordinate, reserveHalfCoordinate]
  norm_num

/-- Fixing the coordinate and evidence weight fixes the displayed confidence,
independently of which credal envelope is being queried. -/
theorem same_coordinate_weight_forces_same_confidence
    {Ω : Type u} [Fintype Ω]
    (K₁ K₂ : CredalSetFinite Ω) (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (f : Gamble Ω) (hf : ∀ ω, f ω ∈ Set.Icc 0 1)
    (χ : EvidenceWeightCoordinate) (hχ : UnitIcoOnNonneg χ) (w : ℝ) (hw : 0 ≤ w) :
    let x : CredalProjectionTower Ω := ⟨K₁, hK₁, f, hf, χ, hχ, w, hw⟩
    let y : CredalProjectionTower Ω := ⟨K₂, hK₂, f, hf, χ, hχ, w, hw⟩
    x.toTypedITV.credibility = y.toTypedITV.credibility ∧
      x.typedConfidence.weight = y.typedConfidence.weight :=
  ⟨rfl, by simp [typedConfidence_weight]⟩

/-- Dually, even with the same coordinate and evidence weight, changing the
retained credal source can change the lower envelope while leaving displayed
confidence and decoded evidence weight unchanged. -/
theorem same_confidence_can_have_different_credal_envelope
    {Ω : Type u} [Fintype Ω]
    (K₁ K₂ : CredalSetFinite Ω) (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (f : Gamble Ω) (hf : ∀ ω, f ω ∈ Set.Icc 0 1)
    (χ : EvidenceWeightCoordinate) (hχ : UnitIcoOnNonneg χ) (w : ℝ) (hw : 0 ≤ w)
    (hLower : lowerProb K₁ f ≠ lowerProb K₂ f) :
    let x : CredalProjectionTower Ω := ⟨K₁, hK₁, f, hf, χ, hχ, w, hw⟩
    let y : CredalProjectionTower Ω := ⟨K₂, hK₂, f, hf, χ, hχ, w, hw⟩
    x.toTypedITV.credibility = y.toTypedITV.credibility ∧
      x.typedConfidence.weight = y.typedConfidence.weight ∧
        x.toTypedITV.lower ≠ y.toTypedITV.lower :=
  ⟨rfl, by simp [typedConfidence_weight], hLower⟩

/-- The Bool distribution assigning all mass to `false`. -/
def boolFalseProbDist : ProbDist Bool where
  prob b := if b then 0 else 1
  non_neg := fun b => by cases b <;> norm_num
  sum_one := by simp

/-- The Bool distribution assigning all mass to `true`. -/
def boolTrueProbDist : ProbDist Bool where
  prob b := if b then 1 else 0
  non_neg := fun b => by cases b <;> norm_num
  sum_one := by simp

/-- The unit gamble that asks whether the Bool state is `true`. -/
def boolTruthGamble : Gamble Bool := fun b => if b then 1 else 0

@[simp] theorem boolTruthGamble_in_unit : ∀ b, boolTruthGamble b ∈ Set.Icc (0 : ℝ) 1 := fun b => by
  cases b <;> norm_num [boolTruthGamble]

@[simp] theorem boolFalse_lowerProb_eq_zero :
    lowerProb (Set.singleton boolFalseProbDist) boolTruthGamble = 0 := by
  rw [DesirableGambles.lowerProb_singleton_eq_expectedValue]
  simp [expectedValue, boolFalseProbDist, boolTruthGamble]

@[simp] theorem boolTrue_lowerProb_eq_one :
    lowerProb (Set.singleton boolTrueProbDist) boolTruthGamble = 1 := by
  rw [DesirableGambles.lowerProb_singleton_eq_expectedValue]
  simp [expectedValue, boolTrueProbDist, boolTruthGamble]

/-- Concrete lower-envelope separation used by the finite Bool canary. -/
theorem bool_singleton_lowerProb_different :
    lowerProb (Set.singleton boolFalseProbDist) boolTruthGamble ≠
      lowerProb (Set.singleton boolTrueProbDist) boolTruthGamble := by
  rw [boolFalse_lowerProb_eq_zero, boolTrue_lowerProb_eq_one]; norm_num

/-- Concrete finite canary: two singleton Bool credal sets give the same
displayed confidence under the same coordinate and evidence weight, but force
different lower envelopes for the truth-indicator query. -/
theorem concreteBool_same_confidence_different_credal_envelope :
    let x : CredalProjectionTower Bool :=
      ⟨Set.singleton boolFalseProbDist, ⟨boolFalseProbDist, rfl⟩,
       boolTruthGamble, boolTruthGamble_in_unit,
       plnOddsCoordinate 1 (by norm_num), plnOddsCoordinate_encode_in_Ico 1 (by norm_num),
       1, by norm_num⟩
    let y : CredalProjectionTower Bool :=
      ⟨Set.singleton boolTrueProbDist, ⟨boolTrueProbDist, rfl⟩,
       boolTruthGamble, boolTruthGamble_in_unit,
       plnOddsCoordinate 1 (by norm_num), plnOddsCoordinate_encode_in_Ico 1 (by norm_num),
       1, by norm_num⟩
    x.toTypedITV.credibility = y.toTypedITV.credibility ∧
      x.typedConfidence.weight = y.typedConfidence.weight ∧
      x.toTypedITV.lower = 0 ∧
      y.toTypedITV.lower = 1 ∧
      x.toTypedITV.lower ≠ y.toTypedITV.lower :=
  ⟨rfl, by simp [typedConfidence_weight],
   boolFalse_lowerProb_eq_zero, boolTrue_lowerProb_eq_one, bool_singleton_lowerProb_different⟩

end CredalProjectionTower

/-- A singleton family of Knuth-Skilling `Θ` completions has no interval spread:
the induced interval semantics is just the point semantics duplicated as lower
and upper. -/
theorem thetaSingleton_collapses_to_point
    {α β : Type*} [CompleteLattice β] (Θ₀ : α → β) :
    Mettapedia.ProbabilityTheory.Hypercube.ThetaSemantics.intervalOfFamily
        (Set.singleton Θ₀) = ⟨Θ₀, Θ₀⟩ :=
  Mettapedia.ProbabilityTheory.Hypercube.ThetaSemantics.intervalOfFamily_singleton Θ₀

/-- The existing Walley ITV bounds are the lower/upper true-event expectations
of the binary IDM credal set.  The ITV's `credibility` field remains a separate
evidence-concentration coordinate. -/
theorem walleyCredalEnvelope_matches_ITV_bounds (e : BinaryEvidence) (s : ℝ) (hs : 0 < s) :
    lowerProb (WalleyBinaryIDM.credalSetOfEvidence e s hs) WalleyBinaryIDM.trueGamble =
        (ITV.fromWalleyIDMPredictive e s hs).lower ∧
      upperProb (WalleyBinaryIDM.credalSetOfEvidence e s hs) WalleyBinaryIDM.trueGamble =
        (ITV.fromWalleyIDMPredictive e s hs).upper :=
  WalleyBinaryIDM.credal_envelope_matches_Walley_ITV_bounds e s hs

/-- Multinomial IDM category envelopes have the same width law as the binary
slice whenever there is another category to receive all prior mass.  This is the
honest categorical lift of the binary Walley bridge; the degenerate one-category
case is intentionally excluded. -/
theorem walleyMultinomial_category_width
    {k : ℕ} (e : EvidenceDirichlet.MultiEvidence k)
    (s : ℝ) (hs : 0 < s) (i j : Fin k) (hji : j ≠ i) :
    upperProb (WalleyMultinomialIDM.credalSet e s hs) (WalleyMultinomialIDM.categoryGamble i) -
      lowerProb (WalleyMultinomialIDM.credalSet e s hs) (WalleyMultinomialIDM.categoryGamble i) =
      s / ((e.total : ℝ) + s) :=
  WalleyMultinomialIDM.category_width_eq_idmWidth_of_other e s hs i j hji

/-- The multinomial credal-set category envelope agrees with the existing
`EvidenceDirichlet` IDM lower/upper/width formulas.  The lower endpoint and
width need a distinct category to receive the unknown prior mass. -/
theorem walleyMultinomial_category_envelope_matches_EvidenceDirichlet
    {k : ℕ} (ctx : EvidenceDirichlet.IDMPredictiveContext)
    (e : EvidenceDirichlet.MultiEvidence k) (i j : Fin k) (hji : j ≠ i) :
    lowerProb (WalleyMultinomialIDM.credalSet e ctx.s ctx.s_pos)
        (WalleyMultinomialIDM.categoryGamble i) = EvidenceDirichlet.idmLower ctx e i ∧
      upperProb (WalleyMultinomialIDM.credalSet e ctx.s ctx.s_pos)
        (WalleyMultinomialIDM.categoryGamble i) = EvidenceDirichlet.idmUpper ctx e i ∧
      upperProb (WalleyMultinomialIDM.credalSet e ctx.s ctx.s_pos)
        (WalleyMultinomialIDM.categoryGamble i) -
      lowerProb (WalleyMultinomialIDM.credalSet e ctx.s ctx.s_pos)
        (WalleyMultinomialIDM.categoryGamble i) = EvidenceDirichlet.idmWidth ctx e :=
  ⟨WalleyMultinomialIDM.lowerProb_categoryGamble_eq_idmLower_of_other ctx e i j hji,
   WalleyMultinomialIDM.upperProb_categoryGamble_eq_idmUpper ctx e i,
   WalleyMultinomialIDM.category_width_eq_EvidenceDirichlet_idmWidth_of_other ctx e i j hji⟩

/-- In Walley's lower-prevision layer, zero imprecision for every gamble is
exactly precision.  This connects the ITV-width story to the more foundational
credal/lower-prevision object: intervals collapse only when the lower and
upper previsions agree everywhere. -/
theorem lowerPrevision_zero_imprecision_iff_precise {Ω : Type*} (P : LowerPrevision Ω) :
    (∀ X, ImpreciseProbability.imprecision P X = 0) ↔ P.isPrecise :=
  ImpreciseProbability.imprecision_zero_iff_precise P

/-! ## Scalar order-reflection layer -/

/-- A point-valued representation into `ℝ` cannot preserve and reflect order
when the underlying plausibility order has an incomparable pair.

This result is stronger than K&S one-way fidelity, which permits a scalar
readout to add comparisons not present in the source order. -/
theorem incomparable_forces_no_order_reflecting_point_representation
    {α : Type*} [KnuthSkilling.TotalityImprecision.PartialKnuthSkillingAlgebra α]
    (x y : α) (hxy : KnuthSkilling.TotalityImprecision.PartialKnuthSkillingAlgebra.Incomparable x y) :
    ¬ ∃ (Θ : α → ℝ), ∀ a b : α, a ≤ b ↔ Θ a ≤ Θ b :=
  KnuthSkilling.TotalityImprecision.no_orderReflectingPointRepresentation_with_incomparables x y hxy

end Mettapedia.PLN.TruthValues.PLNTruthTower
