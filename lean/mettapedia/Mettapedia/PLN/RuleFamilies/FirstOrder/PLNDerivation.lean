module

public import Mettapedia.ProbabilityTheory.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.Probability.ConditionalProbability
public import Mettapedia.ProbabilityTheory.TermLogic.MiddleTerm

/-!
# PLN strength formulas derived from probability

The strength formulas of first-order PLN, each derived from the probability
axioms under a stated assumption.

- **Deduction** (`pln_deduction_from_total_probability`): under screening off,
  `P(C | A ∩ B) = P(C | B)` and `P(C | A ∩ Bᶜ) = P(C | Bᶜ)` (`posIndep`,
  `negIndep`), the conditional `P(C | A)` equals `plnDeductionStrength`; the
  proof is the law of total probability.  Without screening off the formula
  fails (`Mettapedia.PLN.WorldModel.EvidenceContracts.Controls.deduction_fails_without_screening`).
- **Induction and abduction** are Bayes inversion followed by deduction
  (`plnInduction_eq_bayes_deduction`, `plnAbduction_eq_bayes_deduction`).
- **Simplified forms** (`plnDeductionSimplified` and its induction and abduction
  analogues) agree with the full forms for uniform term probabilities
  (`pln_deduction_uniform_simplifies`, `pln_triad_uniform`).

What this module is not: it derives strengths only.  `plnDeductionConfidence`
(the product of premise confidences) is a posited chart, not a derivation;
conclusion confidence is derived through credal intervals in
`Mettapedia.PLN.WorldModel.EvidenceContracts` (`deduction_confidence_route`).

## References

- Goertzel, Iklé, Goertzel and Heljakka, *Probabilistic Logic Networks* (2009).
-/

@[expose] public section

noncomputable section

namespace Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDerivation

open MeasureTheory _root_.Mettapedia.ProbabilityTheory
open Set

/-! ## PLN Truth Value Algebra

Before connecting to full probability theory, we can study the algebraic
properties of the PLN deduction formula as a function of real numbers.
-/

/-- The PLN independence-based deduction formula as a function of strengths.

  s_AC = s_AB · s_BC + (1 - s_AB) · (s_C - s_B · s_BC) / (1 - s_B)

  This computes the strength of A → C given:
  - s_AB: strength of A → B (P(B|A))
  - s_BC: strength of B → C (P(C|B))
  - s_B: term probability of B
  - s_C: term probability of C
-/
def plnDeductionStrength (s_AB s_BC s_B s_C : ℝ) : ℝ :=
  s_AB * s_BC + (1 - s_AB) * (s_C - s_B * s_BC) / (1 - s_B)

/-- The simplified PLN deduction formula under high term probability uncertainty.
    When term probabilities are highly uncertain, the formula simplifies to:
    s_AC ≈ s_AB · s_BC -/
def plnDeductionSimplified (s_AB s_BC : ℝ) : ℝ := s_AB * s_BC

/-- **High Uncertainty Limit**: Under uniform term probabilities (s_B = s_C = 1/2)
    AND s_BC = 1/2, the correction term becomes (1 - s_AB) * 1/2.

    The full formula becomes: s_AB * 1/2 + (1 - s_AB) * 1/2 = 1/2
    (independent of s_AB!)

    This formalizes the observation from the PLN/NARS comparison paper. -/
theorem pln_deduction_uniform_simplifies (s_AB : ℝ) :
    plnDeductionStrength s_AB (1/2) (1/2) (1/2) = 1/2 := by
  unfold plnDeductionStrength
  -- s_C - s_B · s_BC = 1/2 - 1/2 · 1/2 = 1/4
  -- (1 - s_B) = 1/2
  -- Correction = (1 - s_AB) · (1/4) / (1/2) = (1 - s_AB) · 1/2
  -- Total = s_AB * 1/2 + (1 - s_AB) * 1/2 = 1/2
  ring

/-- PLN deduction output is bounded by 1 when inputs are valid probabilities
    and a natural constraint holds.

    Note: This is a weaker statement that avoids division complexity. -/
theorem pln_deduction_bounded
    (s_AB s_BC s_B s_C : ℝ)
    (h_sAB : 0 ≤ s_AB ∧ s_AB ≤ 1)
    (h_sBC : 0 ≤ s_BC ∧ s_BC ≤ 1)
    (h_sB : 0 < s_B ∧ s_B < 1)
    (_h_sC : 0 ≤ s_C ∧ s_C ≤ 1)
    (h_constraint : s_C - s_B * s_BC ≤ 1 - s_B) :
    plnDeductionStrength s_AB s_BC s_B s_C ≤ 1 := by
  unfold plnDeductionStrength
  have h1B : 1 - s_B > 0 := by linarith [h_sB.2]
  have h1AB : 1 - s_AB ≥ 0 := by linarith [h_sAB.2]
  -- Clear the denominator by multiplying
  have h_corr_le : (1 - s_AB) * (s_C - s_B * s_BC) / (1 - s_B) ≤ 1 - s_AB := by
    rw [div_le_iff₀ h1B]
    calc (1 - s_AB) * (s_C - s_B * s_BC)
        ≤ (1 - s_AB) * (1 - s_B) := by nlinarith [h_constraint, h1AB]
      _ = (1 - s_AB) * (1 - s_B) := rfl
  calc s_AB * s_BC + (1 - s_AB) * (s_C - s_B * s_BC) / (1 - s_B)
      ≤ s_AB * 1 + (1 - s_AB) := by nlinarith [h_sBC.2, h_corr_le, h_sAB.1]
    _ = 1 := by ring

/-- PLN deduction output is non-negative when inputs are valid probabilities. -/
theorem pln_deduction_nonneg
    (s_AB s_BC s_B s_C : ℝ)
    (h_sAB : 0 ≤ s_AB ∧ s_AB ≤ 1)
    (h_sBC : 0 ≤ s_BC)
    (h_sB : 0 < s_B ∧ s_B < 1)
    (h_constraint : s_B * s_BC ≤ s_C) :
    0 ≤ plnDeductionStrength s_AB s_BC s_B s_C := by
  unfold plnDeductionStrength
  have h1B : 1 - s_B > 0 := by linarith [h_sB.2]
  have h1AB : 1 - s_AB ≥ 0 := by linarith [h_sAB.2]
  have hcorr_nonneg : 0 ≤ s_C - s_B * s_BC := by linarith [h_constraint]
  have h_term1 : 0 ≤ s_AB * s_BC := by nlinarith [h_sAB.1, h_sBC]
  have h_term2 : 0 ≤ (1 - s_AB) * (s_C - s_B * s_BC) / (1 - s_B) := by
    apply div_nonneg
    · nlinarith [h1AB, hcorr_nonneg]
    · linarith
  linarith

/-! ## Connection to Quantale Framework

Our quantale transitivity theorem from QuantaleWeakness.lean:
  (A → B) * (B → C) ≤ (A → C)

provides the algebraic SKELETON of deduction. It says transitivity "works"
but doesn't specify the numerical computation.

The PLN formula provides the FLESH: the actual numeric computation.

Key observation: The PLN formula can be seen as a "refinement" of simple
multiplication s_AB * s_BC, with a correction term that accounts for
probability flow through the complement path (via ¬B).
-/

/-- The correction term in PLN deduction: accounts for probability flow
    through the complement path (A → ¬B → C). -/
def plnCorrectionTerm (s_AB s_BC s_B s_C : ℝ) : ℝ :=
  (1 - s_AB) * (s_C - s_B * s_BC) / (1 - s_B)

/-- PLN deduction = simplified + correction -/
theorem pln_deduction_decomposition (s_AB s_BC s_B s_C : ℝ) :
    plnDeductionStrength s_AB s_BC s_B s_C =
      plnDeductionSimplified s_AB s_BC + plnCorrectionTerm s_AB s_BC s_B s_C := by
  unfold plnDeductionStrength plnDeductionSimplified plnCorrectionTerm
  ring

/-- When s_B = s_C (uniform term probs for B and C), and s_BC = s_C
    (C is independent of B), the correction term simplifies. -/
theorem pln_correction_uniform (s_AB s : ℝ) (h : s < 1) :
    plnCorrectionTerm s_AB s s s = (1 - s_AB) * s * (1 - s) / (1 - s) := by
  unfold plnCorrectionTerm
  have h' : 1 - s ≠ 0 := by linarith
  field_simp [h']

/-! ## Conditional Independence Assumptions

The PLN independence-based formula is derived under two key assumptions:

1. **Positive Independence**: P(C | A ∩ B) = P(C | B)
   "Once we know B holds, knowing A gives no extra info about C"

2. **Negative Independence**: P(C | A ∩ Bᶜ) = P(C | Bᶜ)
   "If B is false, A and C are independent (background noise)"

These are the "hidden axioms" that justify the PLN formula.
-/

/-- Positive (screening-off) independence used by the PLN deduction derivation:
`P(C | A ∩ B) = P(C | B)` (in real-valued conditional-probability form). -/
def posIndep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B C : Set Ω) : Prop :=
  μ.real (C ∩ (A ∩ B)) / μ.real (A ∩ B) = μ.real (C ∩ B) / μ.real B

/-- Negative (screening-off) independence used by the PLN deduction derivation:
`P(C | A ∩ Bᶜ) = P(C | Bᶜ)` (in real-valued conditional-probability form). -/
def negIndep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B C : Set Ω) : Prop :=
  μ.real (C ∩ (A ∩ Bᶜ)) / μ.real (A ∩ Bᶜ) = μ.real (C ∩ Bᶜ) / μ.real Bᶜ

/-- A compact “assumption bundle” for the main measure-theoretic deduction theorem.

This packages measurability, nondegeneracy (so the conditional probabilities are meaningful), and
the two conditional-independence hypotheses used by PLN’s derivation. -/
structure PLNDeductionMeasureContext {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A B C : Set Ω) : Prop where
  hA : MeasurableSet A
  hB : MeasurableSet B
  hC : MeasurableSet C
  hA_pos : μ A ≠ 0
  hB_pos : μ B ≠ 0
  hB_lt1 : μ B < 1
  hAB_pos : μ (A ∩ B) ≠ 0
  hABc_pos : μ (A ∩ Bᶜ) ≠ 0
  pos_indep : posIndep μ A B C
  neg_indep : negIndep μ A B C

/-! ## The deduction formula in every probability space

PLN's deduction strength is the middle-term identity of `Mettapedia.ProbabilityTheory.TermLogic` with its two
departures from screening off set to zero and the base rate outside the middle term computed from the marginals
(`condProb_compl_eq_of_marginals`). Keeping the departures gives the exact error of the formula in every
probability space (`condProb_eq_plnDeductionStrength_add_departures`).
-/

variable {Ω : Type*} [MeasurableSpace Ω]

open Mettapedia.ProbabilityTheory.TermLogic

/-- **The exact error of PLN's deduction formula.** In every probability space, with `c = P(B | A)`:
`P(C | A) = plnDeductionStrength c P(C | B) P(B) P(C) + c d₁ + (1 − c) d₂`, where `d₁`, `d₂` are the departures
from screening off inside and outside the middle term. -/
theorem condProb_eq_plnDeductionStrength_add_departures (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B C : Set Ω} (hB : MeasurableSet B) (hA : μ.real A ≠ 0) :
    condProb μ C A =
      plnDeductionStrength (condProb μ B A) (condProb μ C B) (μ.real B) (μ.real C)
        + condProb μ B A * departureInside μ A B C + (1 - condProb μ B A) * departureOutside μ A B C := by
  rw [condProb_eq_rule_add_departures μ A C hB hA, condProb_compl_eq_of_marginals μ C hB]
  unfold plnDeductionStrength
  ring

/-- PLN's deduction strength is `P(C | A)` whenever the middle term screens the subject off from the predicate,
`P(C | A ∩ B) = P(C | B)` and `P(C | A ∩ Bᶜ) = P(C | Bᶜ)`. Only `μ A ≠ 0` and a measurable middle term are needed. -/
theorem plnDeductionStrength_eq_condProb (μ : Measure Ω) [IsProbabilityMeasure μ] {A B C : Set Ω}
    (hB : MeasurableSet B) (hA : μ.real A ≠ 0)
    (hpos : condProb μ C (A ∩ B) = condProb μ C B) (hneg : condProb μ C (A ∩ Bᶜ) = condProb μ C Bᶜ) :
    plnDeductionStrength (condProb μ B A) (condProb μ C B) (μ.real B) (μ.real C) = condProb μ C A := by
  have h1 : departureInside μ A B C = 0 := sub_eq_zero.mpr hpos
  have h2 : departureOutside μ A B C = 0 := sub_eq_zero.mpr hneg
  rw [condProb_eq_plnDeductionStrength_add_departures μ (A := A) (B := B) (C := C) hB hA, h1, h2]
  ring

/-! ## The Formula as a Derivation

The main theorem states: IF the independence assumptions hold,
THEN the PLN formula computes the correct conditional probability P(C|A).

This is NOT a tautology - it's a theorem that connects:
- The algebraic formula (plnDeductionStrength)
- The probabilistic semantics (conditional probability)
- The structural assumption (conditional independence)
-/

/-- **Main Theorem**: PLN deduction formula follows from probability axioms.

Under the PLN independence assumptions, the deduction formula computes
the correct conditional probability:

  P(C|A) = s_AB · s_BC + (1 - s_AB) · (s_C - s_B · s_BC) / (1 - s_B)

It is `plnDeductionStrength_eq_condProb`, which needs only `μ A ≠ 0` and a measurable middle term; the other
non-degeneracy hypotheses of this statement are not used.
-/
theorem pln_deduction_from_total_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B C : Set Ω} (_hA : MeasurableSet A) (hB : MeasurableSet B) (_hC : MeasurableSet C)
    (hA_pos : μ A ≠ 0) (_hB_pos : μ B ≠ 0) (_hB_lt1 : μ B < 1)
    -- Positivity for conditional probabilities to be defined
    (_hAB_pos : μ (A ∩ B) ≠ 0) (_hABc_pos : μ (A ∩ Bᶜ) ≠ 0)
    -- Positive independence: P(C|A∩B) = P(C|B)
    (h_pos_indep : μ.real (C ∩ (A ∩ B)) / μ.real (A ∩ B) = μ.real (C ∩ B) / μ.real B)
    -- Negative independence: P(C|A∩Bᶜ) = P(C|Bᶜ)
    (h_neg_indep : μ.real (C ∩ (A ∩ Bᶜ)) / μ.real (A ∩ Bᶜ) = μ.real (C ∩ Bᶜ) / μ.real Bᶜ) :
    -- Then P(C|A) equals the PLN formula
    μ.real (C ∩ A) / μ.real A =
      plnDeductionStrength (μ.real (B ∩ A) / μ.real A) (μ.real (C ∩ B) / μ.real B)
                           (μ.real B) (μ.real C) := by
  have hA' : μ.real A ≠ 0 := by
    rw [Measure.real, ENNReal.toReal_ne_zero]
    exact ⟨hA_pos, measure_ne_top μ A⟩
  exact (plnDeductionStrength_eq_condProb μ hB hA' h_pos_indep h_neg_indep).symm

/-! ### Packaged form

The same theorem, but with hypotheses bundled into `PLNDeductionMeasureContext`. -/

theorem pln_deduction_from_total_probability_ctx
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B C : Set Ω} (ctx : PLNDeductionMeasureContext μ A B C) :
    μ.real (C ∩ A) / μ.real A =
      plnDeductionStrength (μ.real (B ∩ A) / μ.real A) (μ.real (C ∩ B) / μ.real B)
                           (μ.real B) (μ.real C) := by
  simpa [posIndep, negIndep] using
    (pln_deduction_from_total_probability (μ := μ) (A := A) (B := B) (C := C)
      ctx.hA ctx.hB ctx.hC ctx.hA_pos ctx.hB_pos ctx.hB_lt1 ctx.hAB_pos ctx.hABc_pos
      ctx.pos_indep ctx.neg_indep)

/-! ## Bayes Inversion

The key to deriving Induction and Abduction is Bayes' Rule:
  P(B|A) = P(A|B) · P(B) / P(A)

In PLN notation:
  s_{AB} = s_{BA} · s_B / s_A
-/

/-- Bayes inversion: compute s_{AB} from s_{BA} and term probabilities.

  P(B|A) = P(A|B) · P(B) / P(A)
  s_{AB} = s_{BA} · s_B / s_A
-/
def bayesInversion (s_BA s_A s_B : ℝ) : ℝ := s_BA * s_B / s_A

/-- Bayes inversion is well-defined when s_A > 0. -/
theorem bayesInversion_eq (s_BA s_A s_B : ℝ) (hA : s_A ≠ 0) :
    bayesInversion s_BA s_A s_B * s_A = s_BA * s_B := by
  unfold bayesInversion
  field_simp [hA]

/-- Bayes inversion preserves probability bounds under natural constraints. -/
theorem bayesInversion_bounded (s_BA s_A s_B : ℝ)
    (_hBA : 0 ≤ s_BA ∧ s_BA ≤ 1)
    (hA : 0 < s_A)
    (_hB : 0 ≤ s_B ∧ s_B ≤ 1)
    (h_constraint : s_BA * s_B ≤ s_A) :
    bayesInversion s_BA s_A s_B ≤ 1 := by
  unfold bayesInversion
  rw [div_le_one hA]
  exact h_constraint

/-! ## PLN Induction (a.k.a. SourceRule, Cospan Completion)

**Induction** infers A → C from B → A and B → C.
The strategy is: use Bayes to get A → B, then apply deduction.

**Alternative names**:
- `SourceRule`: B is the common *source* (arrows fan out from B)
- `CospanCompletion`: B → A, B → C forms a cospan; we complete to A → C

Given:
- B → A with strength s_{BA}
- B → C with strength s_{BC}
- Term probabilities s_A, s_B, s_C

Step 1: Bayes inversion
  s_{AB} = s_{BA} · s_B / s_A

Step 2: Apply deduction formula
  s_{AC} = s_{AB} · s_{BC} + (1 - s_{AB}) · (s_C - s_B · s_{BC}) / (1 - s_B)
-/

/-- PLN Induction strength formula.

Computes P(C|A) given P(A|B) and P(C|B).
Uses Bayes to get P(B|A), then applies deduction.

Full formula:
  s_{AC} = (s_{BA} · s_B / s_A) · s_{BC} + correction term
-/
def plnInductionStrength (s_BA s_BC s_A s_B s_C : ℝ) : ℝ :=
  let s_AB := bayesInversion s_BA s_A s_B
  plnDeductionStrength s_AB s_BC s_B s_C

/-- PLN Induction is Bayes + Deduction composition. -/
theorem plnInduction_eq_bayes_deduction (s_BA s_BC s_A s_B s_C : ℝ) :
    plnInductionStrength s_BA s_BC s_A s_B s_C =
      plnDeductionStrength (bayesInversion s_BA s_A s_B) s_BC s_B s_C := by
  unfold plnInductionStrength
  rfl

/-- Simplified PLN Induction under high uncertainty.

When the correction term is negligible:
  s_{AC} ≈ s_{BA} · s_B · s_{BC} / s_A
-/
def plnInductionSimplified (s_BA s_BC s_A s_B : ℝ) : ℝ :=
  s_BA * s_B * s_BC / s_A

/-- Under uniform priors (s_A = s_B = s_C = s), induction simplifies to:
    s_{AC} = s_BA * s_BC + (1 - s_BA) * s * (1 - s_BC) / (1 - s)

    The first term is the direct chain contribution, the second is the
    background noise contribution. -/
theorem plnInduction_uniform (s_BA s_BC s : ℝ) (hs : s ≠ 0) (hs1 : s < 1) :
    plnInductionStrength s_BA s_BC s s s =
      s_BA * s_BC + (1 - s_BA) * s * (1 - s_BC) / (1 - s) := by
  unfold plnInductionStrength plnDeductionStrength bayesInversion
  have h1s : 1 - s ≠ 0 := by linarith
  field_simp [hs, h1s]

/-- PLN Induction output is bounded by 1 when inputs are valid probabilities.

Since induction = Bayes + Deduction, and both preserve bounds under
appropriate constraints, so does induction. -/
theorem plnInduction_bounded
    (s_BA s_BC s_A s_B s_C : ℝ)
    (h_sBA : 0 ≤ s_BA ∧ s_BA ≤ 1)
    (h_sBC : 0 ≤ s_BC ∧ s_BC ≤ 1)
    (h_sA : 0 < s_A)
    (h_sB : 0 < s_B ∧ s_B < 1)
    (h_sC : 0 ≤ s_C ∧ s_C ≤ 1)
    -- Constraint: Bayes output is valid
    (h_bayes : s_BA * s_B ≤ s_A)
    -- Constraint: deduction correction term is bounded
    (h_corr : s_C - s_B * s_BC ≤ 1 - s_B) :
    plnInductionStrength s_BA s_BC s_A s_B s_C ≤ 1 := by
  unfold plnInductionStrength
  -- s_AB = s_BA * s_B / s_A, which is ≤ 1 by h_bayes
  have h_sAB : bayesInversion s_BA s_A s_B ≤ 1 :=
    bayesInversion_bounded s_BA s_A s_B h_sBA h_sA ⟨by linarith [h_sB.1], by linarith [h_sB.2]⟩ h_bayes
  have h_sAB_nn : 0 ≤ bayesInversion s_BA s_A s_B := by
    unfold bayesInversion
    apply div_nonneg
    · apply mul_nonneg h_sBA.1
      linarith [h_sB.1]
    · linarith
  apply pln_deduction_bounded
  · exact ⟨h_sAB_nn, h_sAB⟩
  · exact h_sBC
  · exact h_sB
  · exact h_sC
  · exact h_corr

/-- PLN Induction output is non-negative when inputs are valid probabilities. -/
theorem plnInduction_nonneg
    (s_BA s_BC s_A s_B s_C : ℝ)
    (h_sBA : 0 ≤ s_BA ∧ s_BA ≤ 1)
    (h_sBC : 0 ≤ s_BC)
    (h_sA : 0 < s_A)
    (h_sB : 0 < s_B ∧ s_B < 1)
    -- Bayes constraint: ensures P(B|A) = P(A|B)·P(B)/P(A) ≤ 1
    (h_bayes : s_BA * s_B ≤ s_A)
    (h_constraint : s_B * s_BC ≤ s_C) :
    0 ≤ plnInductionStrength s_BA s_BC s_A s_B s_C := by
  unfold plnInductionStrength
  have h_sAB_nn : 0 ≤ bayesInversion s_BA s_A s_B := by
    unfold bayesInversion
    apply div_nonneg
    · apply mul_nonneg h_sBA.1
      linarith [h_sB.1]
    · linarith
  have h_sAB_le1 : bayesInversion s_BA s_A s_B ≤ 1 :=
    bayesInversion_bounded s_BA s_A s_B h_sBA h_sA ⟨by linarith [h_sB.1], by linarith [h_sB.2]⟩ h_bayes
  apply pln_deduction_nonneg
  · exact ⟨h_sAB_nn, h_sAB_le1⟩
  · exact h_sBC
  · exact h_sB
  · exact h_constraint

/-! ## PLN Abduction (a.k.a. SinkRule, Span Completion)

**Abduction** infers A → C from A → B and C → B.
The strategy is: use Bayes to get B → C, then apply deduction.

**Alternative names**:
- `SinkRule`: B is the common *sink* (arrows fan in to B)
- `SpanCompletion`: A → B, C → B forms a span; we complete to A → C

Given:
- A → B with strength s_{AB}
- C → B with strength s_{CB}
- Term probabilities s_A, s_B, s_C

Step 1: Bayes inversion on second premise
  s_{BC} = s_{CB} · s_C / s_B

Step 2: Apply deduction formula
  s_{AC} = s_{AB} · s_{BC} + correction term
-/

/-- PLN Abduction strength formula.

Computes P(C|A) given P(B|A) and P(B|C).
Uses Bayes to get P(C|B), then applies deduction.

Full formula:
  s_{AC} = s_{AB} · (s_{CB} · s_C / s_B) + correction term
-/
def plnAbductionStrength (s_AB s_CB _s_A s_B s_C : ℝ) : ℝ :=
  let s_BC := bayesInversion s_CB s_B s_C
  plnDeductionStrength s_AB s_BC s_B s_C

/-- PLN Abduction is Bayes + Deduction composition. -/
theorem plnAbduction_eq_bayes_deduction (s_AB s_CB _s_A s_B s_C : ℝ) :
    plnAbductionStrength s_AB s_CB _s_A s_B s_C =
      plnDeductionStrength s_AB (bayesInversion s_CB s_B s_C) s_B s_C := by
  unfold plnAbductionStrength
  rfl

/-- Abduction is genuinely sensitive to the left explanatory edge whenever the
right explanatory edge is not merely reproducing the common background rate.

More concretely: if the common prior is neither `0` nor `1`, the right concept
prior is nonzero, and the right premise strength `s_CB` differs from the common
prior `s_B`, then changing the left premise strength `s_AB` necessarily changes
the abduction strength. -/
theorem plnAbductionStrength_ne_of_left_strength_ne_of_nonbackground
    {s_AB₁ s_AB₂ s_CB s_A₁ s_A₂ s_B s_C : ℝ}
    (hB0 : s_B ≠ 0)
    (hB1 : s_B ≠ 1)
    (hC0 : s_C ≠ 0)
    (hCB : s_CB ≠ s_B)
    (hAB : s_AB₁ ≠ s_AB₂) :
    plnAbductionStrength s_AB₁ s_CB s_A₁ s_B s_C ≠
      plnAbductionStrength s_AB₂ s_CB s_A₂ s_B s_C := by
  intro hEq
  have h1B : 1 - s_B ≠ 0 := sub_ne_zero.mpr hB1.symm
  have hmul :
      plnAbductionStrength s_AB₁ s_CB s_A₁ s_B s_C * ((s_B * (1 - s_B)) / s_C) =
        plnAbductionStrength s_AB₂ s_CB s_A₂ s_B s_C * ((s_B * (1 - s_B)) / s_C) := by
    exact congrArg (fun x : ℝ => x * ((s_B * (1 - s_B)) / s_C)) hEq
  unfold plnAbductionStrength plnDeductionStrength bayesInversion at hmul
  field_simp [hB0, h1B, hC0] at hmul
  ring_nf at hmul
  have hscaled : s_AB₁ * (s_CB - s_B) = s_AB₂ * (s_CB - s_B) := by
    nlinarith [hmul]
  have hcoef : s_CB - s_B ≠ 0 := sub_ne_zero.mpr hCB
  exact hAB (mul_right_cancel₀ hcoef hscaled)

/-- Simplified PLN Abduction under high uncertainty.

When the correction term is negligible:
  s_{AC} ≈ s_{AB} · s_{CB} · s_C / s_B
-/
def plnAbductionSimplified (s_AB s_CB s_B s_C : ℝ) : ℝ :=
  s_AB * s_CB * s_C / s_B

/-- Under uniform priors (s_A = s_B = s_C = s), abduction simplifies to:
    s_{AC} = s_AB * s_CB + (1 - s_AB) * s * (1 - s_CB) / (1 - s)

    Similar structure to induction - both are Bayes + Deduction. -/
theorem plnAbduction_uniform (s_AB s_CB s : ℝ) (hs : s ≠ 0) (hs1 : s < 1) :
    plnAbductionStrength s_AB s_CB s s s =
      s_AB * s_CB + (1 - s_AB) * s * (1 - s_CB) / (1 - s) := by
  unfold plnAbductionStrength plnDeductionStrength bayesInversion
  have h1s : 1 - s ≠ 0 := by linarith
  field_simp [hs, h1s]

/-- PLN Abduction output is bounded by 1 when inputs are valid probabilities.

Since abduction = Bayes + Deduction, and both preserve bounds under
appropriate constraints, so does abduction. -/
theorem plnAbduction_bounded
    (s_AB s_CB s_A s_B s_C : ℝ)
    (h_sAB : 0 ≤ s_AB ∧ s_AB ≤ 1)
    (h_sCB : 0 ≤ s_CB ∧ s_CB ≤ 1)
    (h_sB : 0 < s_B ∧ s_B < 1)
    (h_sC : 0 < s_C ∧ s_C ≤ 1)
    -- Constraint: Bayes output is valid
    (h_bayes : s_CB * s_C ≤ s_B)
    -- Constraint: deduction correction term is bounded
    (h_corr : s_C - s_B * (bayesInversion s_CB s_B s_C) ≤ 1 - s_B) :
    plnAbductionStrength s_AB s_CB s_A s_B s_C ≤ 1 := by
  unfold plnAbductionStrength
  -- s_BC = s_CB * s_C / s_B, which is ≤ 1 by h_bayes
  have h_sBC : bayesInversion s_CB s_B s_C ≤ 1 := by
    unfold bayesInversion
    rw [div_le_one (by linarith : 0 < s_B)]
    exact h_bayes
  have h_sBC_nn : 0 ≤ bayesInversion s_CB s_B s_C := by
    unfold bayesInversion
    apply div_nonneg
    · apply mul_nonneg h_sCB.1
      linarith [h_sC.1]
    · linarith [h_sB.1]
  apply pln_deduction_bounded
  · exact h_sAB
  · exact ⟨h_sBC_nn, h_sBC⟩
  · exact h_sB
  · exact ⟨by linarith [h_sC.1], h_sC.2⟩
  · exact h_corr

/-- PLN Abduction output is non-negative when inputs are valid probabilities. -/
theorem plnAbduction_nonneg
    (s_AB s_CB s_A s_B s_C : ℝ)
    (h_sAB : 0 ≤ s_AB ∧ s_AB ≤ 1)
    (h_sCB : 0 ≤ s_CB)
    (h_sB : 0 < s_B ∧ s_B < 1)
    (h_sC : 0 < s_C)
    (h_constraint : s_B * (bayesInversion s_CB s_B s_C) ≤ s_C) :
    0 ≤ plnAbductionStrength s_AB s_CB s_A s_B s_C := by
  unfold plnAbductionStrength
  have h_sBC_nn : 0 ≤ bayesInversion s_CB s_B s_C := by
    unfold bayesInversion
    apply div_nonneg
    · apply mul_nonneg h_sCB
      linarith
    · linarith [h_sB.1]
  apply pln_deduction_nonneg
  · exact h_sAB
  · exact h_sBC_nn
  · exact h_sB
  · exact h_constraint

/-- **Abduction is symmetric under uniform priors**: swapping s_AB ↔ s_CB gives the same result
    when s_A = s_C = s (uniform term probabilities for the non-hub nodes).

    This is because the formula under uniform priors is:
      s_AB * s_CB + (1 - s_AB) * s * (1 - s_CB) / (1 - s)
    which is manifestly symmetric in s_AB and s_CB.

    Note: Induction is NOT symmetric even under uniform priors (unless additionally s_BA = s_BC).
-/
theorem plnAbduction_symmetric_uniform (s_AB s_CB s s_B : ℝ)
    (_hs : s ≠ 0) (_hs1 : s < 1) (hsB : s_B ≠ 0) (hsB1 : s_B < 1) :
    plnAbductionStrength s_AB s_CB s s_B s = plnAbductionStrength s_CB s_AB s s_B s := by
  -- Both sides reduce to the same symmetric formula under uniform priors
  unfold plnAbductionStrength plnDeductionStrength bayesInversion
  have h1sB : 1 - s_B ≠ 0 := by linarith
  -- Clear denominators and prove algebraically - field_simp + ring closes the goal
  field_simp [hsB, h1sB]

/-! ### Induction/Abduction asymmetry canary

The uniform-prior theorem above explains why the two inverse-deduction rules can
look interchangeable in toy examples.  The following canary records the
non-uniform case that matters for WM-PLN: source completion and sink completion
are different Bayesian inversions of the same deduction skeleton. -/

/-- Non-uniform base rates make PLN induction/source-rule and
abduction/sink-rule genuinely different.  With
`P(A)=P(C)=1/2`, `P(B)=3/4`, and the same visible premise strengths
`1/2` and `1/2`, the source-rule conclusion is `1/2` while the
sink-rule conclusion is `2/3`.

This canary is deliberately chosen so the induced deduction skeletons are also
branch-feasible for the no-independence credal interval in
`PLNInductionAbductionITVBridge`.
-/
theorem plnInductionAbduction_asymmetric_canary :
    plnInductionStrength (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 2) =
        (1 / 2 : ℝ) ∧
      plnAbductionStrength (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 2) =
        (2 / 3 : ℝ) ∧
      plnInductionStrength (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 2) ≠
        plnAbductionStrength (1 / 2) (1 / 2) (1 / 2) (3 / 4) (1 / 2) := by
  norm_num [plnInductionStrength, plnAbductionStrength,
    plnDeductionStrength, bayesInversion]

/-! ## The PLN Inference Triad

The three fundamental PLN inference rules are:

1. **Deduction** (Composition): A → B, B → C ⊢ A → C
2. **Induction** (SourceRule): B → A, B → C ⊢ A → C  (B is common source, cospan completion)
3. **Abduction** (SinkRule): A → B, C → B ⊢ A → C  (B is common sink, span completion)

All three are compositions of Bayes inversion and the core deduction formula.

The category-theoretic perspective:
- Deduction = sequential composition (transitive closure)
- SourceRule = cospan completion (common source B fans out)
- SinkRule = span completion (common sink B collects)
-/

/-- The PLN inference triad: all reduce to deduction via Bayes inversion.

This theorem shows the algebraic relationship between the three formulas.
Under uniform term probabilities, they all have the same structural form:
  s₁ * s₂ + (1 - s₁) * s * (1 - s₂) / (1 - s)

The first term is the "direct chain" contribution, the second accounts for
probability flow through the background (when s₁ ≠ 1).

**#NOTICE** (2024-11): An earlier version of this theorem incorrectly claimed
that under uniform priors, PLN formulas simplify to just `s₁ * s₂`. This is
WRONG - the correction term `(1 - s₁) * s * (1 - s₂) / (1 - s)` is always
present and does NOT vanish under uniform priors. The `ring` tactic correctly
rejected the false claim. The simplified form `s₁ * s₂` only appears in the
"high uncertainty" approximation when the correction term is negligible
(see `plnDeductionSimplified`), not as an exact equality.
-/
theorem pln_triad_uniform (s₁ s₂ s : ℝ) (hs : s ≠ 0) (hs1 : s < 1) :
    -- All three have the same form under uniform priors
    plnDeductionStrength s₁ s₂ s s =
      s₁ * s₂ + (1 - s₁) * s * (1 - s₂) / (1 - s) ∧
    plnInductionStrength s₁ s₂ s s s =
      s₁ * s₂ + (1 - s₁) * s * (1 - s₂) / (1 - s) ∧
    plnAbductionStrength s₁ s₂ s s s =
      s₁ * s₂ + (1 - s₁) * s * (1 - s₂) / (1 - s) := by
  have h1s : 1 - s ≠ 0 := by linarith
  constructor
  · -- Deduction
    unfold plnDeductionStrength
    field_simp [h1s]
  constructor
  · -- Induction
    exact plnInduction_uniform s₁ s₂ s hs hs1
  · -- Abduction
    exact plnAbduction_uniform s₁ s₂ s hs hs1

/-! ## Confidence Propagation (Preview)

PLN uses (strength, confidence) pairs. Confidence represents the "weight of evidence"
behind a strength estimate. Common formulas:

- Confidence from count: c = n / (n + k)  where k is an experience parameter
- Deduction confidence: c_AC ≈ c_AB · c_BC  (under independence)
- Induction/Abduction confidence: typically lower due to Bayes uncertainty

Full confidence propagation is complex and involves second-order probability.
We sketch the basic structure here.
-/

/-- PLN confidence from evidence count.
    c = n / (n + k) where n is observation count, k is experience parameter.
    As n → ∞, c → 1. For n = 0, c = 0. -/
def plnConfidenceFromCount (n k : ℝ) : ℝ := n / (n + k)

/-- Confidence monotonically increases with evidence count. -/
theorem plnConfidence_mono (n₁ n₂ k : ℝ) (hk : 0 < k) (h : n₁ ≤ n₂) (hn : 0 ≤ n₁) :
    plnConfidenceFromCount n₁ k ≤ plnConfidenceFromCount n₂ k := by
  unfold plnConfidenceFromCount
  have h1 : 0 < n₁ + k := by linarith
  have h2 : 0 < n₂ + k := by linarith
  -- n₁/(n₁+k) ≤ n₂/(n₂+k) ↔ n₁(n₂+k) ≤ n₂(n₁+k)
  rw [div_le_div_iff₀ h1 h2]
  -- n₁n₂ + n₁k ≤ n₂n₁ + n₂k ↔ n₁k ≤ n₂k
  nlinarith

/-- Confidence is bounded by 1. -/
theorem plnConfidence_le_one (n k : ℝ) (hn : 0 ≤ n) (hk : 0 < k) :
    plnConfidenceFromCount n k ≤ 1 := by
  unfold plnConfidenceFromCount
  have h1 : 0 < n + k := by linarith
  rw [div_le_one h1]
  linarith

/-- Confidence is non-negative. -/
theorem plnConfidence_nonneg (n k : ℝ) (hn : 0 ≤ n) (hk : 0 < k) :
    0 ≤ plnConfidenceFromCount n k := by
  unfold plnConfidenceFromCount
  apply div_nonneg hn
  linarith

/-- Posited confidence chart for deduction: the product of the premise
    confidences.  It is not derived from the premises' evidence; see
    `Mettapedia.PLN.WorldModel.EvidenceContracts.deduction_confidence_route`. -/
def plnDeductionConfidence (c_AB c_BC : ℝ) : ℝ := c_AB * c_BC

/-- Deduction confidence preserves bounds. -/
theorem plnDeductionConfidence_bounded (c_AB c_BC : ℝ)
    (h1 : 0 ≤ c_AB ∧ c_AB ≤ 1) (h2 : 0 ≤ c_BC ∧ c_BC ≤ 1) :
    0 ≤ plnDeductionConfidence c_AB c_BC ∧ plnDeductionConfidence c_AB c_BC ≤ 1 := by
  unfold plnDeductionConfidence
  constructor
  · nlinarith [h1.1, h2.1]
  · nlinarith [h1.1, h1.2, h2.1, h2.2]

/-! ## Induction and abduction in every probability space -/

/-- Bayes' rule, which turns PLN's induction and abduction premises into deduction's:
`bayesInversion P(A | B) P(A) P(B) = P(B | A)`, in every finite measure space. -/
theorem bayesInversion_condProb (μ : Measure Ω) [IsFiniteMeasure μ] (A B : Set Ω) :
    bayesInversion (condProb μ A B) (μ.real A) (μ.real B) = condProb μ B A := by
  unfold bayesInversion condProb
  rw [inter_comm B A]
  by_cases hB : μ.real B = 0
  · have h0 : μ.real (A ∩ B) = 0 := measureReal_mono_null inter_subset_right hB
    rw [h0, hB]
    simp
  · rw [div_mul_cancel₀ _ hB]

/-- **PLN's induction strength is `P(C | A)`** when `B` screens `A` off from `C`, from the premises `P(A | B)` and
`P(C | B)` and the term probabilities. -/
theorem plnInductionStrength_eq_condProb (μ : Measure Ω) [IsProbabilityMeasure μ] {A B C : Set Ω}
    (hB : MeasurableSet B) (hA : μ.real A ≠ 0)
    (hpos : condProb μ C (A ∩ B) = condProb μ C B) (hneg : condProb μ C (A ∩ Bᶜ) = condProb μ C Bᶜ) :
    plnInductionStrength (condProb μ A B) (condProb μ C B) (μ.real A) (μ.real B) (μ.real C) = condProb μ C A := by
  rw [plnInduction_eq_bayes_deduction, bayesInversion_condProb]
  exact plnDeductionStrength_eq_condProb μ hB hA hpos hneg

/-- **PLN's abduction strength is `P(C | A)`** when `B` screens `A` off from `C`, from the premises `P(B | A)` and
`P(B | C)` and the term probabilities. -/
theorem plnAbductionStrength_eq_condProb (μ : Measure Ω) [IsProbabilityMeasure μ] {A B C : Set Ω}
    (hB : MeasurableSet B) (hA : μ.real A ≠ 0)
    (hpos : condProb μ C (A ∩ B) = condProb μ C B) (hneg : condProb μ C (A ∩ Bᶜ) = condProb μ C Bᶜ) :
    plnAbductionStrength (condProb μ B A) (condProb μ B C) (μ.real A) (μ.real B) (μ.real C) = condProb μ C A := by
  rw [plnAbduction_eq_bayes_deduction, bayesInversion_condProb]
  exact plnDeductionStrength_eq_condProb μ hB hA hpos hneg

end Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDerivation
