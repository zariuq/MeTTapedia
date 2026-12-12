module

public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDerivation
public import Mettapedia.ProbabilityTheory.TermLogic.MiddleTerm
public import Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions
public import Mettapedia.NARS.TruthFunctions
public import Mettapedia.NARS.Bridges.PLN.EvidenceTranslation
public import Mettapedia.NARS.Bridges.PLN.InformationAdjunction

/-!
# PLN↔NARS Rule Correspondence

This module consolidates the mathematically central bridge layer between PLN and
NARS into one theorem-oriented package:

- confidence/weight transform laws
- rule-shape correspondences (deduction/induction/abduction/source/sink)
- revision/evidence aggregation coherence
- informativeness adjunction (`L ⊣ U`) for finite evidence

The goal is a stable import interface for rule-by-rule comparison work.
-/

@[expose] public section

namespace Mettapedia.NARS.Bridges.PLN.RuleCorrespondence

open scoped ENNReal

abbrev PLNTV := Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.TV
abbrev NARSTV := Mettapedia.NARS.TruthFunctions.TV

/-! ## TV Views -/

/-- View a NARS truth value as a PLN-style `(strength, confidence)` pair. -/
def narsToPLNTV (t : NARSTV) : PLNTV := ⟨t.f, t.c⟩

/-- View a PLN truth value as a NARS-style `(frequency, confidence)` pair. -/
def plnToNARSTV (t : PLNTV) : NARSTV := ⟨t.s, t.c⟩

@[simp] theorem narsToPLNTV_roundTrip (t : NARSTV) :
    plnToNARSTV (narsToPLNTV t) = t := by
  cases t
  rfl

@[simp] theorem plnToNARSTV_roundTrip (t : PLNTV) :
    narsToPLNTV (plnToNARSTV t) = t := by
  cases t
  rfl

/-! ## Bundle 1: Weight Transform Laws -/

structure WeightTransformBundle : Prop where
  nars_c2w_eq :
    ∀ c : ℝ, c < 1 →
      Mettapedia.NARS.TruthFunctions.c2w c = c / (1 - c)
  nars_w2c_eq :
    ∀ w : ℝ,
      Mettapedia.NARS.TruthFunctions.w2c w = w / (w + 1)
  w2c_c2w_id :
    ∀ c : ℝ, 0 ≤ c → c < 1 →
      Mettapedia.NARS.TruthFunctions.w2c
        (Mettapedia.NARS.TruthFunctions.c2w c) = c
  c2w_w2c_id :
    ∀ w : ℝ, 0 ≤ w →
      Mettapedia.NARS.TruthFunctions.c2w
        (Mettapedia.NARS.TruthFunctions.w2c w) = w

theorem weightTransformBundle : WeightTransformBundle := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    simpa using Mettapedia.NARS.Bridges.PLN.EvidenceTranslation.nars_c2w_eq c hc
  · intro w
    simpa using Mettapedia.NARS.Bridges.PLN.EvidenceTranslation.nars_w2c_eq w
  · intro c hc0 hc1
    simpa using Mettapedia.NARS.Bridges.PLN.EvidenceTranslation.w2c_c2w_id c hc0 hc1
  · intro w hw
    simpa using Mettapedia.NARS.Bridges.PLN.EvidenceTranslation.c2w_w2c_id w hw

/-! ## Bundle 2: Rule Correspondence Laws -/

structure RuleCorrespondenceBundle : Prop where
  pln_sourceRule_alias :
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthSourceRule =
      Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction
  pln_sinkRule_alias :
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthSinkRule =
      Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction
  nars_sourceRule_alias :
    Mettapedia.NARS.TruthFunctions.truthSourceRule =
      Mettapedia.NARS.TruthFunctions.truthInduction
  nars_sinkRule_alias :
    Mettapedia.NARS.TruthFunctions.truthSinkRule =
      Mettapedia.NARS.TruthFunctions.truthAbduction
  nars_induction_is_abduction_swapped :
    ∀ t1 t2 : NARSTV,
      Mettapedia.NARS.TruthFunctions.truthInduction t1 t2 =
        Mettapedia.NARS.TruthFunctions.truthAbduction t2 t1
  nars_abduction_freq_is_second :
    ∀ t1 t2 : NARSTV,
      (Mettapedia.NARS.TruthFunctions.truthAbduction t1 t2).f = t2.f
  nars_induction_freq_is_first :
    ∀ t1 t2 : NARSTV,
      (Mettapedia.NARS.TruthFunctions.truthInduction t1 t2).f = t1.f
  pln_induction_strength_formula :
    ∀ a b c ba bc : PLNTV,
      (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction a b c ba bc).s =
        Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDerivation.plnInductionStrength ba.s bc.s a.s b.s c.s
  pln_abduction_strength_formula :
    ∀ a b c ab cb : PLNTV,
      (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction a b c ab cb).s =
        Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDerivation.plnAbductionStrength ab.s cb.s a.s b.s c.s

theorem ruleCorrespondenceBundle : RuleCorrespondenceBundle := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro t1 t2
    simpa using
      Mettapedia.NARS.Bridges.PLN.EvidenceTranslation.induction_is_abduction_swapped t1 t2
  · intro t1 t2
    simpa using Mettapedia.NARS.Bridges.PLN.EvidenceTranslation.abduction_freq_is_f2 t1 t2
  · intro t1 t2
    simpa using Mettapedia.NARS.Bridges.PLN.EvidenceTranslation.induction_freq_is_f1 t1 t2
  · intro a b c ba bc
    simpa using
      Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction_s_eq a b c ba bc
  · intro a b c ab cb
    simpa using
      Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction_s_eq a b c ab cb

/-! ## Bundle 3: Revision/BinaryEvidence Coherence -/

structure RevisionCoherenceBundle : Prop where
  nars_revision_conf_formula :
    ∀ t1 t2 : NARSTV,
      Mettapedia.NARS.TruthFunctions.w2c
          (Mettapedia.NARS.TruthFunctions.c2w t1.c +
            Mettapedia.NARS.TruthFunctions.c2w t2.c) =
        (Mettapedia.NARS.TruthFunctions.c2w t1.c +
          Mettapedia.NARS.TruthFunctions.c2w t2.c) /
          (Mettapedia.NARS.TruthFunctions.c2w t1.c +
            Mettapedia.NARS.TruthFunctions.c2w t2.c + 1)
  nars_revision_freq_formula :
    ∀ t1 t2 : NARSTV,
      0 < Mettapedia.NARS.TruthFunctions.c2w t1.c +
            Mettapedia.NARS.TruthFunctions.c2w t2.c →
        (Mettapedia.NARS.TruthFunctions.c2w t1.c * t1.f +
          Mettapedia.NARS.TruthFunctions.c2w t2.c * t2.f) /
            (Mettapedia.NARS.TruthFunctions.c2w t1.c +
              Mettapedia.NARS.TruthFunctions.c2w t2.c) =
        t1.f * (Mettapedia.NARS.TruthFunctions.c2w t1.c /
          (Mettapedia.NARS.TruthFunctions.c2w t1.c +
            Mettapedia.NARS.TruthFunctions.c2w t2.c)) +
        t2.f * (Mettapedia.NARS.TruthFunctions.c2w t2.c /
          (Mettapedia.NARS.TruthFunctions.c2w t1.c +
            Mettapedia.NARS.TruthFunctions.c2w t2.c))
  nars_revision_is_evidence_aggregation :
    ∀ t1 t2 : NARSTV,
      let w1 := Mettapedia.NARS.TruthFunctions.c2w t1.c
      let w2 := Mettapedia.NARS.TruthFunctions.c2w t2.c
      (w1 * t1.f + w2 * t2.f) / (w1 + w2) =
        (t1.f * w1 + t2.f * w2) / (w1 + w2) ∧
      Mettapedia.NARS.TruthFunctions.w2c (w1 + w2) =
        (w1 + w2) / (w1 + w2 + 1)

theorem revisionCoherenceBundle : RevisionCoherenceBundle := by
  refine ⟨?_, ?_, ?_⟩
  · intro t1 t2
    simpa using Mettapedia.NARS.Bridges.PLN.EvidenceTranslation.nars_revision_conf_formula t1 t2
  · intro t1 t2 hw
    simpa using Mettapedia.NARS.Bridges.PLN.EvidenceTranslation.nars_revision_freq_formula t1 t2 hw
  · intro t1 t2
    simpa using Mettapedia.NARS.Bridges.PLN.EvidenceTranslation.nars_revision_is_evidence_aggregation t1 t2

/-! ## Bundle 4: Informativeness Adjunction -/

structure InformativenessAdjunctionBundle : Prop where
  U_L_conf_round_trip :
    ∀ n : Mettapedia.NARS.Bridges.PLN.InformationAdjunction.NARSTruthValue,
      (Mettapedia.NARS.Bridges.PLN.InformationAdjunction.U
        (Mettapedia.NARS.Bridges.PLN.InformationAdjunction.L n)).c = n.c
  U_L_freq_round_trip :
    ∀ n : Mettapedia.NARS.Bridges.PLN.InformationAdjunction.NARSTruthValue, n.c > 0 →
      (Mettapedia.NARS.Bridges.PLN.InformationAdjunction.U
        (Mettapedia.NARS.Bridges.PLN.InformationAdjunction.L n)).f = n.f
  galoisConnection_L_U_finite :
    ∀ (b : Mettapedia.NARS.Bridges.PLN.InformationAdjunction.PLNBelief)
      (_hb : b.evidence.total ≠ ⊤)
      (n : Mettapedia.NARS.Bridges.PLN.InformationAdjunction.NARSTruthValue),
      (Mettapedia.NARS.Bridges.PLN.InformationAdjunction.L n).totalEvidence ≤ b.totalEvidence ↔
        n.weight ≤ (Mettapedia.NARS.Bridges.PLN.InformationAdjunction.U b).weight
  L_le_iff_le_U :
    ∀ (b : Mettapedia.NARS.Bridges.PLN.InformationAdjunction.PLNBelief)
      (_hb : b.evidence.total ≠ ⊤)
      (n : Mettapedia.NARS.Bridges.PLN.InformationAdjunction.NARSTruthValue),
      Mettapedia.NARS.Bridges.PLN.InformationAdjunction.L n ≤ b ↔
        n ≤ Mettapedia.NARS.Bridges.PLN.InformationAdjunction.U b

theorem informativenessAdjunctionBundle : InformativenessAdjunctionBundle := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    simpa using Mettapedia.NARS.Bridges.PLN.InformationAdjunction.U_L_conf_round_trip n
  · intro n hc
    simpa using Mettapedia.NARS.Bridges.PLN.InformationAdjunction.U_L_freq_round_trip n hc
  · intro b hb n
    simpa using Mettapedia.NARS.Bridges.PLN.InformationAdjunction.galoisConnection_L_U_finite b hb n
  · intro b hb n
    simpa using Mettapedia.NARS.Bridges.PLN.InformationAdjunction.L_le_iff_le_U b hb n

/-! ## Master Package -/

structure PLNNARSRuleBridgeBundle : Prop where
  weight : WeightTransformBundle
  rules : RuleCorrespondenceBundle
  revision : RevisionCoherenceBundle
  adjunction : InformativenessAdjunctionBundle

theorem plnNarsRuleBridgeBundle : PLNNARSRuleBridgeBundle := by
  refine ⟨weightTransformBundle, ruleCorrespondenceBundle,
    revisionCoherenceBundle, informativenessAdjunctionBundle⟩

/-! ## NAL as the middle-term identity with defaulted term probabilities

Each first-order rule computes `P(C | A) = c f + (1 − c) q`
(`Mettapedia.ProbabilityTheory.TermLogic.condProb_eq_rule_of_condIndep`); for induction `c = s / (s + κ)` with
`s = P(A | B)` and `κ` the size ratio (`condProb_eq_odds_form`). NAL's induction puts its evidential horizon `k`
where `κ` stands and `1/2` where the base rate `q` stands, and reports the expectation `c f + (1 − c) / 2`. Hence
its expectation differs from PLN's strength by exactly `(c_κ − c_k)(f − q) + (1 − c_k)(q − 1/2)`
(`ruleValue_sub_nalExpectation`), and equals `P(C | A)` in every context where the size ratio is `k` and the base
rate outside the middle term is `1/2` (`condProb_eq_nalInductionExpectation`).

A NAL truth value `⟨f, c⟩` stands for the frequency interval `[f c, 1 − c (1 − f)]`; its product `f c` ("power")
is the interval's lower end, not its expectation. The deduction of Wang (1995),
`⟨f₁ f₂ / (f₁ + f₂ − f₁ f₂), c₁ c₂ (f₁ + f₂ − f₁ f₂)⟩`, has power `f₁ f₂ c₁ c₂` by construction
(`wang1995DeductionPower_eq`); the current NAL deduction is `⟨f₁ f₂, f₁ f₂ c₁ c₂⟩` (`Mettapedia.NARS.TruthFunctions`).

References: Goertzel, *The Mathematical Relationship Between PLN and NARS* (2026), Theorem 4.3 and Appendix A;
Wang, *Non-Axiomatic Reasoning System* (1995); Wang, *Non-Axiomatic Logic* (2013).
-/

open Mettapedia.ProbabilityTheory Mettapedia.ProbabilityTheory.TermLogic MeasureTheory

/-- NAL's expectation of a truth value `⟨f, c⟩`: `c f + (1 − c) / 2`. -/
noncomputable def nalExpectation (f c : ℝ) : ℝ := c * f + (1 - c) / 2

/-- The confidence of NAL's induction from the premise frequency `s` about the subject, horizon `k`: `s / (s + k)`. -/
noncomputable def nalInductionConfidence (s k : ℝ) : ℝ := s / (s + k)

/-- **The exact gap between PLN's rule and NAL's expectation.** With the rule's weight `c_κ` and base rate `q`, and
NAL's confidence `c_k`: `(c_κ f + (1 − c_κ) q) − (c_k f + (1 − c_k)/2) = (c_κ − c_k)(f − q) + (1 − c_k)(q − 1/2)`. -/
theorem ruleValue_sub_nalExpectation (cκ ck f q : ℝ) :
    ruleValue cκ f q - nalExpectation f ck = (cκ - ck) * (f - q) + (1 - ck) * (q - 1 / 2) := by
  unfold ruleValue nalExpectation
  ring

/-- **NAL's induction is exact where its defaults are true.** If the middle term screens the subject off from the
predicate, the size ratio `μ(A \ B) / μ(B)` equals the horizon `k`, and the base rate outside the middle term is
`1/2`, then NAL's induction expectation from the premises `P(A | B)` and `P(C | B)` is `P(C | A)`. -/
theorem condProb_eq_nalInductionExpectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B C : Set Ω} (hB : MeasurableSet B) (hBpos : μ.real B ≠ 0) (hA : μ.real A ≠ 0)
    (hin : CondIndepGiven μ A C B) (hout : CondIndepGiven μ A C Bᶜ) {k : ℝ} (hk : sizeRatio μ A B = k)
    (hq : condProb μ C Bᶜ = 1 / 2) :
    condProb μ C A = nalExpectation (condProb μ C B) (nalInductionConfidence (condProb μ A B) k) := by
  rw [condProb_eq_rule_of_condIndep μ hB hA hin hout, condProb_eq_odds_form μ A hB hBpos, hk, hq]
  unfold nalExpectation nalInductionConfidence
  ring

/-- The deduction frequency of Wang (1995). -/
noncomputable def wang1995DeductionFrequency (f1 f2 : ℝ) : ℝ :=
  f1 * f2 / (f1 + f2 - f1 * f2)

/-- The deduction confidence of Wang (1995). -/
noncomputable def wang1995DeductionConfidence (f1 f2 c1 c2 : ℝ) : ℝ :=
  c1 * c2 * (f1 + f2 - f1 * f2)

/-- The power (frequency × confidence) of Wang's 1995 deduction is `f₁ f₂ c₁ c₂`, by construction. -/
theorem wang1995DeductionPower_eq (f1 f2 c1 c2 : ℝ) (h : f1 + f2 - f1 * f2 ≠ 0) :
    wang1995DeductionFrequency f1 f2 * wang1995DeductionConfidence f1 f2 c1 c2 = f1 * f2 * c1 * c2 := by
  unfold wang1995DeductionFrequency wang1995DeductionConfidence
  field_simp [h]

end Mettapedia.NARS.Bridges.PLN.RuleCorrespondence
