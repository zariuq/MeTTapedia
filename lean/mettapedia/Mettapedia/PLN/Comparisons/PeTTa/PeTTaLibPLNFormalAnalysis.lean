module

public import Mathlib.Tactic
public import Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions
public import Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions
public import Mettapedia.PLN.TruthValues.PLNBugAnalysis
public import Mettapedia.PLN.Evidence.NuEvidenceQuantaleBridge
public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDerivation
public import Mettapedia.PLN.RuleFamilies.FirstOrder.PLNInferenceRules

@[expose] public section

namespace Mettapedia.PLN.Comparisons.PeTTa.PeTTaLibPLNFormalAnalysis

open Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDerivation
open Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions
open Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions (TV MAX_CONF capConf)

/-!
# Formal Analysis of PeTTa `lib_pln.metta`

This file compares the transparent local PeTTa `lib_pln.metta` mirror against
the WM-backed justified truth-function layer, keeps the historical raw-min
confidence bug visible via `PLNBugAnalysis`, and places the canonical upstream
PLN confidence family alongside both lanes:

* **exact equality theorems** certify where the PeTTa mirror already matches the
  WM-backed justified rule (`revision`, `induction`, `abduction`, `negation`);
* **disagreement / counterexample theorems** mark places where canonical or
  historical formulas diverge (`canonicalDeduction_not_le_petta_wm_globally`,
  `historical_*_raw_min_conf_strictly_below_current_on_positive_inputs`,
  `truthInversion_catalog_ne_bayes_example`);
* **bound theorems** certify conservative admissibility relative to input
  confidences;
* **mirror-only rules** (`truthInversion`, `truthEquivalenceToImplication`,
  `truthTransitiveSimilarity`, `truthEvaluationImplication`) are matched to
  their strongest formal analogues in `PLNInferenceRules` / `PLNDeduction`.

## References

- B. Goertzel, M. Iklé, I. F. Goertzel, and A. Heljakka, *Probabilistic Logic
  Networks: A Comprehensive Framework for Uncertain Inference*, Springer (2009),
  Ch. 2, 5, 7 (deduction, induction, abduction, inversion, revision, similarity).
- P. Walley, *Inferences from Multinomial Data: Learning About a Bag of
  Marbles*, Journal of the Royal Statistical Society Series B 58(1) (1996),
  3–57 (weight/confidence calibration).
- Public upstream reference:
  `https://github.com/trueagi-io/PeTTa/blob/main/lib/lib_pln.metta`.
-/

/-- **Workhorse lemma.** The weight-to-confidence map `w2c(w) = w / (w+1)` never
inflates: for nonneg `w`, `w2c(w) ≤ w`. -/
theorem pettaw2c_le_self (w : ℝ) (hw : 0 ≤ w) :
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.w2c w ≤ w := by
  rw [Mettapedia.PLN.Evidence.NuEvidenceQuantaleBridge.Bridge.w2c_eq_div_of_nonneg w hw,
    div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg w]

/-- On any confidence already in `[0, MAX_CONF]`, clipping does nothing: `capConf c = c`. -/
theorem capConf_eq_self_of_mem_core (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ MAX_CONF) :
    capConf c = c := by
  simp [capConf, h0, h1]

private theorem w2c_mul3_le_min {s c1 c2 : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hc1 : c1 ∈ Set.Icc (0 : ℝ) MAX_CONF)
    (hc2 : c2 ∈ Set.Icc (0 : ℝ) MAX_CONF) :
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.w2c (s * c1 * c2) ≤ min c1 c2 := by
  have hMAX : MAX_CONF ≤ 1 := by norm_num [MAX_CONF]
  have hw0 : 0 ≤ s * c1 * c2 := mul_nonneg (mul_nonneg hs.1 hc1.1) hc2.1
  have h1 : s * c1 * c2 ≤ c1 := by
    have : s * c2 ≤ 1 := by nlinarith [hs.1, hs.2, hc2.1, hc2.2, hMAX]
    nlinarith [hc1.1]
  have h2 : s * c1 * c2 ≤ c2 := by
    have : s * c1 ≤ 1 := by nlinarith [hs.1, hs.2, hc1.1, hc1.2, hMAX]
    nlinarith [hc2.1]
  exact le_trans (pettaw2c_le_self _ hw0) (le_min h1 h2)

private theorem rawMinBuggy_lt_min {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) :
    Mettapedia.PLN.TruthValues.PLNBugAnalysis.inductionConfBuggy c1 c2 < min c1 c2 := by
  unfold Mettapedia.PLN.TruthValues.PLNBugAnalysis.inductionConfBuggy
    Mettapedia.PLN.TruthValues.PLNWeightTV.w2c
  set m : ℝ := min c1 c2
  have hm0 : 0 < m := lt_min h1 h2
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

namespace CanonicalUpstream

/-- Upstream canonical deduction confidence from the upstream PLN library `lib_pln.metta`. -/
noncomputable def truthDeductionConf (pq qr : TV) : ℝ :=
  pq.s * qr.s * pq.c * qr.c

/-- Upstream canonical induction confidence from the upstream PLN library `lib_pln.metta`. -/
noncomputable def truthInductionConf (ba bc : TV) : ℝ :=
  Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.w2c (bc.s * bc.c * ba.c)

/-- Upstream canonical abduction confidence from the upstream PLN library `lib_pln.metta`. -/
noncomputable def truthAbductionConf (ab cb : TV) : ℝ :=
  Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.w2c (ab.s * ab.c * cb.c)

/-- Upstream canonical modus-ponens confidence from the upstream PLN library `lib_pln.metta`. -/
noncomputable def truthModusPonensConf (p pq : TV) : ℝ :=
  p.s * pq.s * p.c * pq.c

/-- Upstream canonical disjunction helper from the upstream PLN library `lib_pln.metta`. -/
noncomputable def truthOr (a b : ℝ) : ℝ :=
  1 - (1 - a) * (1 - b)

/-- Upstream canonical symmetric-modus-ponens confidence from the upstream PLN library `lib_pln.metta`. -/
noncomputable def truthSymmetricModusPonensConf (a ab : TV) : ℝ :=
  a.c * ab.c * truthOr a.s ab.s

/-- Upstream canonical transitive-similarity confidence from the upstream PLN library `lib_pln.metta`. -/
noncomputable def truthTransitiveSimilarityConf (ab bc : TV) : ℝ :=
  ab.c * bc.c * truthOr ab.s bc.s

end CanonicalUpstream

theorem canonical_truthOr_mem_unit {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    CanonicalUpstream.truthOr a b ∈ Set.Icc (0 : ℝ) 1 := by
  unfold CanonicalUpstream.truthOr
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

private theorem prod_truthOr_le_min {s1 s2 c1 c2 : ℝ}
    (hs1 : s1 ∈ Set.Icc (0 : ℝ) 1) (hs2 : s2 ∈ Set.Icc (0 : ℝ) 1)
    (hc1 : c1 ∈ Set.Icc (0 : ℝ) 1) (hc2 : c2 ∈ Set.Icc (0 : ℝ) 1) :
    c1 * c2 * CanonicalUpstream.truthOr s1 s2 ≤ min c1 c2 := by
  have hor := (canonical_truthOr_mem_unit hs1 hs2).2
  have h1 : c1 * c2 * CanonicalUpstream.truthOr s1 s2 ≤ c1 * c2 := by
    simpa using mul_le_mul_of_nonneg_left hor (mul_nonneg hc1.1 hc2.1)
  have h2 : c1 * c2 ≤ min c1 c2 := le_min (by nlinarith [hc1.1, hc1.2, hc2.1, hc2.2])
    (by nlinarith [hc1.1, hc1.2, hc2.1, hc2.2])
  exact le_trans h1 h2

/-! ## Canonical upstream as a third comparison lane -/

theorem canonicalInduction_conf_le_inputs
    (ba bc : TV)
    (hbcS : bc.s ∈ Set.Icc (0 : ℝ) 1)
    (hbaC : ba.c ∈ Set.Icc (0 : ℝ) MAX_CONF)
    (hbcC : bc.c ∈ Set.Icc (0 : ℝ) MAX_CONF) :
    CanonicalUpstream.truthInductionConf ba bc ≤ min ba.c bc.c := by
  simpa [CanonicalUpstream.truthInductionConf, min_comm] using w2c_mul3_le_min hbcS hbcC hbaC

/-- **Ordering step 1 of 2 (induction).** The canonical PLN induction confidence
`w2c (sBC · cBC · cBA)` is always ≤ the current PeTTa / WM weight-min form on
in-range inputs. -/
theorem canonicalInduction_conf_le_petta_wm
    (a b c ba bc : TV)
    (hbcS : bc.s ∈ Set.Icc (0 : ℝ) 1)
    (hbaC : ba.c ∈ Set.Icc (0 : ℝ) MAX_CONF)
    (hbcC : bc.c ∈ Set.Icc (0 : ℝ) MAX_CONF) :
    CanonicalUpstream.truthInductionConf ba bc ≤
      (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction a b c ba bc).c := by
  rw [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction_c_eq_weight_min,
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.w2c_min_c2w,
    capConf_eq_self_of_mem_core ba.c hbaC.1 hbaC.2,
    capConf_eq_self_of_mem_core bc.c hbcC.1 hbcC.2]
  exact canonicalInduction_conf_le_inputs ba bc hbcS hbaC hbcC

/-- **Ordering step 2 of 2 (induction): the full three-lane chain.**
For in-range inputs, `canonical ≤ PeTTa-main = WM-justified`. -/
theorem canonicalInduction_conf_le_wm_best
    (a b c ba bc : TV)
    (hbcS : bc.s ∈ Set.Icc (0 : ℝ) 1)
    (hbaC : ba.c ∈ Set.Icc (0 : ℝ) MAX_CONF)
    (hbcC : bc.c ∈ Set.Icc (0 : ℝ) MAX_CONF) :
    CanonicalUpstream.truthInductionConf ba bc ≤
      (Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions.truthInduction a b c ba bc).c := by
  rw [Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions.truthInduction_conf_eq_min_capped,
    capConf_eq_self_of_mem_core ba.c hbaC.1 hbaC.2,
    capConf_eq_self_of_mem_core bc.c hbcC.1 hbcC.2]
  exact canonicalInduction_conf_le_inputs ba bc hbcS hbaC hbcC

theorem canonicalAbduction_conf_le_inputs
    (ab cb : TV)
    (habS : ab.s ∈ Set.Icc (0 : ℝ) 1)
    (habC : ab.c ∈ Set.Icc (0 : ℝ) MAX_CONF)
    (hcbC : cb.c ∈ Set.Icc (0 : ℝ) MAX_CONF) :
    CanonicalUpstream.truthAbductionConf ab cb ≤ min ab.c cb.c :=
  w2c_mul3_le_min habS habC hcbC

theorem canonicalAbduction_conf_le_petta_wm
    (a b c ab cb : TV)
    (habS : ab.s ∈ Set.Icc (0 : ℝ) 1)
    (habC : ab.c ∈ Set.Icc (0 : ℝ) MAX_CONF)
    (hcbC : cb.c ∈ Set.Icc (0 : ℝ) MAX_CONF) :
    CanonicalUpstream.truthAbductionConf ab cb ≤
      (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction a b c ab cb).c := by
  rw [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction_c_eq_weight_min,
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.w2c_min_c2w,
    capConf_eq_self_of_mem_core ab.c habC.1 habC.2,
    capConf_eq_self_of_mem_core cb.c hcbC.1 hcbC.2]
  exact canonicalAbduction_conf_le_inputs ab cb habS habC hcbC

theorem canonicalAbduction_conf_le_wm_best
    (a b c ab cb : TV)
    (habS : ab.s ∈ Set.Icc (0 : ℝ) 1)
    (habC : ab.c ∈ Set.Icc (0 : ℝ) MAX_CONF)
    (hcbC : cb.c ∈ Set.Icc (0 : ℝ) MAX_CONF) :
    CanonicalUpstream.truthAbductionConf ab cb ≤
      (Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions.truthAbduction a b c ab cb).c := by
  rw [Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions.truthAbduction_conf_eq_min_capped,
    capConf_eq_self_of_mem_core ab.c habC.1 habC.2,
    capConf_eq_self_of_mem_core cb.c hcbC.1 hcbC.2]
  exact canonicalAbduction_conf_le_inputs ab cb habS habC hcbC

theorem truthInversion_parametric_conf_le_inputs
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (b ab : TV)
    (hb : b.c ∈ Set.Icc (0 : ℝ) 1)
    (hab : ab.c ∈ Set.Icc (0 : ℝ) 1) :
    α * b.c * ab.c ≤ b.c ∧ α * b.c * ab.c ≤ ab.c := by
  have h1 : α * ab.c ≤ 1 := by nlinarith [hα.1, hα.2, hab.1, hab.2]
  have h2 : α * b.c ≤ 1 := by nlinarith [hα.1, hα.2, hb.1, hb.2]
  exact ⟨by nlinarith [hb.1], by nlinarith [hab.1]⟩

theorem canonicalDeduction_conf_le_edge_inputs
    (pq qr : TV)
    (hpqS : pq.s ∈ Set.Icc (0 : ℝ) 1)
    (hqrS : qr.s ∈ Set.Icc (0 : ℝ) 1)
    (hpqC : pq.c ∈ Set.Icc (0 : ℝ) 1)
    (hqrC : qr.c ∈ Set.Icc (0 : ℝ) 1) :
    CanonicalUpstream.truthDeductionConf pq qr ≤ pq.c ∧
    CanonicalUpstream.truthDeductionConf pq qr ≤ qr.c :=
  truthInversion_parametric_conf_le_inputs (pq.s * qr.s)
    ⟨mul_nonneg hpqS.1 hqrS.1, by nlinarith [hpqS.1, hpqS.2, hqrS.1, hqrS.2]⟩ pq qr hpqC hqrC

/-- **Negative result — deduction is different.**
Canonical deduction confidence is not globally below PeTTa's min-of-five form. -/
theorem canonicalDeduction_not_le_petta_wm_globally :
    ∃ p q r pq qr : TV,
      CanonicalUpstream.truthDeductionConf pq qr >
        min p.c (min q.c (min r.c (min pq.c qr.c))) :=
  ⟨⟨1, 0.1⟩, ⟨1, 0.1⟩, ⟨1, 0.1⟩, ⟨1, 1⟩, ⟨1, 1⟩, by
    norm_num [CanonicalUpstream.truthDeductionConf]⟩

theorem canonicalModusPonens_conf_le_petta_wm
    (p pq : TV)
    (hpS : p.s ∈ Set.Icc (0 : ℝ) 1)
    (hpqS : pq.s ∈ Set.Icc (0 : ℝ) 1)
    (hpC : p.c ∈ Set.Icc (0 : ℝ) 1)
    (hpqC : pq.c ∈ Set.Icc (0 : ℝ) 1) :
    CanonicalUpstream.truthModusPonensConf p pq ≤
      (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthModusPonens p pq).c := by
  simp only [CanonicalUpstream.truthModusPonensConf,
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthModusPonens]
  have hmulS : p.s * pq.s ≤ 1 := by nlinarith [hpS.1, hpS.2, hpqS.1, hpqS.2]
  have hconf : 0 ≤ p.c * pq.c := mul_nonneg hpC.1 hpqC.1
  nlinarith

theorem canonicalModusPonens_conf_le_wm_best
    (p pq : TV)
    (hpS : p.s ∈ Set.Icc (0 : ℝ) 1)
    (hpqS : pq.s ∈ Set.Icc (0 : ℝ) 1)
    (hpC : p.c ∈ Set.Icc (0 : ℝ) 1)
    (hpqC : pq.c ∈ Set.Icc (0 : ℝ) 1) :
    CanonicalUpstream.truthModusPonensConf p pq ≤
      (Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions.truthModusPonensConservative p pq).c :=
  canonicalModusPonens_conf_le_petta_wm p pq hpS hpqS hpC hpqC

theorem canonicalSymmetricModusPonens_conf_le_petta_wm
    (a ab : TV)
    (haS : a.s ∈ Set.Icc (0 : ℝ) 1)
    (habS : ab.s ∈ Set.Icc (0 : ℝ) 1)
    (haC : a.c ∈ Set.Icc (0 : ℝ) 1)
    (habC : ab.c ∈ Set.Icc (0 : ℝ) 1) :
    CanonicalUpstream.truthSymmetricModusPonensConf a ab ≤
      (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthSymmetricModusPonens a ab).c := by
  have hmirror :
      (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthSymmetricModusPonens a ab).c =
        min a.c ab.c := by
    have hone : (1.0 : ℝ) = 1 := by norm_num
    simp [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthSymmetricModusPonens,
      hone, habC.2, min_comm]
  rw [hmirror]
  exact prod_truthOr_le_min haS habS haC habC

theorem canonicalSymmetricModusPonens_conf_le_wm_conservative
    (a ab : TV)
    (haS : a.s ∈ Set.Icc (0 : ℝ) 1)
    (habS : ab.s ∈ Set.Icc (0 : ℝ) 1)
    (haC : a.c ∈ Set.Icc (0 : ℝ) 1)
    (habC : ab.c ∈ Set.Icc (0 : ℝ) 1) :
    CanonicalUpstream.truthSymmetricModusPonensConf a ab ≤
      (Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions.truthSymmetricModusPonensConservative a ab).c :=
  canonicalSymmetricModusPonens_conf_le_petta_wm a ab haS habS haC habC

theorem canonicalTransitiveSimilarity_conf_le_mirror
    (a b c ab bc : TV)
    (habS : ab.s ∈ Set.Icc (0 : ℝ) 1)
    (hbcS : bc.s ∈ Set.Icc (0 : ℝ) 1)
    (habC : ab.c ∈ Set.Icc (0 : ℝ) 1)
    (hbcC : bc.c ∈ Set.Icc (0 : ℝ) 1) :
    CanonicalUpstream.truthTransitiveSimilarityConf ab bc ≤
      (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthTransitiveSimilarity a b c ab bc).c := by
  simpa [CanonicalUpstream.truthTransitiveSimilarityConf,
      Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthTransitiveSimilarity] using
    prod_truthOr_le_min habS hbcS habC hbcC

/-! ## Direct comparison with the justified layer -/

theorem revision_matches_justified (t1 t2 : TV) :
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthRevision t1 t2 =
      truthRevision t1 t2 := by
  simp [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthRevision,
    Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions.truthRevision]

theorem revision_strength_matches_justified (t1 t2 : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthRevision t1 t2).s =
      (truthRevision t1 t2).s :=
  congrArg TV.s (revision_matches_justified t1 t2)

/-- **Revision matches the WM-backed rule exactly.** -/
theorem revision_conf_matches_justified (t1 t2 : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthRevision t1 t2).c =
      (truthRevision t1 t2).c :=
  congrArg TV.c (revision_matches_justified t1 t2)

theorem induction_matches_justified (a b c ba bc : TV) :
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction a b c ba bc =
      truthInduction a b c ba bc := by
  simp [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction,
    Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions.truthInduction]

theorem induction_strength_matches_justified (a b c ba bc : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction a b c ba bc).s =
      (truthInduction a b c ba bc).s :=
  congrArg TV.s (induction_matches_justified a b c ba bc)

theorem induction_conf_matches_justified (a b c ba bc : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction a b c ba bc).c =
      (truthInduction a b c ba bc).c :=
  congrArg TV.c (induction_matches_justified a b c ba bc)

theorem abduction_matches_justified (a b c ab cb : TV) :
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction a b c ab cb =
      truthAbduction a b c ab cb := by
  simp [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction,
    Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions.truthAbduction]

theorem abduction_strength_matches_justified (a b c ab cb : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction a b c ab cb).s =
      (truthAbduction a b c ab cb).s :=
  congrArg TV.s (abduction_matches_justified a b c ab cb)

theorem abduction_conf_matches_justified (a b c ab cb : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction a b c ab cb).c =
      (truthAbduction a b c ab cb).c :=
  congrArg TV.c (abduction_matches_justified a b c ab cb)

theorem deduction_matches_conservative (p q r pq qr : TV) :
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthDeduction p q r pq qr =
      truthDeductionConservative p q r pq qr := rfl

theorem modusPonens_matches_conservative (p pq : TV) :
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthModusPonens p pq =
      truthModusPonensConservative p pq := rfl

theorem symmetricModusPonens_matches_conservative (a ab : TV) :
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthSymmetricModusPonens a ab =
      truthSymmetricModusPonensConservative a ab := rfl

theorem negation_matches_justified (t : TV) :
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthNegation t =
      truthNegation t := rfl

/-! ## Core consequences -/

/-- The current PeTTa induction confidence takes the minimum in evidence-weight
space, not in raw confidence space. -/
theorem induction_conf_eq_weight_min (a b c ba bc : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction a b c ba bc).c =
      Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.w2c
        (min (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.c2w ba.c)
             (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.c2w bc.c)) :=
  Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction_c_eq_weight_min a b c ba bc

/-- Same corrected weight-space confidence shape for abduction. -/
theorem abduction_conf_eq_weight_min (a b c ab cb : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction a b c ab cb).c =
      Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.w2c
        (min (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.c2w ab.c)
             (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.c2w cb.c)) :=
  Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction_c_eq_weight_min a b c ab cb

theorem induction_conf_eq_min_capped (a b c ba bc : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction a b c ba bc).c =
      min (capConf ba.c) (capConf bc.c) := by
  rw [induction_conf_eq_weight_min,
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.w2c_min_c2w]

theorem abduction_conf_eq_min_capped (a b c ab cb : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction a b c ab cb).c =
      min (capConf ab.c) (capConf cb.c) := by
  rw [abduction_conf_eq_weight_min,
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.w2c_min_c2w]

theorem induction_conf_le_inputs
    (a b c ba bc : TV) (hba : 0 ≤ ba.c) (hbc : 0 ≤ bc.c) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction a b c ba bc).c ≤
      min ba.c bc.c := by
  rw [induction_conf_matches_justified]
  exact truthInduction_conf_le_inputs a b c ba bc hba hbc

theorem abduction_conf_le_inputs
    (a b c ab cb : TV) (hab : 0 ≤ ab.c) (hcb : 0 ≤ cb.c) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction a b c ab cb).c ≤
      min ab.c cb.c := by
  rw [abduction_conf_matches_justified]
  exact truthAbduction_conf_le_inputs a b c ab cb hab hcb

theorem deduction_conf_le_inputs
    (p q r pq qr : TV)
    (hp : 0 ≤ p.c) (hq : 0 ≤ q.c) (hr : 0 ≤ r.c) (hpq : 0 ≤ pq.c) (hqr : 0 ≤ qr.c) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthDeduction p q r pq qr).c ≤ p.c ∧
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthDeduction p q r pq qr).c ≤ q.c ∧
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthDeduction p q r pq qr).c ≤ r.c ∧
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthDeduction p q r pq qr).c ≤ pq.c ∧
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthDeduction p q r pq qr).c ≤ qr.c :=
  truthDeduction_conf_le_inputs p q r pq qr hp hq hr hpq hqr

theorem modusPonens_conf_le_inputs
    (p pq : TV) (hp : p.c ∈ Set.Icc (0 : ℝ) 1) (hpq : pq.c ∈ Set.Icc (0 : ℝ) 1) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthModusPonens p pq).c ≤ p.c ∧
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthModusPonens p pq).c ≤ pq.c :=
  truthModusPonens_conf_le_inputs p pq hp hpq

theorem symmetricModusPonens_conf_le_inputs (a ab : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthSymmetricModusPonens a ab).c ≤ a.c ∧
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthSymmetricModusPonens a ab).c ≤ ab.c :=
  truthSymmetricModusPonens_conf_le_inputs a ab

/-! ## Concrete anti-bug witnesses -/

theorem capConf_eq_self_of_mem (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ MAX_CONF) :
    capConf c = c :=
  capConf_eq_self_of_mem_core c h0 h1

/-- The WM-justified induction confidence reduces to `min ba.c bc.c` on `[0, MAX_CONF]`. -/
theorem wm_induction_conf_eq_min_of_bounded_inputs
    (a b c ba bc : TV)
    (hba0 : 0 ≤ ba.c) (hba1 : ba.c ≤ MAX_CONF)
    (hbc0 : 0 ≤ bc.c) (hbc1 : bc.c ≤ MAX_CONF) :
    (Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions.truthInduction a b c ba bc).c =
      min ba.c bc.c := by
  rw [truthInduction_conf_eq_min_capped,
    capConf_eq_self_of_mem ba.c hba0 hba1, capConf_eq_self_of_mem bc.c hbc0 hbc1]

/-- Current PeTTa induction has the same bounded-input confidence as the WM-backed rule. -/
theorem induction_conf_eq_min_of_bounded_inputs
    (a b c ba bc : TV)
    (hba0 : 0 ≤ ba.c) (hba1 : ba.c ≤ MAX_CONF)
    (hbc0 : 0 ≤ bc.c) (hbc1 : bc.c ≤ MAX_CONF) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction a b c ba bc).c =
      min ba.c bc.c := by
  rw [induction_conf_eq_min_capped,
    capConf_eq_self_of_mem ba.c hba0 hba1, capConf_eq_self_of_mem bc.c hbc0 hbc1]

/-- **Historical bug quantified.** On strictly-positive in-range input confidences,
the old raw-min formula `w2c (min cBA cBC)` is strictly below the current
PeTTa / WM weight-min value. -/
theorem historical_induction_raw_min_conf_strictly_below_current_on_positive_inputs
    (a b c ba bc : TV)
    (hba0 : 0 < ba.c) (hba1 : ba.c ≤ MAX_CONF)
    (hbc0 : 0 < bc.c) (hbc1 : bc.c ≤ MAX_CONF) :
    Mettapedia.PLN.TruthValues.PLNBugAnalysis.inductionConfBuggy ba.c bc.c <
      (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction a b c ba bc).c := by
  rw [induction_conf_eq_min_of_bounded_inputs a b c ba bc (le_of_lt hba0) hba1 (le_of_lt hbc0) hbc1]
  exact rawMinBuggy_lt_min hba0 hbc0

theorem wm_abduction_conf_eq_min_of_bounded_inputs
    (a b c ab cb : TV)
    (hab0 : 0 ≤ ab.c) (hab1 : ab.c ≤ MAX_CONF)
    (hcb0 : 0 ≤ cb.c) (hcb1 : cb.c ≤ MAX_CONF) :
    (Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions.truthAbduction a b c ab cb).c =
      min ab.c cb.c := by
  rw [truthAbduction_conf_eq_min_capped,
    capConf_eq_self_of_mem ab.c hab0 hab1, capConf_eq_self_of_mem cb.c hcb0 hcb1]

/-- Current PeTTa abduction has the same bounded-input confidence as the WM-backed rule. -/
theorem abduction_conf_eq_min_of_bounded_inputs
    (a b c ab cb : TV)
    (hab0 : 0 ≤ ab.c) (hab1 : ab.c ≤ MAX_CONF)
    (hcb0 : 0 ≤ cb.c) (hcb1 : cb.c ≤ MAX_CONF) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction a b c ab cb).c =
      min ab.c cb.c := by
  rw [abduction_conf_eq_min_capped,
    capConf_eq_self_of_mem ab.c hab0 hab1, capConf_eq_self_of_mem cb.c hcb0 hcb1]

/-- Historical abduction counterpart: the old raw-min formula is strictly
below the current PeTTa / WM weight-min value on positive in-range inputs. -/
theorem historical_abduction_raw_min_conf_strictly_below_current_on_positive_inputs
    (a b c ab cb : TV)
    (hab0 : 0 < ab.c) (hab1 : ab.c ≤ MAX_CONF)
    (hcb0 : 0 < cb.c) (hcb1 : cb.c ≤ MAX_CONF) :
    Mettapedia.PLN.TruthValues.PLNBugAnalysis.inductionConfBuggy ab.c cb.c <
      (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthAbduction a b c ab cb).c := by
  rw [abduction_conf_eq_min_of_bounded_inputs a b c ab cb (le_of_lt hab0) hab1 (le_of_lt hcb0) hcb1]
  exact rawMinBuggy_lt_min hab0 hcb0

/-! ### Concrete anti-bug numerics -/

example :
    let zero : TV := ⟨0, 0⟩
    let ba : TV := ⟨0.7, 0.9⟩
    let bc : TV := ⟨0.8, 0.9⟩
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction zero zero zero ba bc).c = 0.9 := by
  dsimp
  norm_num [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInduction,
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.w2c,
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.c2w,
    capConf, MAX_CONF]

example :
    let zero : TV := ⟨0, 0⟩
    let ba : TV := ⟨0.7, 0.9⟩
    let bc : TV := ⟨0.8, 0.9⟩
    (Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions.truthInduction zero zero zero ba bc).c = 0.9 := by
  simpa using wm_induction_conf_eq_min_of_bounded_inputs
    ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0.7, 0.9⟩ ⟨0.8, 0.9⟩
    (by norm_num) (by norm_num [MAX_CONF]) (by norm_num) (by norm_num [MAX_CONF])

example :
    Mettapedia.PLN.TruthValues.PLNBugAnalysis.inductionConfBuggy 0.9 0.9 = 0.9 / 1.9 := by
  norm_num [Mettapedia.PLN.TruthValues.PLNBugAnalysis.inductionConfBuggy,
    Mettapedia.PLN.TruthValues.PLNWeightTV.w2c]

example : (0.9 : ℝ) / 1.9 < 0.9 := by norm_num

/-! ## Strongest Formal Analogues for Mirror-Only Rules -/

/-! ### Inversion -/

@[simp] theorem truthInversion_strength_matches_catalog (b ab : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInversion b ab).s =
      truthInversionStrength ab := by
  simp [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInversion, truthInversionStrength]

theorem truthInversion_conf_formula (b ab : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInversion b ab).c =
      0.6 * b.c * ab.c := by
  simp [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthInversion]; ring

/-- **Two inversion-strength meanings disagree** (catalog `s_BA = s_AB` vs Bayes
`s_BA = s_AB · s_A / s_B`). -/
theorem truthInversion_catalog_ne_bayes_example :
    ∃ a b ab : TV,
      truthInversionStrength ab ≠ truthInversionBayesStrength a b ab :=
  ⟨⟨0.8, 0.2⟩, ⟨0.4, 0.9⟩, ⟨0.6, 0.8⟩, by
    norm_num [truthInversionStrength, truthInversionBayesStrength, bayesInversion]⟩

example :
    let b : TV := ⟨0.4, 0.9⟩
    let ab : TV := ⟨0.6, 0.8⟩
    let a1 : TV := ⟨0.8, 0.2⟩
    let a2 : TV := ⟨0.6, 0.2⟩
    truthInversionBayesStrength a1 b ab ≠ truthInversionBayesStrength a2 b ab := by
  norm_num [truthInversionBayesStrength, bayesInversion]

/-! ### Equivalence-to-Implication -/

@[simp] theorem truthEquivalenceToImplication_conf_eq (a b ab : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthEquivalenceToImplication a b ab).c = ab.c := by
  simp [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthEquivalenceToImplication]

theorem truthEquivalenceToImplication_threshold_branch
    (a b ab : TV) (h : 0.99 < ab.s * ab.c) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthEquivalenceToImplication a b ab).s = ab.s := by
  simp [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthEquivalenceToImplication, h]

theorem truthEquivalenceToImplication_nonthreshold_strength_eq_formal_analogue
    (a b ab : TV)
    (hthresh : ¬ 0.99 < ab.s * ab.c)
    (ha : 0 < a.s)
    (hab : 0 ≤ ab.s) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthEquivalenceToImplication a b ab).s =
      Mettapedia.PLN.RuleFamilies.FirstOrder.PLNInferenceRules.sim2inh ab.s a.s b.s := by
  have hab_plus : 0 < 1 + ab.s := by linarith
  have hsim : ¬(a.s = 0 ∨ ab.s = -1) := by rintro (h | h) <;> linarith
  simp [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthEquivalenceToImplication,
    Mettapedia.PLN.RuleFamilies.FirstOrder.PLNInferenceRules.sim2inh, hthresh, hsim, ha, hab_plus,
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.safeDiv]

/-! ### Transitive Similarity -/

theorem truthTransitiveSimilarity_strength_matches_formal_analogue (a b c ab bc : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthTransitiveSimilarity a b c ab bc).s =
      Mettapedia.PLN.RuleFamilies.FirstOrder.PLNInferenceRules.transitiveSimilarity ab.s bc.s a.s b.s c.s := by
  simp [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthTransitiveSimilarity,
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.transitiveSimilarityStrength,
    Mettapedia.PLN.RuleFamilies.FirstOrder.PLNInferenceRules.transitiveSimilarity]

theorem truthTransitiveSimilarity_conf_le_inputs (a b c ab bc : TV) :
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthTransitiveSimilarity a b c ab bc).c ≤ ab.c ∧
    (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthTransitiveSimilarity a b c ab bc).c ≤ bc.c := by
  constructor <;>
    simp [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthTransitiveSimilarity]

/-! ### Evaluation Implication -/

theorem truthEvaluationImplication_some_strength_formula
    (a b c ab ac : TV) (s : ℝ)
    (h :
      Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.simpleDeductionStrength
        b.s a.s c.s ab.s ac.s = some s) :
    Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthEvaluationImplication a b c ab ac =
      some ⟨s, (0.9 * 0.9) * min b.c (min a.c (min c.c (min ac.c (0.9 * ab.c))))⟩ := by
  simp [Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthEvaluationImplication, h]

theorem truthEvaluationImplication_some_strength_eq_formal_analogue
    (a b c ab ac : TV) (s : ℝ)
    (h :
      Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.simpleDeductionStrength
        b.s a.s c.s ab.s ac.s = some s) :
    s = Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDeduction.simpleDeductionStrengthFormula b.s a.s c.s ab.s ac.s := by
  unfold Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.simpleDeductionStrength at h
  by_cases hcons :
      Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDeduction.conditionalProbabilityConsistency b.s a.s ab.s ∧
      Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDeduction.conditionalProbabilityConsistency a.s c.s ac.s
  · by_cases ha : 0.99 < a.s
    · simp [hcons, ha,
        Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDeduction.simpleDeductionStrengthFormula] at h ⊢
      exact h.symm
    · have hden : 0 < 1 - a.s := by linarith
      simp [hcons, ha, hden,
        Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDeduction.simpleDeductionStrengthFormula,
        Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.safeDiv] at h ⊢
      exact h.symm
  · simp [hcons] at h

theorem truthEvaluationImplication_some_conf_le_inputs
    (a b c ab ac out : TV)
    (h :
      Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthEvaluationImplication a b c ab ac = some out)
    (ha : 0 ≤ a.c) (hb : 0 ≤ b.c) (hc : 0 ≤ c.c) (hab : 0 ≤ ab.c) (hac : 0 ≤ ac.c) :
    out.c ≤ b.c ∧ out.c ≤ a.c ∧ out.c ≤ c.c ∧ out.c ≤ ac.c ∧ out.c ≤ ab.c := by
  unfold Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.truthEvaluationImplication at h
  split at h
  · cases h
  · cases h
    set m : ℝ := min b.c (min a.c (min c.c (min ac.c (0.9 * ab.c))))
    have hm_nonneg : 0 ≤ m := le_min hb (le_min ha (le_min hc (le_min hac (by nlinarith))))
    have hsc : (0.9 * 0.9) * m ≤ m := by nlinarith
    have hmb : m ≤ b.c := min_le_left _ _
    have hma : m ≤ a.c := (min_le_right _ _).trans (min_le_left _ _)
    have hmc : m ≤ c.c := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmac : m ≤ ac.c :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hmab : m ≤ 0.9 * ab.c :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact ⟨hsc.trans hmb, hsc.trans hma, hsc.trans hmc, hsc.trans hmac, by nlinarith⟩

/-! ## Constructive WM-backed additions absent from current upstream PeTTa main -/

theorem predictiveImplication_conf_le_inputs
    (p pq : TV) (hp : p.c ∈ Set.Icc (0 : ℝ) 1) (hpq : pq.c ∈ Set.Icc (0 : ℝ) 1) :
    (truthPredictiveImplicationConservative p pq).c ≤ p.c ∧
    (truthPredictiveImplicationConservative p pq).c ≤ pq.c :=
  truthPredictiveImplication_conf_le_inputs p pq hp hpq

theorem conjunctionConditional_strength_lifts_to_wm
    (a ab : TV) (ha : 0 ≤ a.s) :
    ENNReal.ofReal (truthConjunctionConditionalConservative a ab).s =
      Mettapedia.PLN.RuleFamilies.FirstOrder.PLNConjunction.conjunctionConditional
        (ENNReal.ofReal a.s) (ENNReal.ofReal ab.s) :=
  truthConjunctionConditional_strength_lifts_to_wm a ab ha

theorem conjunctionConditional_conf_le_inputs
    (a ab : TV) (ha : a.c ∈ Set.Icc (0 : ℝ) 1) (hab : ab.c ∈ Set.Icc (0 : ℝ) 1) :
    (truthConjunctionConditionalConservative a ab).c ≤ a.c ∧
    (truthConjunctionConditionalConservative a ab).c ≤ ab.c :=
  truthConjunctionConditional_conf_le_inputs a ab ha hab

theorem conjunctionIndependent_strength_eq_product (a b : TV) :
    (truthConjunctionIndependentEvidenceStyle a b).s = a.s * b.s :=
  truthConjunctionIndependent_strength_eq a b

theorem conjunctionIndependent_conf_eq_weight_product (a b : TV) :
    (truthConjunctionIndependentEvidenceStyle a b).c =
      Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.w2c
        (Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.c2w a.c *
         Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions.c2w b.c) :=
  truthConjunctionIndependent_conf_eq a b

theorem conjunctionIndependent_strength_le_inputs
    (a b : TV) (ha : a.s ∈ Set.Icc (0 : ℝ) 1) (hb : b.s ∈ Set.Icc (0 : ℝ) 1) :
    (truthConjunctionIndependentEvidenceStyle a b).s ≤ a.s ∧
    (truthConjunctionIndependentEvidenceStyle a b).s ≤ b.s :=
  truthConjunctionIndependent_strength_le_inputs a b ha hb

theorem conjunctionHypergeometric_strength_nonneg (n a b : ℕ) :
    0 ≤ (truthConjunctionHypergeometric n a b).s :=
  truthConjunctionHypergeometric_strength_nonneg n a b

theorem conjunctionHypergeometric_strength_le_min_fraction
    (n a b : ℕ) (hn : 0 < n) (ha : a ≤ n) (hb : b ≤ n) :
    (truthConjunctionHypergeometric n a b).s ≤ (min a b : ℝ) / n :=
  truthConjunctionHypergeometric_strength_le_min_fraction n a b hn ha hb

theorem conjunctionHypergeometric_strength_le_one
    (n a b : ℕ) (hn : 0 < n) (ha : a ≤ n) (hb : b ≤ n) :
    (truthConjunctionHypergeometric n a b).s ≤ 1 :=
  truthConjunctionHypergeometric_strength_le_one n a b hn ha hb

theorem conjunctionHypergeometric_conf_nonneg (n a b : ℕ) :
    0 ≤ (truthConjunctionHypergeometric n a b).c :=
  truthConjunctionHypergeometric_conf_nonneg n a b

end Mettapedia.PLN.Comparisons.PeTTa.PeTTaLibPLNFormalAnalysis
