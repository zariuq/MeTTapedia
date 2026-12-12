module

public import Mettapedia.PLN.Evidence.EvidenceSTVBridge
public import Mettapedia.Logic.MarkovPredictiveChaining
public import Mettapedia.PLN.TruthValues.PLNIndefiniteTruthBridge
public import Mettapedia.PLN.Evidence.PLNJointEvidence
public import Mettapedia.Logic.WMMarkovCanonical
public import Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions
public import Mettapedia.PLN.WorldModel.WorldModelITV
public import Mathlib.Data.Finset.Interval


@[expose] public section

noncomputable section

namespace Mettapedia.PLN.TruthValues.WMPLNDistributionalTruthFunctions

open Mettapedia.PLN.RuleFamilies.FirstOrder.PLNDeduction (STV clamp01 clamp01_nonneg clamp01_le_one)
open Mettapedia.PLN.RuleFamilies.FirstOrder.PLNConjunction (hypergeometricPMF)
open Mettapedia.PLN.TruthValues.PLNWeightTV (WTV)
open Mettapedia.PLN.TruthValues.PLNIndefiniteTruth (ITV)
open Mettapedia.PLN.TruthValues.PLNIndefiniteTruthBridge (ofBoundsAndCredibility)
open Mettapedia.PLN.TruthValues.PeTTaLibPLNTruthFunctions (TV)
open Mettapedia.PLN.Evidence.EvidenceClass (BinaryContext)
open Mettapedia.PLN.Evidence.EvidenceSTVBridge (evidenceToSTV)
open Mettapedia.PLN.Bridges.ProbabilityTheory.EvidenceDirichlet (IDMPredictiveContext DirichletParams)
open Mettapedia.PLN.WorldModel
open Mettapedia.PLN.Evidence.PLNJointEvidence
open Mettapedia.Logic.WMMarkovCanonical
open Mettapedia.Logic.MarkovPredictiveChaining
open scoped ENNReal

/-!
# WM-PLN Distributional Truth Functions

This file gathers the main distribution-backed truth-view families that sit
above the evidence carriers already formalized in the WM-PLN development.

The design follows the `BinaryWorldModel` principle: truth values are **views**
of evidence, not the primary semantic objects. The point of this file is to
publish those views in one discoverable place without collapsing distinct
regimes into a single overloaded `truthConjunction`-style API.

Current public regimes:

* Dirichlet-over-worlds joint-evidence views
  - proposition/link strength-confidence views
  - proposition/link WTV views
  - proposition/link ITV views (exact-invCDF Bayesian 95%)
* Markov-Dirichlet transition-query views
  - strength-confidence / WTV query views
  - Walley-IDM interval view
  - predictive chain mass (process-level rather than additive TV)
* Hypergeometric finite-population conjunction views
  - modal TV point view (re-exported from `WMPLNJustifiedTruthFunctions`)
  - support ITV, exposing the exact finite-population support interval
  - equal-tailed 95% CDF ITV, normalized over the clipped finite count window

The interval interface for hypergeometric conjunction is intentionally packaged as
an **honest support interval**. The current tree has PMF/CDF machinery, but not
yet a theorem-backed central-quantile selector for the raw support law itself.
This file adds a second, explicit equal-tailed 95% CDF interval view by
normalizing the PMF over the clipped finite count window. This keeps the public
interface truthful for both regimes:

* `truthConjunctionHypergeometricInterval`
  - exact support interval
* `truthConjunctionHypergeometricCDFInterval95`
  - genuine equal-tailed CDF interval on the normalized clipped count window

The CDF interval is intentionally named with its confidence level and should
not be mistaken for the support ITV above.

Worked examples for these public interfaces live in
`Mettapedia.Examples.PLN.WMPLNDistributionalExamples`.

## References

- P. Walley, *Statistical Reasoning with Imprecise Probabilities*,
  Chapman & Hall, 1991.
- B. Goertzel, M. Iklé, I. F. Goertzel, and A. Heljakka,
  *Probabilistic Logic Networks*, Springer, 2008.
- N. L. Johnson, A. W. Kemp, and S. Kotz,
  *Univariate Discrete Distributions* (3rd ed.), Wiley, 2005.
-/

/-! ## Dirichlet-over-worlds joint-evidence views -/

/-- STV proposition view extracted from the Dirichlet-over-worlds carrier. -/
noncomputable def truthDirichletOverWorldsPropSTV
    (κ : ℝ≥0∞) {n : ℕ} (E : JointEvidence n) (A : Fin n) : STV :=
  evidenceToSTV κ (JointEvidence.propEvidence (n := n) (E := E) A)

/-- STV link view extracted from the Dirichlet-over-worlds carrier. -/
noncomputable def truthDirichletOverWorldsLinkSTV
    (κ : ℝ≥0∞) {n : ℕ} (E : JointEvidence n) (A B : Fin n) : STV :=
  evidenceToSTV κ (JointEvidence.linkEvidence (n := n) (E := E) A B)

/-- WTV proposition view extracted from the Dirichlet-over-worlds carrier. -/
noncomputable def truthDirichletOverWorldsPropWTV
    (κ : ℝ≥0∞) {n : ℕ} (E : JointEvidence n) (A : Fin n) : WTV :=
  JointEvidence.propWTV κ E A

/-- WTV link view extracted from the Dirichlet-over-worlds carrier. -/
noncomputable def truthDirichletOverWorldsLinkWTV
    (κ : ℝ≥0∞) {n : ℕ} (E : JointEvidence n) (A B : Fin n) : WTV :=
  JointEvidence.linkWTV κ E A B

/-- Exact-invCDF 95% Bayesian ITV proposition view extracted from the
Dirichlet-over-worlds carrier. -/
noncomputable def truthDirichletOverWorldsPropITVBayesExact95
    {n : ℕ} (ctx : BinaryContext) (E : JointEvidence n) (A : Fin n) : ITV :=
  ITV.fromBayesCredible95ExactInvCDF (JointEvidence.propEvidence (n := n) (E := E) A) ctx

/-- Exact-invCDF 95% Bayesian ITV link view extracted from the
Dirichlet-over-worlds carrier. -/
noncomputable def truthDirichletOverWorldsLinkITVBayesExact95
    {n : ℕ} (ctx : BinaryContext) (E : JointEvidence n) (A B : Fin n) : ITV :=
  ITV.fromBayesCredible95ExactInvCDF (JointEvidence.linkEvidence (n := n) (E := E) A B) ctx

@[simp] theorem truthDirichletOverWorldsPropWTV_eq_propWTV
    (κ : ℝ≥0∞) {n : ℕ} (E : JointEvidence n) (A : Fin n) :
    truthDirichletOverWorldsPropWTV κ E A = JointEvidence.propWTV κ E A := rfl

@[simp] theorem truthDirichletOverWorldsLinkWTV_eq_linkWTV
    (κ : ℝ≥0∞) {n : ℕ} (E : JointEvidence n) (A B : Fin n) :
    truthDirichletOverWorldsLinkWTV κ E A B = JointEvidence.linkWTV κ E A B := rfl

@[simp] theorem truthDirichletOverWorldsPropITVBayesExact95_eq
    {n : ℕ} (ctx : BinaryContext) (E : JointEvidence n) (A : Fin n) :
    truthDirichletOverWorldsPropITVBayesExact95 ctx E A =
      ITV.fromBayesCredible95ExactInvCDF (JointEvidence.propEvidence (n := n) (E := E) A) ctx := rfl

@[simp] theorem truthDirichletOverWorldsLinkITVBayesExact95_eq
    {n : ℕ} (ctx : BinaryContext) (E : JointEvidence n) (A B : Fin n) :
    truthDirichletOverWorldsLinkITVBayesExact95 ctx E A B =
      ITV.fromBayesCredible95ExactInvCDF (JointEvidence.linkEvidence (n := n) (E := E) A B) ctx := rfl

/-! ## Markov-Dirichlet transition-query views -/

/-- STV view of a binary transition query over the Markov Dirichlet carrier. -/
noncomputable def truthMarkovDirichletTransitionSTV
    (κ : ℝ≥0∞) {k : ℕ} (W : MarkovTransitionWMState k) (q : MarkovTransitionQuery k) : STV :=
  evidenceToSTV κ
    (BinaryWorldModel.evidence (State := MarkovTransitionWMState k) (Query := MarkovTransitionQuery k) W q)

/-- WTV view of a binary transition query over the Markov Dirichlet carrier. -/
noncomputable def truthMarkovDirichletTransitionWTV
    (κ : ℝ≥0∞) {k : ℕ} (W : MarkovTransitionWMState k) (q : MarkovTransitionQuery k) : WTV :=
  BinaryWorldModel.queryWTV (State := MarkovTransitionWMState k) (Query := MarkovTransitionQuery k) κ W q

/-- Walley-IDM ITV view of a binary transition query over the Markov Dirichlet
carrier. This is the interval-facing predictive view for the transition row. -/
noncomputable abbrev truthMarkovDirichletTransitionITVWalley
    {k : ℕ} (ctx : IDMPredictiveContext) (W : MarkovTransitionWMState k)
    (q : MarkovTransitionQuery k) : ITV :=
  BinaryWorldModel.queryITV (State := MarkovTransitionWMState k) (Query := MarkovTransitionQuery k)
    ITVSemantics.walleyIDMPredictive ctx W q

/-- Exact-invCDF 95% Bayesian ITV view of a binary transition query over the
Markov Dirichlet carrier. -/
noncomputable def truthMarkovDirichletTransitionITVBayesExact95
    {k : ℕ} (ctx : BinaryContext) (W : MarkovTransitionWMState k)
    (q : MarkovTransitionQuery k) : ITV :=
  BinaryWorldModel.queryITV (State := MarkovTransitionWMState k) (Query := MarkovTransitionQuery k)
    ITVSemantics.bayesCredibleExact95 ctx W q

/-- Sequential predictive chain mass for Markov-Dirichlet futures.
This is intentionally not collapsed into STV/WTV because it is a path-mass
process quantity rather than a single additive query view. -/
noncomputable def truthMarkovDirichletPredictiveChainMass
    {k : ℕ} (hk : 0 < k) (prior : Fin k → DirichletParams k)
    (prev : Fin k) (c : Mettapedia.UniversalAI.UniversalPrediction.TransCounts k)
    (ys : List (Fin k)) : ℝ≥0∞ :=
  markovWMPosteriorChain (k := k) hk prior prev c ys

theorem truthMarkovDirichletTransitionITVWalley_width_add_credibility
    {k : ℕ} (ctx : IDMPredictiveContext) (W : MarkovTransitionWMState k)
    (q : MarkovTransitionQuery k) :
    (truthMarkovDirichletTransitionITVWalley ctx W q).width +
      (truthMarkovDirichletTransitionITVWalley ctx W q).credibility = 1 :=
  BinaryWorldModel.queryITVWidth_add_queryITVCredibility_walley
    (State := MarkovTransitionWMState k) (Query := MarkovTransitionQuery k) ctx W q

theorem truthMarkovDirichletPredictiveChainMass_le_one
    {k : ℕ} (hk : 0 < k) (prior : Fin k → DirichletParams k)
    (prev : Fin k) (c : Mettapedia.UniversalAI.UniversalPrediction.TransCounts k)
    (ys : List (Fin k)) :
    truthMarkovDirichletPredictiveChainMass hk prior prev c ys ≤ 1 :=
  markovWMPosteriorChain_le_one (k := k) hk prior prev c ys

/-! ## Hypergeometric finite-population conjunction views -/

/-- Modal point view for finite-population conjunction, re-exported from the
WM-justified truth-function interface. -/
abbrev truthConjunctionHypergeometricModal :=
  Mettapedia.PLN.TruthValues.WMPLNJustifiedTruthFunctions.truthConjunctionHypergeometric

/-- Upper support count of the hypergeometric intersection law, clipped to the
ambient population size for totalized inputs. -/
def hypergeometricSupportUpperCount (n a b : ℕ) : ℕ :=
  min n (min a b)

/-- Lower support count of the hypergeometric intersection law, clipped into the
valid support interval for totalized inputs. -/
def hypergeometricSupportLowerCount (n a b : ℕ) : ℕ :=
  min (hypergeometricSupportUpperCount n a b) (a + b - n)

theorem countDiv_le {n lo hi : ℕ} (hlo : lo ≤ hi) :
    (if _ : n = 0 then (0 : ℝ) else (lo : ℝ) / n) ≤ (if _ : n = 0 then 0 else (hi : ℝ) / n) := by
  by_cases hn : n = 0
  · simp [hn]
  · simpa [hn] using div_le_div_of_nonneg_right (by exact_mod_cast hlo) (by positivity : (0 : ℝ) ≤ n)

theorem countDiv_nonneg (n k : ℕ) :
    0 ≤ (if _ : n = 0 then (0 : ℝ) else (k : ℝ) / n) := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]; positivity

theorem countDiv_le_one {n k : ℕ} (hk : k ≤ n) :
    (if _ : n = 0 then (0 : ℝ) else (k : ℝ) / n) ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hnR_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp [hn]
    simpa [hnR_ne] using div_le_div_of_nonneg_right (by exact_mod_cast hk : (k : ℝ) ≤ n) (by positivity : (0 : ℝ) ≤ n)

/-- Interval view for finite-population conjunction.

This packages the exact support interval of the hypergeometric overlap law as
an ITV. The credibility coordinate reuses the modal PMF mass, clamped into
`[0,1]` for a stable public view. -/
noncomputable def truthConjunctionHypergeometricInterval (n a b : ℕ) : ITV :=
  ofBoundsAndCredibility
    (if _ : n = 0 then 0 else (hypergeometricSupportLowerCount n a b : ℝ) / n)
    (if _ : n = 0 then 0 else (hypergeometricSupportUpperCount n a b : ℝ) / n)
    (clamp01 (truthConjunctionHypergeometricModal n a b).c)
    (countDiv_le (Nat.min_le_left _ _))
    (countDiv_nonneg n _)
    (countDiv_le_one (Nat.min_le_left _ _))
    ⟨clamp01_nonneg _, clamp01_le_one _⟩

theorem truthConjunctionHypergeometricInterval_width_nonneg (n a b : ℕ) :
    0 ≤ (truthConjunctionHypergeometricInterval n a b).width :=
  (truthConjunctionHypergeometricInterval n a b).width_nonneg

theorem truthConjunctionHypergeometricInterval_credibility_in_unit (n a b : ℕ) :
    (truthConjunctionHypergeometricInterval n a b).credibility ∈ Set.Icc 0 1 :=
  (truthConjunctionHypergeometricInterval n a b).credibility_in_unit

/-! ### Hypergeometric equal-tailed 95% CDF interval -/

/-- Finite clipped count window used by the public hypergeometric CDF interface.

This keeps the CDF-based interval in the same ambient count range as the
support ITV while still allowing the PMF to contribute zero mass on impossible
counts inside the window. -/
def hypergeometricClippedCountWindow (n a b : ℕ) : Finset ℕ :=
  Finset.Icc (hypergeometricSupportLowerCount n a b) (hypergeometricSupportUpperCount n a b)

/-- Total mass of the hypergeometric PMF over the clipped public count window. -/
noncomputable def hypergeometricClippedCountMass (n a b : ℕ) : ℝ≥0∞ :=
  (hypergeometricClippedCountWindow n a b).sum (hypergeometricPMF n a b)

/-- Cumulative mass of the hypergeometric PMF on the clipped count window,
truncated at count `k`. -/
noncomputable def hypergeometricClippedCountCDFMass (n a b k : ℕ) : ℝ≥0∞ :=
  ((hypergeometricClippedCountWindow n a b).filter (· ≤ k)).sum (hypergeometricPMF n a b)

/-- Normalized hypergeometric CDF on the clipped public count window. -/
noncomputable def hypergeometricClippedCountCDF (n a b k : ℕ) : ℝ≥0∞ :=
  let mass := hypergeometricClippedCountMass n a b
  if _ : mass = 0 then 0 else hypergeometricClippedCountCDFMass n a b k / mass

/-- Lower equal-tail threshold for the public 95% hypergeometric CDF interval. -/
noncomputable def hypergeometricCDF95LowerThreshold : ℝ≥0∞ := (1 : ℝ≥0∞) / 40

/-- Upper equal-tail threshold for the public 95% hypergeometric CDF interval. -/
noncomputable def hypergeometricCDF95UpperThreshold : ℝ≥0∞ := (39 : ℝ≥0∞) / 40

/-- Candidate lower counts for the equal-tailed 95% hypergeometric CDF interval. -/
noncomputable def hypergeometricCDF95LowerCandidates (n a b : ℕ) : Finset ℕ :=
  (hypergeometricClippedCountWindow n a b).filter
    (fun k => hypergeometricCDF95LowerThreshold ≤ hypergeometricClippedCountCDF n a b k)

/-- Candidate upper counts for the equal-tailed 95% hypergeometric CDF interval. -/
noncomputable def hypergeometricCDF95UpperCandidates (n a b : ℕ) : Finset ℕ :=
  (hypergeometricClippedCountWindow n a b).filter
    (fun k => hypergeometricCDF95UpperThreshold ≤ hypergeometricClippedCountCDF n a b k)

/-- Lower count of the equal-tailed 95% hypergeometric CDF interval. -/
noncomputable def hypergeometricCDF95LowerCount (n a b : ℕ) : ℕ :=
  if h : (hypergeometricCDF95LowerCandidates n a b).Nonempty
  then (hypergeometricCDF95LowerCandidates n a b).min' h
  else hypergeometricSupportLowerCount n a b

/-- Upper count of the equal-tailed 95% hypergeometric CDF interval. -/
noncomputable def hypergeometricCDF95UpperCount (n a b : ℕ) : ℕ :=
  if h : (hypergeometricCDF95UpperCandidates n a b).Nonempty
  then (hypergeometricCDF95UpperCandidates n a b).min' h
  else hypergeometricSupportUpperCount n a b

theorem hypergeometricSupportLowerCount_le_upperCount (n a b : ℕ) :
    hypergeometricSupportLowerCount n a b ≤ hypergeometricSupportUpperCount n a b :=
  Nat.min_le_left _ _

theorem hypergeometricPMF_ne_top (n a b k : ℕ) : hypergeometricPMF n a b k ≠ ⊤ := by
  unfold hypergeometricPMF
  split_ifs with hvalid
  · exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (by exact_mod_cast (Nat.choose_pos hvalid.2.2.2).ne')
  · simp

theorem hypergeometricClippedCountMass_ne_top (n a b : ℕ) :
    hypergeometricClippedCountMass n a b ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun k _ => hypergeometricPMF_ne_top n a b k

theorem hypergeometricClippedCountCDF_at_upper
    (n a b : ℕ) (h0 : hypergeometricClippedCountMass n a b ≠ 0) :
    hypergeometricClippedCountCDF n a b (hypergeometricSupportUpperCount n a b) = 1 := by
  have hfilter :
      (hypergeometricClippedCountWindow n a b).filter (· ≤ hypergeometricSupportUpperCount n a b) =
        hypergeometricClippedCountWindow n a b :=
    Finset.filter_true_of_mem fun i hi => (Finset.mem_Icc.mp hi).2
  unfold hypergeometricClippedCountCDF
  rw [dite_eq_right h0]
  unfold hypergeometricClippedCountCDFMass
  rw [hfilter]
  simpa [hypergeometricClippedCountMass] using
    ENNReal.div_self h0 (hypergeometricClippedCountMass_ne_top n a b)

/-- The minimum of any nonempty filter of the clipped window lies inside the window. -/
private theorem min'_filter_window_bounds {n a b : ℕ} {p : ℕ → Prop} [DecidablePred p]
    (hS : ((hypergeometricClippedCountWindow n a b).filter p).Nonempty) :
    hypergeometricSupportLowerCount n a b ≤
        ((hypergeometricClippedCountWindow n a b).filter p).min' hS ∧
      ((hypergeometricClippedCountWindow n a b).filter p).min' hS ≤
        hypergeometricSupportUpperCount n a b :=
  Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1

theorem hypergeometricCDF95LowerCount_le_supportUpper (n a b : ℕ) :
    hypergeometricCDF95LowerCount n a b ≤ hypergeometricSupportUpperCount n a b := by
  by_cases hS : (hypergeometricCDF95LowerCandidates n a b).Nonempty
  · rw [hypergeometricCDF95LowerCount, dite_eq_left hS]; exact (min'_filter_window_bounds hS).2
  · simpa [hypergeometricCDF95LowerCount, hS] using hypergeometricSupportLowerCount_le_upperCount n a b

theorem hypergeometricSupportLowerCount_le_CDF95UpperCount (n a b : ℕ) :
    hypergeometricSupportLowerCount n a b ≤ hypergeometricCDF95UpperCount n a b := by
  by_cases hS : (hypergeometricCDF95UpperCandidates n a b).Nonempty
  · rw [hypergeometricCDF95UpperCount, dite_eq_left hS]; exact (min'_filter_window_bounds hS).1
  · simpa [hypergeometricCDF95UpperCount, hS] using hypergeometricSupportLowerCount_le_upperCount n a b

theorem hypergeometricCDF95UpperCount_le_supportUpper (n a b : ℕ) :
    hypergeometricCDF95UpperCount n a b ≤ hypergeometricSupportUpperCount n a b := by
  by_cases hS : (hypergeometricCDF95UpperCandidates n a b).Nonempty
  · rw [hypergeometricCDF95UpperCount, dite_eq_left hS]; exact (min'_filter_window_bounds hS).2
  · simp [hypergeometricCDF95UpperCount, hS]

theorem hypergeometricCDF95LowerCount_le_upperCount (n a b : ℕ) :
    hypergeometricCDF95LowerCount n a b ≤ hypergeometricCDF95UpperCount n a b := by
  by_cases hHi : (hypergeometricCDF95UpperCandidates n a b).Nonempty
  · by_cases hLo : (hypergeometricCDF95LowerCandidates n a b).Nonempty
    · have hhi_mem := Finset.min'_mem _ hHi
      have hthresh : hypergeometricCDF95LowerThreshold ≤ hypergeometricCDF95UpperThreshold := by
        simpa [hypergeometricCDF95LowerThreshold, hypergeometricCDF95UpperThreshold] using
          ENNReal.div_le_div_right (show (1 : ℝ≥0∞) ≤ 39 by norm_num) (40 : ℝ≥0∞)
      have hhi_mem_lo : (hypergeometricCDF95UpperCandidates n a b).min' hHi ∈
          hypergeometricCDF95LowerCandidates n a b :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hhi_mem).1,
          le_trans hthresh (Finset.mem_filter.mp hhi_mem).2⟩
      simpa [hypergeometricCDF95LowerCount, hypergeometricCDF95UpperCount, hLo, hHi] using
        Finset.min'_le _ _ hhi_mem_lo
    · simpa [hypergeometricCDF95LowerCount, hypergeometricCDF95UpperCount, hLo, hHi] using
        hypergeometricSupportLowerCount_le_CDF95UpperCount n a b
  · exact (hypergeometricCDF95LowerCount_le_supportUpper n a b).trans_eq
      (by simp [hypergeometricCDF95UpperCount, hHi])

/-- Equal-tailed 95% CDF interval view for finite-population conjunction.

Unlike `truthConjunctionHypergeometricInterval`, which returns the exact support
interval, this interface selects its lower and upper endpoints from the
normalized finite-support CDF on the clipped count window. The credibility
coordinate records the nominal 95% level used to choose the equal tails. -/
noncomputable def truthConjunctionHypergeometricCDFInterval95 (n a b : ℕ) : ITV :=
  ofBoundsAndCredibility
    (if _ : n = 0 then 0 else (hypergeometricCDF95LowerCount n a b : ℝ) / n)
    (if _ : n = 0 then 0 else (hypergeometricCDF95UpperCount n a b : ℝ) / n)
    (19 / 20 : ℝ)
    (countDiv_le (hypergeometricCDF95LowerCount_le_upperCount n a b))
    (countDiv_nonneg n _)
    (countDiv_le_one ((hypergeometricCDF95UpperCount_le_supportUpper n a b).trans (Nat.min_le_left _ _)))
    (by norm_num)

theorem truthConjunctionHypergeometricCDFInterval95_width_nonneg (n a b : ℕ) :
    0 ≤ (truthConjunctionHypergeometricCDFInterval95 n a b).width :=
  (truthConjunctionHypergeometricCDFInterval95 n a b).width_nonneg

theorem truthConjunctionHypergeometricCDFInterval95_credibility_eq (n a b : ℕ) :
    (truthConjunctionHypergeometricCDFInterval95 n a b).credibility = 19 / 20 := by
  simp [truthConjunctionHypergeometricCDFInterval95, ofBoundsAndCredibility]

end Mettapedia.PLN.TruthValues.WMPLNDistributionalTruthFunctions
