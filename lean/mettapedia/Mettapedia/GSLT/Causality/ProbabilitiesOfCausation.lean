module

public import Mettapedia.GSLT.Causality.WeightedResponseTypes

/-!
# Probabilities of necessity and sufficiency: abduction and the Tian–Pearl combined bounds

A population of the response-type GSLT is a finite law over individuals, each
with a natural treatment and a response type (`WeightedResponseTypes`). The
individual is the exogenous state of the model: it fixes the treatment taken
when nobody intervenes and the outcome under each treatment.

## Literature
* A. Balke and J. Pearl (1994), *Probabilistic Evaluation of Counterfactual
  Queries*, AAAI-94, pp. 230–237 (response-type simplex and linear-programming
  bounds).
* J. Tian and J. Pearl (2000), *Probabilities of causation: bounds and
  identification*, Annals of Mathematics and Artificial Intelligence
  28:287–313 (combined observational and experimental bounds for PN, PS, PNS,
  and identification under monotonicity and exogeneity).
* J. Pearl (2009), *Causality: Models, Reasoning, and Inference* (2nd ed.),
  Chapter 9 (*Probability of Causation: Interpretation and Identification*).
* A. P. Dawid, M. Musio and S. E. Fienberg (2014), *From statistical evidence
  to evidence of causality*, Bayesian Analysis 9(4):879–904.

## Main structure
* **Abduction as conditioning** (`condition`, `mass_condition`, `chance_condition`):
  updating the exogenous law via `BayesianInference.posterior` with an event indicator.
* **PN and PS** (`pn`, `ps`): Pearl's three-step abduction–action–prediction
  procedure on the saturated system (`pn_eq`, `ps_eq`).
* **The data fiber as a Cartesian product of swap intervals** (`swap`,
  `data_eq_iff_exists_swap`, `weightedAgree_intervention_iff_data_eq`):
  the populations sharing `data μ` are exactly the swaps of `μ` by admissible
  pairs `(treated, untreated) ∈ [treatedLow μ, treatedHigh μ] × [untreatedLow μ, untreatedHigh μ]`.
  `PN` is the affine projection onto the first coordinate (`pnLower_eq`, `pnUpper_eq`),
  `PS` onto the second (`psLower_eq`, `psUpper_eq`), and `PNS` is their Minkowski
  sum (`pnsLower_eq`, `pnsUpper_eq`). The Tian–Pearl bounds (`pn_bounds`,
  `ps_bounds`, `pns_combined_bounds`), sharpness (`pn_identifiedSet`,
  `ps_identifiedSet`, `pns_identifiedSet`), and extremal attainment
  (`pn_bounds_attained`, `ps_bounds_attained`, `pns_bounds_attained`) all follow
  directly from this product geometry.
* **Identification**: monotonicity (`NoHarm`) identifies PN and PS at their lower
  bounds (`pn_eq_of_noHarm`, `ps_eq_of_noHarm`); exogeneity identifies the
  experiments from observation (`experimental_eq_of_exogenous`) and together with
  monotonicity yields the excess risk ratio (`pn_eq_excessRiskRatio`,
  `ps_eq_of_exogenous`).
* **Controls**: `selfSelection_control`, `confounding_control`, and
  `rungTwo_does_not_identify`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Causality.ProbabilitiesOfCausation

open Mettapedia.GSLT
open Mettapedia.GSLT.HennessyMilner
open Mettapedia.GSLT.MinimalEnablingContext
open Mettapedia.GSLT.AdmissibleContextCongruence
open Mettapedia.GSLT.Causality.Hierarchy
open Mettapedia.GSLT.Causality.Hierarchy.ResponseTypes
open Mettapedia.GSLT.Causality.WeightedObservers
open Mettapedia.GSLT.Causality.WeightedResponseTypes
open Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.BayesianInference

/-! ## Abduction: conditioning a finite law on an observed event -/

section Abduction

variable {Ω : Type*} [Fintype Ω] (law : Prob Ω)

/-- **Abduction**: the posterior of a finite law given that the drawn point lies
in an observed event, by `BayesianInference.posterior` with the indicator of the
event as likelihood. -/
noncomputable def condition (event : Set Ω) (possible : 0 < mass law event) : Prob Ω :=
  posterior law (event.indicator 1) (indicator_one_nonneg event) possible

theorem condition_apply (event : Set Ω) (possible : 0 < mass law event) (ω : Ω) :
    (condition law event possible).1 ω = law.1 ω * event.indicator 1 ω / mass law event :=
  rfl

/-- **The posterior probability of an event is the conditional probability.** -/
theorem mass_condition (event event' : Set Ω) (possible : 0 < mass law event) :
    mass (condition law event possible) event' = mass law (event ∩ event') / mass law event := by
  have product : (fun ω => event.indicator (1 : Ω → ℝ) ω * event'.indicator 1 ω) =
      (event ∩ event').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  have step := evidence_posterior law (event.indicator 1) (event'.indicator 1)
    (indicator_one_nonneg event) possible
  rwa [product] at step

/-- After abduction the observed event is certain. -/
theorem mass_condition_self (event : Set Ω) (possible : 0 < mass law event) :
    mass (condition law event possible) event = 1 := by
  rw [mass_condition, Set.inter_self, div_self possible.ne']

/-- **The weighted observer after abduction** is the conditional probability of
the formula given the observed event. -/
theorem chance_condition {S : GSLT} (M : System S) (draw : Ω → S.Term) (event : Set Ω)
    (possible : 0 < mass law event) (formula : Formula M.Atom M.Label) :
    chance M (condition law event possible) draw formula =
      mass law (event ∩ {ω | M.sat formula (draw ω)}) / mass law event :=
  mass_condition law event _ possible

end Abduction

/-! ## Records, the data of an experiment, and the eight weights -/

/-- The record observed when nobody intervenes: the treatment taken and the outcome. -/
def record (treated effect : Bool) : Set Individual :=
  {individual | realization none individual = (treated, effect)}

/-- **The observational probability** `P(X = x, Y = y)`: the passive query "left
to run, the individual shows this treatment and this outcome", nobody intervening. -/
noncomputable def observational (population : Prob Individual) (treated effect : Bool) : ℝ :=
  passiveProbability population none (showsRealization (treated, effect))

theorem observational_eq_mass (population : Prob Individual) (treated effect : Bool) :
    observational population treated effect = mass population (record treated effect) :=
  congrArg (mass population)
    (Set.ext fun individual => sat_showsRealization (treated, effect) none individual)

/-- **The data of an experiment**: the observational joint law of treatment and
outcome, and the two experimental marginals. -/
structure Data where
  /-- `P(X = x, Y = y)`. -/
  observed : Bool → Bool → ℝ
  /-- `P(Y_x = 1)`. -/
  experimented : Bool → ℝ

/-- The data of a population. -/
noncomputable def data (population : Prob Individual) : Data :=
  ⟨observational population, experimental population⟩

namespace Data

variable (d : Data)

/-- `P(y)`: the effect observed, nobody intervening. -/
noncomputable def effect : ℝ := d.observed true true + d.observed false true

/-- Tian–Pearl's lower bound on PN. -/
noncomputable def pnLower : ℝ :=
  max 0 ((d.effect - d.experimented false) / d.observed true true)

/-- Tian–Pearl's upper bound on PN. -/
noncomputable def pnUpper : ℝ :=
  min 1 ((1 - d.experimented false - d.observed false false) / d.observed true true)

/-- Tian–Pearl's lower bound on PS. -/
noncomputable def psLower : ℝ :=
  max 0 ((d.experimented true - d.effect) / d.observed false false)

/-- Tian–Pearl's upper bound on PS. -/
noncomputable def psUpper : ℝ :=
  min 1 ((d.experimented true - d.observed true true) / d.observed false false)

/-- Tian–Pearl's combined lower bound on PNS. -/
noncomputable def pnsLower : ℝ :=
  max (max 0 (d.experimented true - d.experimented false))
    (max (d.effect - d.experimented false) (d.experimented true - d.effect))

/-- Tian–Pearl's combined upper bound on PNS. -/
noncomputable def pnsUpper : ℝ :=
  min (min (d.experimented true) (1 - d.experimented false))
    (min (d.observed true true + d.observed false false)
      (d.experimented true - d.experimented false + d.observed true false +
        d.observed false true))

end Data

section Weights

variable (μ : Prob Individual)

/-- The probability of an event, over the eight individuals. -/
theorem mass_eq_eight (event : Set Individual) :
    mass μ event =
      (μ.1 (false, .never) * event.indicator 1 (false, .never) +
          μ.1 (false, .helped) * event.indicator 1 (false, .helped) +
          μ.1 (false, .hurt) * event.indicator 1 (false, .hurt) +
          μ.1 (false, .always) * event.indicator 1 (false, .always)) +
        (μ.1 (true, .never) * event.indicator 1 (true, .never) +
          μ.1 (true, .helped) * event.indicator 1 (true, .helped) +
          μ.1 (true, .hurt) * event.indicator 1 (true, .hurt) +
          μ.1 (true, .always) * event.indicator 1 (true, .always)) := by
  rw [mass_eq_sum, sum_individual]

theorem total_eight :
    (μ.1 (false, .never) + μ.1 (false, .helped) + μ.1 (false, .hurt) + μ.1 (false, .always)) +
      (μ.1 (true, .never) + μ.1 (true, .helped) + μ.1 (true, .hurt) + μ.1 (true, .always)) = 1 := by
  rw [← sum_individual]; exact μ.2.2

theorem mass_singleton (individual : Individual) : mass μ {individual} = μ.1 individual := by
  rw [mass_eq_sum, Finset.sum_eq_single individual]
  · simp
  · intro other _ different; simp [different]
  · intro absent; exact absurd (Finset.mem_univ _) absent

theorem observational_true_true :
    observational μ true true = μ.1 (true, .helped) + μ.1 (true, .always) := by
  rw [observational_eq_mass, mass_eq_eight]; simp [record, realization, Response.outcome]

theorem observational_true_false :
    observational μ true false = μ.1 (true, .never) + μ.1 (true, .hurt) := by
  rw [observational_eq_mass, mass_eq_eight]; simp [record, realization, Response.outcome]

theorem observational_false_true :
    observational μ false true = μ.1 (false, .hurt) + μ.1 (false, .always) := by
  rw [observational_eq_mass, mass_eq_eight]; simp [record, realization, Response.outcome]

theorem observational_false_false :
    observational μ false false = μ.1 (false, .never) + μ.1 (false, .helped) := by
  rw [observational_eq_mass, mass_eq_eight]; simp [record, realization, Response.outcome]

theorem experimental_true_eight :
    experimental μ true = μ.1 (false, .helped) + μ.1 (false, .always) +
      (μ.1 (true, .helped) + μ.1 (true, .always)) := by
  rw [experimental_eq_mass, mass_eq_eight]; simp [Response.outcome]

theorem experimental_false_eight :
    experimental μ false = μ.1 (false, .hurt) + μ.1 (false, .always) +
      (μ.1 (true, .hurt) + μ.1 (true, .always)) := by
  rw [experimental_eq_mass, mass_eq_eight]; simp [Response.outcome]

theorem pns_eight : pns μ = μ.1 (false, .helped) + μ.1 (true, .helped) := by
  rw [pns_eq_mass, mass_eq_eight]; simp

theorem harmProbability_eight : harmProbability μ = μ.1 (false, .hurt) + μ.1 (true, .hurt) := by
  rw [harmProbability_eq_mass, mass_eq_eight]; simp

/-- The passive probability of the effect is the sum of the two observational cells with the effect. -/
theorem probability_effectObserved_eq_effect :
    probability μ none effectObserved = (data μ).effect := by
  rw [probability_eq_mass (event := {individual | individual.2.outcome individual.1 = true}) μ none
    fun individual => sat_effectObserved none individual, mass_eq_eight]
  change _ = observational μ true true + observational μ false true
  rw [observational_true_true, observational_false_true]
  simp [Response.outcome]; ring

end Weights

/-! ## Probabilities of necessity and of sufficiency -/

/-- **Abduction from a record**: the posterior law of the individual given that,
left alone, it showed this treatment and this outcome. -/
noncomputable def abduce (population : Prob Individual) (treated effect : Bool)
    (possible : 0 < observational population treated effect) : Prob Individual :=
  condition population (record treated effect) (by rwa [← observational_eq_mass])

/-- **The probability of necessity** `PN = P(Y_0 = 0 | X = 1, Y = 1)`: abduce the
individual from the record "treated, effect shown", withhold treatment, and
predict that the effect does not show. -/
noncomputable def pn (population : Prob Individual)
    (possible : 0 < observational population true true) : ℝ :=
  probability (abduce population true true possible) none (noEffectUnder false)

/-- **The probability of sufficiency** `PS = P(Y_1 = 1 | X = 0, Y = 0)`: abduce
the individual from the record "untreated, no effect", treat, and predict that
the effect shows. -/
noncomputable def ps (population : Prob Individual)
    (possible : 0 < observational population false false) : ℝ :=
  probability (abduce population false false possible) none (effectUnder true)

private theorem abduce_counterfactual_singleton (μ : Prob Individual) (treated effect : Bool)
    (possible : 0 < observational μ treated effect)
    (formula : Formula ladder.Atom ladder.Label) (target : Individual)
    (hset : record treated effect ∩ {individual | ladder.sat formula (drawn none individual)} =
      {target}) :
    probability (abduce μ treated effect possible) none formula =
      μ.1 target / observational μ treated effect := by
  unfold probability abduce
  rw [chance_condition, hset, mass_singleton, observational_eq_mass]

section NecessityDefs

variable (μ : Prob Individual)

/-- **PN in the weights**: the weight of the treated helped over that of the
treated with the effect. -/
theorem pn_eq (possible : 0 < observational μ true true) :
    pn μ possible = μ.1 (true, .helped) / observational μ true true :=
  abduce_counterfactual_singleton μ true true possible (noEffectUnder false) (true, .helped) (by
    ext ⟨natural, response⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, record, realization, sat_noEffectUnder,
      Set.mem_singleton_iff]
    cases natural <;> cases response <;> simp [Response.outcome])

/-- **PS in the weights**: the weight of the untreated helped over that of the
untreated without the effect. -/
theorem ps_eq (possible : 0 < observational μ false false) :
    ps μ possible = μ.1 (false, .helped) / observational μ false false :=
  abduce_counterfactual_singleton μ false false possible (effectUnder true) (false, .helped) (by
    ext ⟨natural, response⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, record, realization, sat_effectUnder,
      Set.mem_singleton_iff]
    cases natural <;> cases response <;> simp [Response.outcome])

end NecessityDefs

/-! ## The swap: what the data leave open -/

/-- The sign of a response type in the swap: helped and hurt gain, always and never lose. -/
def swapSign : Response → ℝ
  | .helped => 1
  | .hurt => 1
  | .always => -1
  | .never => -1

/-- The weight moved in each group of natural treatment. -/
def swapAmount (treated untreated : ℝ) : Bool → ℝ
  | true => treated
  | false => untreated

/-- The weights after the swap. -/
def swapWeight (μ : Prob Individual) (treated untreated : ℝ) (individual : Individual) : ℝ :=
  μ.1 individual + swapAmount treated untreated individual.1 * swapSign individual.2

/-- **The swap**: among the naturally treated, move `treated` from always to
helped and from never to hurt; among the naturally untreated, move `untreated`
likewise. A negative amount moves the other way. -/
noncomputable def swap (μ : Prob Individual) (treated untreated : ℝ)
    (valid : ∀ individual, 0 ≤ swapWeight μ treated untreated individual) : Prob Individual :=
  ⟨swapWeight μ treated untreated, valid, by
    rw [sum_individual]
    have total := total_eight μ
    simp only [swapWeight, swapAmount, swapSign]
    linarith⟩

section Swap

variable (μ : Prob Individual) (treated untreated : ℝ)
  (valid : ∀ individual, 0 ≤ swapWeight μ treated untreated individual)

theorem swap_apply (individual : Individual) :
    (swap μ treated untreated valid).1 individual = swapWeight μ treated untreated individual :=
  rfl

theorem mass_swap (event : Set Individual) :
    mass (swap μ treated untreated valid) event = mass μ event +
      treated * (event.indicator 1 (true, .helped) + event.indicator 1 (true, .hurt) -
        event.indicator 1 (true, .always) - event.indicator 1 (true, .never)) +
      untreated * (event.indicator 1 (false, .helped) + event.indicator 1 (false, .hurt) -
        event.indicator 1 (false, .always) - event.indicator 1 (false, .never)) := by
  rw [mass_eq_eight, mass_eq_eight]
  simp only [swap_apply, swapWeight, swapAmount, swapSign]
  ring

omit μ treated untreated valid in
/-- Individuals that show the same under a regime satisfy the same passive
queries under it. -/
theorem passive_sat_drawn_iff {imposed : Option Bool} {individual individual' : Individual}
    (same : realization imposed individual = realization imposed individual')
    (query : PassiveQuery) :
    (passive quantities).sat query (drawn imposed individual) ↔
      (passive quantities).sat query (drawn imposed individual') :=
  passive_sat_iff_of_agree everyIntervention quantities
    ⟨realizationMatch imposed [individual] [individual'],
      realizationMatch_isReductionBisimulation
        (fun _ member => ⟨individual', List.mem_singleton_self _, by
          rw [List.mem_singleton.mp member]; exact same.symm⟩)
        (fun _ member => ⟨individual, List.mem_singleton_self _, by
          rw [List.mem_singleton.mp member]; exact same⟩),
      Or.inr (Or.inr ⟨individual, individual', rfl, rfl, same⟩)⟩ query

omit μ treated untreated valid in
theorem indicator_eq_of_iff {event : Set Individual} {first second : Individual}
    (same : first ∈ event ↔ second ∈ event) :
    event.indicator (1 : Individual → ℝ) first = event.indicator 1 second := by
  by_cases member : first ∈ event
  · rw [Set.indicator_of_mem member, Set.indicator_of_mem (same.mp member)]; rfl
  · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem fun m => member (same.mpr m)]

/-- **The swap changes no passive query under any regime.** -/
theorem passiveProbability_swap (imposed : Option Bool) (query : PassiveQuery) :
    passiveProbability (swap μ treated untreated valid) imposed query =
      passiveProbability μ imposed query := by
  have pair : ∀ first second : Individual,
      realization imposed first = realization imposed second →
        {ω | (passive quantities).sat query (drawn imposed ω)}.indicator (1 : Individual → ℝ) first =
          {ω | (passive quantities).sat query (drawn imposed ω)}.indicator 1 second :=
    fun first second same => indicator_eq_of_iff (passive_sat_drawn_iff same query)
  change mass (swap μ treated untreated valid)
      {ω | (passive quantities).sat query (drawn imposed ω)} =
    mass μ {ω | (passive quantities).sat query (drawn imposed ω)}
  rw [mass_swap]
  rcases imposed with _ | _ | _
  · rw [pair (true, .helped) (true, .always) rfl, pair (true, .hurt) (true, .never) rfl,
      pair (false, .helped) (false, .never) rfl, pair (false, .hurt) (false, .always) rfl]; ring
  · rw [pair (true, .helped) (true, .never) rfl, pair (true, .hurt) (true, .always) rfl,
      pair (false, .helped) (false, .never) rfl, pair (false, .hurt) (false, .always) rfl]; ring
  · rw [pair (true, .helped) (true, .always) rfl, pair (true, .hurt) (true, .never) rfl,
      pair (false, .helped) (false, .always) rfl, pair (false, .hurt) (false, .never) rfl]; ring

/-- **The swap preserves weighted rung two.** -/
theorem weightedAgree_swap :
    WeightedAgree .intervention (swap μ treated untreated valid) μ :=
  fun imposed query => passiveProbability_swap μ treated untreated valid imposed query

/-- The experimental marginal is a passive query under the regime. -/
theorem experimental_eq_passiveProbability (population : Prob Individual) (treatment : Bool) :
    experimental population treatment =
      passiveProbability population (some treatment) (.dia () (.atom .effect)) := by
  rw [passiveProbability_eq_probability]; rfl

omit μ treated untreated valid in
/-- **The data are rung-2 quantities**: populations agreeing at weighted rung two
have the same data. -/
theorem data_eq_of_weightedAgree {population population' : Prob Individual}
    (agree : WeightedAgree .intervention population population') :
    data population = data population' := by
  unfold data
  congr 1
  · funext treated effect; exact agree none _
  · funext treatment
    rw [experimental_eq_passiveProbability, experimental_eq_passiveProbability]
    exact agree _ _

/-- **The swap preserves the data.** -/
theorem data_swap : data (swap μ treated untreated valid) = data μ :=
  data_eq_of_weightedAgree (weightedAgree_swap μ treated untreated valid)

theorem observational_swap (treatedValue effect : Bool) :
    observational (swap μ treated untreated valid) treatedValue effect =
      observational μ treatedValue effect :=
  passiveProbability_swap μ treated untreated valid none _

/-- **The swap moves PNS by the weight moved.** -/
theorem pns_swap : pns (swap μ treated untreated valid) = pns μ + treated + untreated := by
  rw [pns_eight, pns_eight]
  simp only [swap_apply, swapWeight, swapAmount, swapSign]
  ring

/-- **The swap moves PN by the weight moved among the treated.** -/
theorem pn_swap (possible : 0 < observational (swap μ treated untreated valid) true true) :
    pn (swap μ treated untreated valid) possible =
      (μ.1 (true, .helped) + treated) / observational μ true true := by
  rw [pn_eq, observational_swap, swap_apply]
  simp only [swapWeight, swapAmount, swapSign]
  ring_nf

/-- **The swap moves PS by the weight moved among the untreated.** -/
theorem ps_swap (possible : 0 < observational (swap μ treated untreated valid) false false) :
    ps (swap μ treated untreated valid) possible =
      (μ.1 (false, .helped) + untreated) / observational μ false false := by
  rw [ps_eq, observational_swap, swap_apply]
  simp only [swapWeight, swapAmount, swapSign]
  ring_nf

end Swap

/-! ## The data fiber is exactly the swaps -/

/-- **The populations with the data of `μ` are exactly the swaps of `μ`.** -/
theorem data_eq_iff_exists_swap {μ ν : Prob Individual} :
    data ν = data μ ↔ ∃ (treated untreated : ℝ)
      (valid : ∀ individual, 0 ≤ swapWeight μ treated untreated individual),
      ν = swap μ treated untreated valid := by
  constructor
  · intro same
    have tt : observational ν true true = observational μ true true :=
      congrFun (congrFun (congrArg Data.observed same) true) true
    have tf : observational ν true false = observational μ true false :=
      congrFun (congrFun (congrArg Data.observed same) true) false
    have ft : observational ν false true = observational μ false true :=
      congrFun (congrFun (congrArg Data.observed same) false) true
    have ff : observational ν false false = observational μ false false :=
      congrFun (congrFun (congrArg Data.observed same) false) false
    have e1 : experimental ν true = experimental μ true :=
      congrFun (congrArg Data.experimented same) true
    have e0 : experimental ν false = experimental μ false :=
      congrFun (congrArg Data.experimented same) false
    rw [observational_true_true, observational_true_true] at tt
    rw [observational_true_false, observational_true_false] at tf
    rw [observational_false_true, observational_false_true] at ft
    rw [observational_false_false, observational_false_false] at ff
    rw [experimental_true_eight, experimental_true_eight] at e1
    rw [experimental_false_eight, experimental_false_eight] at e0
    have weights : ∀ individual, ν.1 individual =
        swapWeight μ (ν.1 (true, .helped) - μ.1 (true, .helped))
          (ν.1 (false, .helped) - μ.1 (false, .helped)) individual := by
      rintro ⟨natural, response⟩
      cases natural <;> cases response <;> simp only [swapWeight, swapAmount, swapSign] <;> linarith
    exact ⟨_, _, fun individual => by rw [← weights individual]; exact ν.2.1 individual,
      Subtype.ext (funext weights)⟩
  · rintro ⟨treated, untreated, valid, rfl⟩
    exact data_swap μ treated untreated valid

/-- **On response types, weighted rung two is exactly the observational and
experimental data**: two populations agree on every passive query under every
regime exactly when they have the same Tian–Pearl data. -/
theorem weightedAgree_intervention_iff_data_eq {μ ν : Prob Individual} :
    WeightedAgree .intervention ν μ ↔ data ν = data μ :=
  ⟨data_eq_of_weightedAgree, fun same => by
    obtain ⟨treated, untreated, valid, rfl⟩ := data_eq_iff_exists_swap.mp same
    exact weightedAgree_swap μ treated untreated valid⟩

/-! ## The admissible swap box and exact bound identities -/

private theorem max_add_max_four (a b c d : ℝ) :
    max a b + max c d = max (max (a + c) (b + d)) (max (b + c) (a + d)) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · rw [max_eq_right hab, max_eq_right hcd]
    exact (le_antisymm (max_le (max_le (by linarith) le_rfl) (max_le (by linarith) (by linarith)))
      (le_max_of_le_left (le_max_right _ _))).symm
  · rw [max_eq_right hab, max_eq_left hdc]
    exact (le_antisymm (max_le (max_le (by linarith) (by linarith)) (max_le le_rfl (by linarith)))
      (le_max_of_le_right (le_max_left _ _))).symm
  · rw [max_eq_left hba, max_eq_right hcd]
    exact (le_antisymm (max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) le_rfl))
      (le_max_of_le_right (le_max_right _ _))).symm
  · rw [max_eq_left hba, max_eq_left hdc]
    exact (le_antisymm (max_le (max_le le_rfl (by linarith)) (max_le (by linarith) (by linarith)))
      (le_max_of_le_left (le_max_left _ _))).symm

private theorem min_add_min_four (a b c d : ℝ) :
    min a b + min c d = min (min (a + c) (b + d)) (min (a + d) (b + c)) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · rw [min_eq_left hab, min_eq_left hcd]
    exact (le_antisymm (min_le_of_left_le (min_le_left _ _))
      (le_min (le_min le_rfl (by linarith)) (le_min (by linarith) (by linarith)))).symm
  · rw [min_eq_left hab, min_eq_right hdc]
    exact (le_antisymm (min_le_of_right_le (min_le_left _ _))
      (le_min (le_min (by linarith) (by linarith)) (le_min le_rfl (by linarith)))).symm
  · rw [min_eq_right hba, min_eq_left hcd]
    exact (le_antisymm (min_le_of_right_le (min_le_right _ _))
      (le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) le_rfl))).symm
  · rw [min_eq_right hba, min_eq_right hdc]
    exact (le_antisymm (min_le_of_left_le (min_le_right _ _))
      (le_min (le_min (by linarith) le_rfl) (le_min (by linarith) (by linarith)))).symm

private theorem max_div_of_pos {a b d : ℝ} (hd : 0 < d) : max a b / d = max (a / d) (b / d) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hd.le)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hd.le)]

private theorem min_div_of_pos {a b d : ℝ} (hd : 0 < d) : min a b / d = min (a / d) (b / d) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hd.le)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hd.le)]

section Admissible

variable (μ : Prob Individual)

/-- The most the swap can move back from helped among the naturally treated. -/
noncomputable def treatedLow : ℝ := -min (μ.1 (true, .helped)) (μ.1 (true, .hurt))

/-- The most the swap can move to helped among the naturally treated. -/
noncomputable def treatedHigh : ℝ := min (μ.1 (true, .always)) (μ.1 (true, .never))

/-- The most the swap can move back from helped among the naturally untreated. -/
noncomputable def untreatedLow : ℝ := -min (μ.1 (false, .helped)) (μ.1 (false, .hurt))

/-- The most the swap can move to helped among the naturally untreated. -/
noncomputable def untreatedHigh : ℝ := min (μ.1 (false, .always)) (μ.1 (false, .never))

theorem treatedLow_le_zero : treatedLow μ ≤ 0 :=
  neg_nonpos.mpr (le_min (μ.2.1 _) (μ.2.1 _))

theorem zero_le_treatedHigh : 0 ≤ treatedHigh μ := le_min (μ.2.1 _) (μ.2.1 _)

theorem untreatedLow_le_zero : untreatedLow μ ≤ 0 :=
  neg_nonpos.mpr (le_min (μ.2.1 _) (μ.2.1 _))

theorem zero_le_untreatedHigh : 0 ≤ untreatedHigh μ := le_min (μ.2.1 _) (μ.2.1 _)

/-- **A swap within the admissible amounts keeps every weight nonnegative.** -/
theorem swap_valid {treated untreated : ℝ}
    (treatedRange : treatedLow μ ≤ treated ∧ treated ≤ treatedHigh μ)
    (untreatedRange : untreatedLow μ ≤ untreated ∧ untreated ≤ untreatedHigh μ) :
    ∀ individual, 0 ≤ swapWeight μ treated untreated individual := by
  obtain ⟨tl, th⟩ := treatedRange
  obtain ⟨ul, uh⟩ := untreatedRange
  unfold treatedLow treatedHigh untreatedLow untreatedHigh at *
  have := min_le_left (μ.1 (true, .helped)) (μ.1 (true, .hurt))
  have := min_le_right (μ.1 (true, .helped)) (μ.1 (true, .hurt))
  have := min_le_left (μ.1 (true, .always)) (μ.1 (true, .never))
  have := min_le_right (μ.1 (true, .always)) (μ.1 (true, .never))
  have := min_le_left (μ.1 (false, .helped)) (μ.1 (false, .hurt))
  have := min_le_right (μ.1 (false, .helped)) (μ.1 (false, .hurt))
  have := min_le_left (μ.1 (false, .always)) (μ.1 (false, .never))
  have := min_le_right (μ.1 (false, .always)) (μ.1 (false, .never))
  rintro ⟨natural, response⟩
  cases natural <;> cases response <;> simp only [swapWeight, swapAmount, swapSign] <;> linarith

private theorem helped_add_treatedLow :
    μ.1 (true, .helped) + treatedLow μ = max 0 ((data μ).effect - (data μ).experimented false) := by
  have h1 : (data μ).effect - (data μ).experimented false = μ.1 (true, .helped) - μ.1 (true, .hurt) := by
    simp only [Data.effect, data]
    linarith [observational_true_true μ, observational_false_true μ, experimental_false_eight μ]
  rw [h1, treatedLow]
  rcases le_total (μ.1 (true, .helped)) (μ.1 (true, .hurt)) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

private theorem helped_add_treatedHigh :
    μ.1 (true, .helped) + treatedHigh μ =
      min (observational μ true true) (1 - (data μ).experimented false - (data μ).observed false false) := by
  have h1 : 1 - (data μ).experimented false - (data μ).observed false false =
      μ.1 (true, .helped) + μ.1 (true, .never) := by
    simp only [data]
    linarith [experimental_false_eight μ, observational_false_false μ, total_eight μ]
  rw [h1, observational_true_true, treatedHigh, add_min]

private theorem helped_add_untreatedLow :
    μ.1 (false, .helped) + untreatedLow μ = max 0 ((data μ).experimented true - (data μ).effect) := by
  have h1 : (data μ).experimented true - (data μ).effect = μ.1 (false, .helped) - μ.1 (false, .hurt) := by
    simp only [Data.effect, data]
    linarith [observational_true_true μ, observational_false_true μ, experimental_true_eight μ]
  rw [h1, untreatedLow]
  rcases le_total (μ.1 (false, .helped)) (μ.1 (false, .hurt)) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

private theorem helped_add_untreatedHigh :
    μ.1 (false, .helped) + untreatedHigh μ =
      min (observational μ false false) ((data μ).experimented true - (data μ).observed true true) := by
  have h1 : (data μ).experimented true - (data μ).observed true true =
      μ.1 (false, .helped) + μ.1 (false, .always) := by
    simp only [data]
    linarith [experimental_true_eight μ, observational_true_true μ]
  rw [h1, observational_false_false, untreatedHigh, add_min, min_comm]
  ring_nf

/-- **The lower end of the PN interval** is PN after the least admissible treated swap. -/
theorem pnLower_eq (possible : 0 < observational μ true true) :
    (data μ).pnLower = (μ.1 (true, .helped) + treatedLow μ) / observational μ true true := by
  rw [helped_add_treatedLow, max_div_of_pos possible, zero_div]; rfl

/-- **The upper end of the PN interval** is PN after the greatest admissible treated swap. -/
theorem pnUpper_eq (possible : 0 < observational μ true true) :
    (data μ).pnUpper = (μ.1 (true, .helped) + treatedHigh μ) / observational μ true true := by
  rw [helped_add_treatedHigh, min_div_of_pos possible, div_self possible.ne']; rfl

/-- **The lower end of the PS interval** is PS after the least admissible untreated swap. -/
theorem psLower_eq (possible : 0 < observational μ false false) :
    (data μ).psLower = (μ.1 (false, .helped) + untreatedLow μ) / observational μ false false := by
  rw [helped_add_untreatedLow, max_div_of_pos possible, zero_div]; rfl

/-- **The upper end of the PS interval** is PS after the greatest admissible untreated swap. -/
theorem psUpper_eq (possible : 0 < observational μ false false) :
    (data μ).psUpper = (μ.1 (false, .helped) + untreatedHigh μ) / observational μ false false := by
  rw [helped_add_untreatedHigh, min_div_of_pos possible, div_self possible.ne']; rfl

/-- **The lower end of the combined PNS interval** is PNS after the least
admissible swap (the Minkowski lower sum of the treated and untreated intervals). -/
theorem pnsLower_eq : (data μ).pnsLower = pns μ + treatedLow μ + untreatedLow μ := by
  have sum_eq : pns μ + treatedLow μ + untreatedLow μ =
      (μ.1 (true, .helped) + treatedLow μ) + (μ.1 (false, .helped) + untreatedLow μ) := by
    linarith [pns_eight μ]
  rw [sum_eq, helped_add_treatedLow, helped_add_untreatedLow, max_add_max_four]
  simp only [Data.pnsLower, zero_add, add_zero]
  congr 1; congr 1; ring

/-- **The upper end of the combined PNS interval** is PNS after the greatest
admissible swap (the Minkowski upper sum of the treated and untreated intervals). -/
theorem pnsUpper_eq : (data μ).pnsUpper = pns μ + treatedHigh μ + untreatedHigh μ := by
  have sum_eq : pns μ + treatedHigh μ + untreatedHigh μ =
      (μ.1 (true, .helped) + treatedHigh μ) + (μ.1 (false, .helped) + untreatedHigh μ) := by
    linarith [pns_eight μ]
  rw [sum_eq, helped_add_treatedHigh, helped_add_untreatedHigh,
    min_comm (observational μ false false), min_add_min_four]
  have h1 : observational μ true true + ((data μ).experimented true - (data μ).observed true true) =
      (data μ).experimented true := by simp only [data]; ring
  have h2 : (1 - (data μ).experimented false - (data μ).observed false false) +
      observational μ false false = 1 - (data μ).experimented false := by simp only [data]; ring
  have h3 : (1 - (data μ).experimented false - (data μ).observed false false) +
      ((data μ).experimented true - (data μ).observed true true) =
      (data μ).experimented true - (data μ).experimented false +
        (data μ).observed true false + (data μ).observed false true := by
    simp only [data]
    linarith [observational_true_true μ, observational_true_false μ,
      observational_false_true μ, observational_false_false μ, total_eight μ]
  simp only [Data.pnsUpper, h1, h2, h3]
  rfl

end Admissible

/-! ## Tian–Pearl bounds and sharpness -/

section BoundsAndTightness

variable (μ : Prob Individual)

/-- **Tian–Pearl's bounds on PN** from observational and experimental data. -/
theorem pn_bounds (possible : 0 < observational μ true true) :
    (data μ).pnLower ≤ pn μ possible ∧ pn μ possible ≤ (data μ).pnUpper := by
  rw [pn_eq, pnLower_eq μ possible, pnUpper_eq μ possible]
  exact ⟨div_le_div_of_nonneg_right (by linarith [treatedLow_le_zero μ]) possible.le,
    div_le_div_of_nonneg_right (by linarith [zero_le_treatedHigh μ]) possible.le⟩

/-- **Tian–Pearl's bounds on PS** from observational and experimental data. -/
theorem ps_bounds (possible : 0 < observational μ false false) :
    (data μ).psLower ≤ ps μ possible ∧ ps μ possible ≤ (data μ).psUpper := by
  rw [ps_eq, psLower_eq μ possible, psUpper_eq μ possible]
  exact ⟨div_le_div_of_nonneg_right (by linarith [untreatedLow_le_zero μ]) possible.le,
    div_le_div_of_nonneg_right (by linarith [zero_le_untreatedHigh μ]) possible.le⟩

/-- **Tian–Pearl's combined bounds on PNS** from observational and experimental data. -/
theorem pns_combined_bounds : (data μ).pnsLower ≤ pns μ ∧ pns μ ≤ (data μ).pnsUpper := by
  rw [pnsLower_eq, pnsUpper_eq]
  exact ⟨by linarith [treatedLow_le_zero μ, untreatedLow_le_zero μ],
    by linarith [zero_le_treatedHigh μ, zero_le_untreatedHigh μ]⟩

/-- **The combined PNS bounds are sharp**: the PNS values of the populations with
the data of `μ` are exactly the combined interval, every value realised by a
swap of `μ`. -/
theorem pns_identifiedSet :
    {v | ∃ ν : Prob Individual, data ν = data μ ∧ pns ν = v} =
      Set.Icc (data μ).pnsLower (data μ).pnsUpper := by
  ext v
  refine ⟨fun ⟨ν, same, hv⟩ => hv ▸ same ▸ pns_combined_bounds ν, fun ⟨lower, upper⟩ => ?_⟩
  rw [pnsLower_eq] at lower; rw [pnsUpper_eq] at upper
  have tl := treatedLow_le_zero μ; have th := zero_le_treatedHigh μ
  have ul := untreatedLow_le_zero μ; have uh := zero_le_untreatedHigh μ
  set gap := v - pns μ
  set moved := max (treatedLow μ) (gap - untreatedHigh μ)
  have movedLe : moved ≤ gap - untreatedLow μ := max_le (by linarith) (by linarith)
  have movedGe : gap - untreatedHigh μ ≤ moved := le_max_right _ _
  have valid := swap_valid μ (treated := moved) (untreated := gap - moved)
    ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩ ⟨by linarith, by linarith⟩
  exact ⟨swap μ moved (gap - moved) valid, data_swap μ _ _ valid, by rw [pns_swap]; ring⟩

/-- **Both ends of the combined PNS interval are attained.** -/
theorem pns_bounds_attained :
    ∃ low high : Prob Individual,
      (data low = data μ ∧ pns low = (data μ).pnsLower) ∧
        (data high = data μ ∧ pns high = (data μ).pnsUpper) := by
  have vLow := swap_valid μ ⟨le_rfl, (treatedLow_le_zero μ).trans (zero_le_treatedHigh μ)⟩
    ⟨le_rfl, (untreatedLow_le_zero μ).trans (zero_le_untreatedHigh μ)⟩
  have vHigh := swap_valid μ ⟨(treatedLow_le_zero μ).trans (zero_le_treatedHigh μ), le_rfl⟩
    ⟨(untreatedLow_le_zero μ).trans (zero_le_untreatedHigh μ), le_rfl⟩
  exact ⟨swap μ (treatedLow μ) (untreatedLow μ) vLow, swap μ (treatedHigh μ) (untreatedHigh μ) vHigh,
    ⟨data_swap _ _ _ _, by rw [pns_swap, pnsLower_eq]⟩,
    ⟨data_swap _ _ _ _, by rw [pns_swap, pnsUpper_eq]⟩⟩

/-- **The PN bounds are sharp**: the PN values of the populations with the data
of `μ` are exactly Tian–Pearl's interval, every value realised by a swap of
`μ` among the naturally treated. -/
theorem pn_identifiedSet (possible : 0 < observational μ true true) :
    {v | ∃ (ν : Prob Individual) (possible' : 0 < observational ν true true),
        data ν = data μ ∧ pn ν possible' = v} =
      Set.Icc (data μ).pnLower (data μ).pnUpper := by
  ext v
  refine ⟨fun ⟨ν, p', same, hv⟩ => hv ▸ same ▸ pn_bounds ν p', fun ⟨lower, upper⟩ => ?_⟩
  rw [pnLower_eq μ possible, div_le_iff₀ possible] at lower
  rw [pnUpper_eq μ possible, le_div_iff₀ possible] at upper
  set moved := v * observational μ true true - μ.1 (true, .helped)
  have valid := swap_valid μ (treated := moved) (untreated := 0)
    ⟨by linarith, by linarith⟩ ⟨untreatedLow_le_zero μ, zero_le_untreatedHigh μ⟩
  have possible' : 0 < observational (swap μ moved 0 valid) true true := by
    rwa [observational_swap]
  refine ⟨swap μ moved 0 valid, possible', data_swap μ _ _ valid, ?_⟩
  rw [pn_swap]; field_simp; ring

/-- **The PS bounds are sharp**, every value realised by a swap of `μ` among
the naturally untreated. -/
theorem ps_identifiedSet (possible : 0 < observational μ false false) :
    {v | ∃ (ν : Prob Individual) (possible' : 0 < observational ν false false),
        data ν = data μ ∧ ps ν possible' = v} =
      Set.Icc (data μ).psLower (data μ).psUpper := by
  ext v
  refine ⟨fun ⟨ν, p', same, hv⟩ => hv ▸ same ▸ ps_bounds ν p', fun ⟨lower, upper⟩ => ?_⟩
  rw [psLower_eq μ possible, div_le_iff₀ possible] at lower
  rw [psUpper_eq μ possible, le_div_iff₀ possible] at upper
  set moved := v * observational μ false false - μ.1 (false, .helped)
  have valid := swap_valid μ (treated := 0) (untreated := moved)
    ⟨treatedLow_le_zero μ, zero_le_treatedHigh μ⟩ ⟨by linarith, by linarith⟩
  have possible' : 0 < observational (swap μ 0 moved valid) false false := by
    rwa [observational_swap]
  refine ⟨swap μ 0 moved valid, possible', data_swap μ _ _ valid, ?_⟩
  rw [ps_swap]; field_simp; ring

/-- **Both ends of the PN interval are attained.** -/
theorem pn_bounds_attained (possible : 0 < observational μ true true) :
    ∃ (low high : Prob Individual) (lowPossible : 0 < observational low true true)
      (highPossible : 0 < observational high true true),
      (data low = data μ ∧ pn low lowPossible = (data μ).pnLower) ∧
        (data high = data μ ∧ pn high highPossible = (data μ).pnUpper) := by
  have vLow := swap_valid μ ⟨le_rfl, (treatedLow_le_zero μ).trans (zero_le_treatedHigh μ)⟩
    ⟨untreatedLow_le_zero μ, zero_le_untreatedHigh μ⟩
  have vHigh := swap_valid μ ⟨(treatedLow_le_zero μ).trans (zero_le_treatedHigh μ), le_rfl⟩
    ⟨untreatedLow_le_zero μ, zero_le_untreatedHigh μ⟩
  exact ⟨swap μ (treatedLow μ) 0 vLow, swap μ (treatedHigh μ) 0 vHigh,
    by rwa [observational_swap], by rwa [observational_swap],
    ⟨data_swap _ _ _ _, by rw [pn_swap, pnLower_eq μ possible]⟩,
    ⟨data_swap _ _ _ _, by rw [pn_swap, pnUpper_eq μ possible]⟩⟩

/-- **Both ends of the PS interval are attained.** -/
theorem ps_bounds_attained (possible : 0 < observational μ false false) :
    ∃ (low high : Prob Individual) (lowPossible : 0 < observational low false false)
      (highPossible : 0 < observational high false false),
      (data low = data μ ∧ ps low lowPossible = (data μ).psLower) ∧
        (data high = data μ ∧ ps high highPossible = (data μ).psUpper) := by
  have vLow := swap_valid μ ⟨treatedLow_le_zero μ, zero_le_treatedHigh μ⟩
    ⟨le_rfl, (untreatedLow_le_zero μ).trans (zero_le_untreatedHigh μ)⟩
  have vHigh := swap_valid μ ⟨treatedLow_le_zero μ, zero_le_treatedHigh μ⟩
    ⟨(untreatedLow_le_zero μ).trans (zero_le_untreatedHigh μ), le_rfl⟩
  exact ⟨swap μ 0 (untreatedLow μ) vLow, swap μ 0 (untreatedHigh μ) vHigh,
    by rwa [observational_swap], by rwa [observational_swap],
    ⟨data_swap _ _ _ _, by rw [ps_swap, psLower_eq μ possible]⟩,
    ⟨data_swap _ _ _ _, by rw [ps_swap, psUpper_eq μ possible]⟩⟩

end BoundsAndTightness

/-! ## Monotonicity identifies PN and PS -/

section Monotone

variable (μ : Prob Individual)

theorem hurt_eq_zero_of_noHarm (noHarm : NoHarm μ) :
    μ.1 (true, .hurt) = 0 ∧ μ.1 (false, .hurt) = 0 := by
  have harm := harmProbability_eight μ
  rw [NoHarm] at noHarm
  exact ⟨by linarith [μ.2.1 (true, .hurt), μ.2.1 (false, .hurt)],
    by linarith [μ.2.1 (true, .hurt), μ.2.1 (false, .hurt)]⟩

/-- **Under monotonicity PN is identified**: `PN = (P(y) − P(y_0)) / P(x, y)`, the lower bound. -/
theorem pn_eq_of_noHarm (possible : 0 < observational μ true true) (noHarm : NoHarm μ) :
    pn μ possible = ((data μ).effect - (data μ).experimented false) / (data μ).observed true true := by
  rw [pn_eq]; simp only [Data.effect, data]
  obtain ⟨treatedHurt, untreatedHurt⟩ := hurt_eq_zero_of_noHarm μ noHarm
  rw [observational_true_true, observational_false_true, experimental_false_eight,
    treatedHurt, untreatedHurt]
  ring_nf

/-- **Under monotonicity PS is identified**: `PS = (P(y_1) − P(y)) / P(x', y')`, the lower bound. -/
theorem ps_eq_of_noHarm (possible : 0 < observational μ false false) (noHarm : NoHarm μ) :
    ps μ possible = ((data μ).experimented true - (data μ).effect) / (data μ).observed false false := by
  rw [ps_eq]; simp only [Data.effect, data]
  obtain ⟨_, untreatedHurt⟩ := hurt_eq_zero_of_noHarm μ noHarm
  rw [observational_true_true, observational_false_true, experimental_true_eight, untreatedHurt]
  ring_nf

theorem pn_identified_of_noHarm {ν : Prob Individual} (possible : 0 < observational μ true true)
    (possible' : 0 < observational ν true true) (noHarm : NoHarm μ) (noHarm' : NoHarm ν)
    (same : data μ = data ν) : pn μ possible = pn ν possible' := by
  rw [pn_eq_of_noHarm μ possible noHarm, pn_eq_of_noHarm ν possible' noHarm', same]

theorem ps_identified_of_noHarm {ν : Prob Individual} (possible : 0 < observational μ false false)
    (possible' : 0 < observational ν false false) (noHarm : NoHarm μ) (noHarm' : NoHarm ν)
    (same : data μ = data ν) : ps μ possible = ps ν possible' := by
  rw [ps_eq_of_noHarm μ possible noHarm, ps_eq_of_noHarm ν possible' noHarm', same]

end Monotone

/-! ## Exogeneity: observational data identify the experiments -/

section Exogeneity

variable (μ : Prob Individual)

/-- `P(X = x)`: the share taking treatment `x` when nobody intervenes. -/
noncomputable def share (treated : Bool) : ℝ :=
  observational μ treated true + observational μ treated false

/-- **Exogeneity**: the natural treatment is independent of the response type;
each weight is the share of its treatment group times the share of its response type. -/
def Exogenous : Prop :=
  ∀ (natural : Bool) (response : Response), μ.1 (natural, response) =
    (μ.1 (natural, .never) + μ.1 (natural, .helped) + μ.1 (natural, .hurt) +
      μ.1 (natural, .always)) * (μ.1 (false, response) + μ.1 (true, response))

/-- **Under exogeneity the observational cell is the share times the experimental marginal**:
`P(x, y) = P(x) · P(y_x)`. -/
theorem observational_eq_share_mul_of_exogenous (exogenous : Exogenous μ) (treated : Bool) :
    observational μ treated true = share μ treated * experimental μ treated := by
  unfold share
  cases treated
  · rw [observational_false_true, observational_false_false, experimental_false_eight]
    linear_combination exogenous false .hurt + exogenous false .always
  · rw [observational_true_true, observational_true_false, experimental_true_eight]
    linear_combination exogenous true .helped + exogenous true .always

/-- **Under exogeneity the experiments are identified by observation**: `P(y_x) = P(y | x)`. -/
theorem experimental_eq_of_exogenous (exogenous : Exogenous μ) (treated : Bool)
    (positive : 0 < share μ treated) :
    experimental μ treated = observational μ treated true / share μ treated := by
  rw [observational_eq_share_mul_of_exogenous μ exogenous, mul_div_cancel_left₀ _ positive.ne']

theorem share_add_share : share μ true + share μ false = 1 := by
  unfold share
  rw [observational_true_true, observational_true_false, observational_false_true,
    observational_false_false]
  linarith [total_eight μ]

/-- **Under exogeneity and monotonicity PN is the excess risk ratio**,
`PN = 1 − P(y | x') / P(y | x)`, identified by observational data alone. -/
theorem pn_eq_excessRiskRatio (possible : 0 < observational μ true true) (exogenous : Exogenous μ)
    (noHarm : NoHarm μ) (untreatedShare : 0 < share μ false) :
    pn μ possible = 1 - (observational μ false true / share μ false) /
      (observational μ true true / share μ true) := by
  have treatedShare : 0 < share μ true := by
    unfold share; rw [observational_true_false]; linarith [μ.2.1 (true, .never), μ.2.1 (true, .hurt)]
  have total := share_add_share μ
  rw [pn_eq_of_noHarm μ possible noHarm]; simp only [Data.effect, data]
  rw [experimental_eq_of_exogenous μ exogenous false untreatedShare]
  field_simp
  linear_combination observational μ false true * total

/-- **Under exogeneity and monotonicity PS is identified by observation**:
`PS = (P(y | x) − P(y | x')) / P(y' | x')`. -/
theorem ps_eq_of_exogenous (possible : 0 < observational μ false false) (exogenous : Exogenous μ)
    (noHarm : NoHarm μ) (treatedShare : 0 < share μ true) :
    ps μ possible = (observational μ true true / share μ true -
      observational μ false true / share μ false) /
        (observational μ false false / share μ false) := by
  have untreatedShare : 0 < share μ false := by
    unfold share; rw [observational_false_true]; linarith [μ.2.1 (false, .hurt), μ.2.1 (false, .always)]
  have total := share_add_share μ
  rw [ps_eq_of_noHarm μ possible noHarm]; simp only [Data.effect, data]
  rw [experimental_eq_of_exogenous μ exogenous true treatedShare]
  have shareFalse : share μ false = observational μ false true + observational μ false false := rfl
  field_simp
  rw [shareFalse] at total ⊢
  linear_combination -(observational μ true true) * total

end Exogeneity

/-! ## Controls -/

/-- The weights of the self-selected population. -/
noncomputable def selfSelectedWeight : Individual → ℝ
  | (true, .helped) => 1 / 2
  | (false, .hurt) => 1 / 2
  | _ => 0

/-- **Self-selection**: half take the treatment and are helped by it, half
decline it and are hurt by it. -/
noncomputable def selfSelected : Prob Individual :=
  ⟨selfSelectedWeight,
    fun ⟨natural, response⟩ => by
      cases natural <;> cases response <;> simp only [selfSelectedWeight] <;> norm_num,
    by rw [sum_individual]; simp only [selfSelectedWeight]; norm_num⟩

theorem selfSelected_apply (individual : Individual) :
    selfSelected.1 individual = selfSelectedWeight individual :=
  rfl

theorem observational_selfSelected_true_true : observational selfSelected true true = 1 / 2 := by
  rw [observational_true_true]; simp only [selfSelected_apply, selfSelectedWeight]; norm_num

/-- **Observational data identify what experiments cannot.** The experiments on
the self-selected population show `P(y_1) = P(y_0) = 1/2`, which leaves PNS
open on `[0, 1/2]`: the population half always and half never showing the
effect has the same experimental marginals and PNS `0`. Together with the
observational record, the combined bounds pin PNS to `1/2` and PN to `1`. -/
theorem selfSelection_control :
    experimental selfSelected true = 1 / 2 ∧ experimental selfSelected false = 1 / 2 ∧
      experimental weightedFixed true = 1 / 2 ∧ experimental weightedFixed false = 1 / 2 ∧
      pns weightedFixed = 0 ∧
      (data selfSelected).pnsLower = 1 / 2 ∧ (data selfSelected).pnsUpper = 1 / 2 ∧
      pns selfSelected = 1 / 2 ∧
      (data selfSelected).pnLower = 1 ∧
      pn selfSelected (by rw [observational_selfSelected_true_true]; norm_num) = 1 := by
  have e1 : experimental selfSelected true = 1 / 2 := by
    rw [experimental_true_eight]; simp only [selfSelected_apply, selfSelectedWeight]; norm_num
  have e0 : experimental selfSelected false = 1 / 2 := by
    rw [experimental_false_eight]; simp only [selfSelected_apply, selfSelectedWeight]; norm_num
  have tt := observational_selfSelected_true_true
  have tf : observational selfSelected true false = 0 := by
    rw [observational_true_false]; simp only [selfSelected_apply, selfSelectedWeight]; norm_num
  have ft : observational selfSelected false true = 1 / 2 := by
    rw [observational_false_true]; simp only [selfSelected_apply, selfSelectedWeight]; norm_num
  have ff : observational selfSelected false false = 0 := by
    rw [observational_false_false]; simp only [selfSelected_apply, selfSelectedWeight]; norm_num
  have value : pns selfSelected = 1 / 2 := by
    rw [pns_eight]; simp only [selfSelected_apply, selfSelectedWeight]; norm_num
  refine ⟨e1, e0, by rw [weightedFixed, experimental_untreated_true]; norm_num,
    by rw [weightedFixed, experimental_untreated_false]; norm_num,
    by rw [weightedFixed, pns_untreated],
    by simp only [Data.pnsLower, Data.effect, data, e1, e0, tt, ft]; norm_num,
    by simp only [Data.pnsUpper, data, e1, e0, tt, tf, ft, ff]; norm_num,
    value,
    by simp only [Data.pnLower, Data.effect, data, e0, tt, ft]; norm_num,
    by rw [pn_eq, tt]; simp only [selfSelected_apply, selfSelectedWeight]; norm_num⟩

/-- **Without exogeneity observation does not identify the experiments.** In
the self-selected population everyone who takes the treatment shows the
effect, `P(y | x) = 1`, while treating everyone shows it half the time,
`P(y_x) = 1/2`; so the population is not exogenous. -/
theorem confounding_control :
    observational selfSelected true true / share selfSelected true = 1 ∧
      experimental selfSelected true = 1 / 2 ∧ ¬ Exogenous selfSelected := by
  have shareVal : share selfSelected true = 1 / 2 := by
    unfold share; rw [observational_true_true, observational_true_false]
    simp only [selfSelected_apply, selfSelectedWeight]; norm_num
  have conditional : observational selfSelected true true / share selfSelected true = 1 := by
    rw [observational_selfSelected_true_true, shareVal]; norm_num
  have experiment : experimental selfSelected true = 1 / 2 := selfSelection_control.1
  refine ⟨conditional, experiment, fun exogenous => ?_⟩
  have same := experimental_eq_of_exogenous selfSelected exogenous true (by rw [shareVal]; norm_num)
  rw [conditional, experiment] at same; norm_num at same

/-- The uniform population over the eight individuals. -/
noncomputable def uniformPopulation : Prob Individual :=
  ⟨fun _ => 1 / 8, fun _ => by norm_num, by rw [sum_individual]; norm_num⟩

theorem uniformPopulation_apply (individual : Individual) :
    uniformPopulation.1 individual = 1 / 8 :=
  rfl

theorem uniform_swap_valid :
    ∀ individual, 0 ≤ swapWeight uniformPopulation (1 / 8) 0 individual := by
  rintro ⟨natural, response⟩
  cases natural <;> cases response <;>
    simp only [swapWeight, swapAmount, swapSign, uniformPopulation_apply] <;> norm_num

/-- **Weighted rung two does not identify PN.** The uniform population and its
swap moving `1/8` among the treated agree at weighted rung two, and their PN
are `1/2` and `1`. -/
theorem rungTwo_does_not_identify :
    WeightedAgree .intervention (swap uniformPopulation (1 / 8) 0 uniform_swap_valid)
        uniformPopulation ∧
      pn uniformPopulation (by rw [observational_true_true]; norm_num [uniformPopulation_apply]) =
        1 / 2 ∧
      pn (swap uniformPopulation (1 / 8) 0 uniform_swap_valid)
          (by rw [observational_swap, observational_true_true]; norm_num [uniformPopulation_apply]) =
        1 := by
  refine ⟨weightedAgree_swap _ _ _ _,
    by rw [pn_eq, observational_true_true]; simp only [uniformPopulation_apply]; norm_num,
    by rw [pn_swap, observational_true_true]; simp only [uniformPopulation_apply]; norm_num⟩

end Mettapedia.GSLT.Causality.ProbabilitiesOfCausation
