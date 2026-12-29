module

public import Mettapedia.ProbabilityTheory.BayesianInference.ExperimentDecision
public import Mettapedia.InformationTheory.KnowledgeQuantification.Entropic

/-!
# When a task reaches the capability under test

A benchmark can require an earlier success before a downstream skill
becomes observable. Here the probability of reaching that stage is
independent of the hidden type, the unreached report is silent about the
type, and a reached run uses the same experiment as a direct probe.
These are substantive assumptions. Selecting successful agents generally
changes the population and giving a hint can change the downstream task.

Even an examiner who sees whether the stage was reached retains just the
corresponding fraction of both the Shannon information and the optimal
gross decision value. A coarser score can lose still more.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Mettapedia.CognitiveArchitecture.BenchmarkAccess

open Mettapedia.InformationTheory
open Mettapedia.InformationTheory.KnowledgeQuantification
open Mettapedia.ProbabilityTheory.BayesianInference
open Mettapedia.MachineLearning.SearchGuidance.ProgramDiscovery.DecisionValueOfInformation

variable {Θ T A : Type*} [Fintype T]
variable (rate : Set.Icc (0 : ℝ) 1) (run : Θ → Prob T)

/-- Failure to reach the stage has its own visible report. -/
def gated (θ : Θ) : Prob (Option T) :=
  ⟨fun | none => 1 - rate.1 | some t => rate.1 * (run θ).1 t, by
    constructor
    · rintro (_ | t)
      · exact sub_nonneg.mpr rate.2.2
      · exact mul_nonneg rate.2.1 ((run θ).2.1 t)
    · rw [Fintype.sum_option]
      dsimp only
      rw [← Finset.mul_sum, (run θ).2.2]
      ring⟩

@[simp] theorem miss (θ : Θ) : (gated rate run θ).1 none = 1 - rate.1 := rfl
@[simp] theorem hit (θ : Θ) (t : T) : (gated rate run θ).1 (some t) =
    rate.1 * (run θ).1 t := rfl

variable [Fintype Θ] (prior : Prob Θ)

theorem gated_information :
    expectedInformationGain prior (gated rate run) =
      rate.1 * expectedInformationGain prior run := by
  have blank (θ : Θ) : (joint prior (gated rate run)).1 (θ, none) *
      Real.log (conditionalMass prior (gated rate run) none θ / prior.1 θ) = 0 := by
    rw [conditionalMass, observationLaw_apply, joint_apply, miss]
    have noInfo : evidence prior (fun s => (gated rate run s).1 none) = 1 - rate.1 := by
      simp only [evidence, miss, ← Finset.sum_mul, prior.2.2, one_mul]
    rw [noInfo]
    by_cases close : 1 - rate.1 = 0
    · simp [close]
    by_cases zero : prior.1 θ = 0
    · simp [zero]
    rw [mul_div_cancel_right₀ _ close, div_self zero, Real.log_one, mul_zero]
  unfold expectedInformationGain
  rw [Fintype.sum_option]
  simp only [blank, Finset.sum_const_zero, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  simp only [conditionalMass, joint_apply, observationLaw_apply, hit, evidence_scale]
  by_cases zero : rate.1 = 0
  · simp [zero]
  rw [mul_left_comm (prior.1 θ) rate.1, mul_div_mul_left _ _ zero, mul_assoc]

theorem ceiling : expectedInformationGain prior (gated rate run) ≤
    rate.1 * shannonEntropyFin Θ prior := by
  rw [gated_information]
  exact mul_le_mul_of_nonneg_left (expectedInformationGain_le_entropy_input prior run) rate.2.1

theorem fair_bit :
    expectedInformationGain binaryUniform (gated rate Prob.dirac) = rate.1 * Real.log 2 := by
  rw [gated_information, reveal_information_eq_log_two]

variable (loss : Θ → A → ℝ)

theorem gated_risk (p : Option T → A) :
    signalRisk (decisionExperiment prior (gated rate run) loss) p =
      (1 - rate.1) * staticRisk (decisionExperiment prior run loss) (p none) +
      rate.1 * signalRisk (decisionExperiment prior run loss) (p ∘ some) := by
  rw [staticRisk_eq_prior_risk]
  simp only [signalRisk, decisionExperiment, joint_apply, Fintype.sum_option, hit, miss,
    Function.comp_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun t _ => by ring

/-- On an unreached stage use a prior optimum. Otherwise keep the
downstream policy. This also covers rates zero and one. -/
theorem optimal_policy (a : A) (p : T → A)
    (base : ∀ b, staticRisk (decisionExperiment prior run loss) a ≤
      staticRisk (decisionExperiment prior run loss) b)
    (best : IsRiskMinimizing (decisionExperiment prior run loss) p) :
    IsRiskMinimizing (decisionExperiment prior (gated rate run) loss)
      (fun r => r.elim a p) := by
  intro q
  rw [gated_risk, gated_risk]
  exact add_le_add (mul_le_mul_of_nonneg_left (base _) (sub_nonneg.mpr rate.2.2))
    (mul_le_mul_of_nonneg_left (best _) rate.2.1)

theorem gated_value (a : A) (p : T → A) :
    grossDecisionValue (decisionExperiment prior (gated rate run) loss) a (fun r => r.elim a p) =
      rate.1 * grossDecisionValue (decisionExperiment prior run loss) a p := by
  unfold grossDecisionValue
  rw [gated_risk, staticRisk_eq_prior_risk, staticRisk_eq_prior_risk, staticRisk_eq_prior_risk]
  change _ - ((1 - rate.1) * (∑ θ, prior.1 θ * loss θ a) +
    rate.1 * signalRisk (decisionExperiment prior run loss) p) = _
  ring

end Mettapedia.CognitiveArchitecture.BenchmarkAccess
