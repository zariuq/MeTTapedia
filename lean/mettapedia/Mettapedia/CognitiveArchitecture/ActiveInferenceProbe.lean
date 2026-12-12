module

public import Mettapedia.CognitiveArchitecture.ActiveInferenceChoice
public import Mettapedia.ProbabilityTheory.BayesianInference.Controls

/-! # The epistemic term can change the control decision

Two experiments have the same fair observation marginal and the same
preferred marginal. The revealing experiment copies the latent bit. The
blind experiment emits an independent fair bit. With matched predictive
and preferred conditionals their EFE difference is one bit (log 2 nats).
An explicit observation cost can reverse their order.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.ActiveInferenceProbe
open ActiveInferenceChoice Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.BayesianInference
open Mettapedia.ProbabilityTheory.BayesianInference.Controls
noncomputable section

def matched (channel : Fin 2 → Prob (Fin 2)) : Forecast (Fin 2) (Fin 2) :=
  ⟨fair,channel,fair,channel,fun _ _ => id⟩

def revealing := matched Prob.dirac
def blind := matched (fun _ => fair)

theorem marginals_agree :
    observationLaw revealing.prior revealing.sensor = fair ∧ observationLaw blind.prior blind.sensor = fair := by
  constructor <;> apply Subtype.ext <;> funext o <;> fin_cases o <;>
    norm_num [revealing,blind,matched,observationLaw,Prob.bind,fair,binaryPrior,Fin.sum_univ_two,Prob.dirac_apply]

theorem scores : revealing.score = 0 ∧ blind.score = Real.log 2 := by
  have two : Real.log 4 = Real.log 2 + Real.log 2 := by
    convert Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0) using 1; norm_num
  constructor <;>
    norm_num [Forecast.score,expectedFreeEnergy,revealing,blind,matched,Fin.sum_univ_two,joint_apply,
      fair,binaryPrior,Prob.dirac_apply,Real.log_div,two]; ring

theorem cost_boundary (cost : ℝ) : revealing.score + cost < blind.score ↔ cost < Real.log 2 := by
  rw [scores.1,scores.2,zero_add]

theorem revealing_posterior (o : Fin 2) : observe fair revealing.sensor o = some (Prob.dirac o) := by
  have possible : 0 < evidence fair (fun s => (revealing.sensor s).1 o) := by
    fin_cases o <;> norm_num [revealing,matched,evidence,fair,binaryPrior,Fin.sum_univ_two,Prob.dirac_apply]
  simp only [observe,dite_eq_left possible,Option.some.injEq]
  apply Subtype.ext
  funext s
  fin_cases o <;> fin_cases s <;>
    norm_num [posterior_apply,revealing,matched,evidence,fair,binaryPrior,Fin.sum_univ_two,Prob.dirac_apply]

theorem blind_posterior (o : Fin 2) : observe fair blind.sensor o = some fair := by
  have possible : 0 < evidence fair (fun s => (blind.sensor s).1 o) := by
    fin_cases o <;> norm_num [blind,matched,evidence,fair,binaryPrior,Fin.sum_univ_two]
  simp only [observe,dite_eq_left possible,Option.some.injEq]
  apply Subtype.ext
  funext s
  fin_cases o <;> fin_cases s <;>
    norm_num [posterior_apply,blind,matched,evidence,fair,binaryPrior,Fin.sum_univ_two]

/-- Two available actions predict the preferred outcome when their chosen
bit matches the latent bit. The model issues this forecast from the current
posterior, so the same menu can lead to different actions after sensing. -/
def guess (belief : Prob (Fin 2)) (act : Fin 2) : Forecast (Fin 2) (Fin 2) where
  prior := belief
  sensor := fun s => Prob.dirac (if s = act then 0 else 1)
  preferred := belief
  preferredSensor := fun _ => shiftedPrior
  support := by
    intro s o positive
    have pos := joint_pos_prior_pos belief (fun s => Prob.dirac (if s = act then 0 else 1)) s o positive
    rw [joint_apply]
    apply mul_pos pos
    fin_cases o <;> norm_num [shiftedPrior,binaryPrior]

theorem guess_score (state act : Fin 2) :
    (guess (Prob.dirac state) act).score = -Real.log (if state = act then 3/4 else 1/4) := by
  fin_cases state <;> fin_cases act <;>
    norm_num [Forecast.score,guess,expectedFreeEnergy,joint_apply,Prob.dirac_apply,
      shiftedPrior,binaryPrior,Fin.sum_univ_two]

theorem decision_after_revealing (o : Fin 2) (belief : Prob (Fin 2)) (read : observe fair revealing.sensor o = some belief) :
    (minimize (guess belief) 0 [1]).val = o := by
  rw [revealing_posterior] at read
  obtain rfl : Prob.dirac o = belief := Option.some.inj read
  have member : o ∈ ([0,1] : List (Fin 2)) := by fin_cases o <;> decide
  have optimal := minimizes (guess (Prob.dirac o)) 0 [1] o member
  by_contra differs
  rw [guess_score,guess_score] at optimal
  have reverse := Ne.symm differs
  simp only [↓reduceIte,ite_eq_right reverse] at optimal
  exact (not_le_of_gt (neg_lt_neg (Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 3 / 4)))) optimal

end
end Mettapedia.CognitiveArchitecture.ActiveInferenceProbe
