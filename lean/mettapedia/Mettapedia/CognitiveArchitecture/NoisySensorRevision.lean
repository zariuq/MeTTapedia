module

public import Mettapedia.CognitiveArchitecture.SensorModelRepair
public import Mettapedia.CognitiveArchitecture.ActiveInferenceVisit

/-! # Replaying trusted observations after a sensor surprise

The two candidate wirings are straight and crossed. Each misreports one
trial in four. The wire is stable across trials, and each reading is
conditionally independent given the calibration stimulus and the wire.
Equal initial odds are explicit. A repair revises those odds without
rewinding the physical firing or issuing a replacement grant.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.NoisySensorRevision
open Mettapedia.InformationTheory Mettapedia.ProbabilityTheory.BayesianInference
open Mettapedia.ProbabilityTheory.BayesianInference.Controls SensorModelRepair
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep.IssuingControls
noncomputable section

def models (wire input : Fin 2) : Prob (Fin 2) :=
  if input = wire then shiftedPrior else binaryPrior (1/4) (by norm_num) (by norm_num)

private theorem full_support (wire input reading : Fin 2) : 0 < (models wire input).1 reading := by
  fin_cases wire <;> fin_cases input <;> fin_cases reading <;> norm_num [models,shiftedPrior,binaryPrior]

theorem always_repairs (log : List (Fin 2 × Fin 2)) : ∃ post, replay models fair log = some post := by
  apply (replay_possible_iff ..).mpr
  exact ⟨0,by norm_num [fair,binaryPrior],fun io _ => full_support ..⟩

def vote (trial : Fin 2 × Fin 2) : ℝ := if trial.1 = trial.2 then 1/3 else 3

private theorem ratio (log : List (Fin 2 × Fin 2)) :
    likelihood models log 1 = likelihood models log 0 * (log.map vote).prod := by
  induction log with
  | nil => simp [likelihood]
  | cons trial rest ih =>
    have one : (models 1 trial.1).1 trial.2 = (models 0 trial.1).1 trial.2 * vote trial := by
      obtain ⟨i,o⟩ := trial
      fin_cases i <;> fin_cases o <;> norm_num [models,shiftedPrior,binaryPrior,vote]
    change (models 1 trial.1).1 trial.2 * likelihood models rest 1 =
      ((models 0 trial.1).1 trial.2 * likelihood models rest 0) * (vote trial * (rest.map vote).prod)
    rw [one,ih]; ring

/-- All recorded trials vote, including the ones before the rejected model
was replaced. Negative and positive evidence can cancel. -/
theorem crossed_odds {log : List (Fin 2 × Fin 2)} {post : Prob (Fin 2)}
    (rebuilt : replay models fair log = some post) : post.1 1 / post.1 0 = (log.map vote).prod := by
  have priorPos : 0 < fair.1 0 := by norm_num [fair,binaryPrior]
  have support := fun (io : Fin 2 × Fin 2) (_ : io ∈ log) => full_support 0 io.1 io.2
  have nonzero := (likelihood_pos_iff models log 0).mpr support
  rw [posterior_odds rebuilt 1 0 ((posterior_support rebuilt 0).mpr ⟨priorPos,support⟩),ratio]
  have eq : fair.1 1 = fair.1 0 := by norm_num [fair,binaryPrior]
  rw [eq]
  field_simp [priorPos.ne',nonzero.ne']

/-- Both candidate wirings still have positive mass after every finite
calibration, even if all the readings favor the same one. -/
theorem finite_uncertainty {log : List (Fin 2 × Fin 2)} {post : Prob (Fin 2)}
    (rebuilt : replay models fair log = some post) (wire : Fin 2) : 0 < post.1 wire := by
  apply (posterior_support rebuilt wire).mpr
  exact ⟨by fin_cases wire <;> norm_num [fair,binaryPrior],fun _ _ => full_support ..⟩

theorem repeated_conflict {n : Nat} {post : Prob (Fin 2)}
    (rebuilt : replay models fair (List.replicate n (0,1)) = some post) :
    post.1 1 / post.1 0 = 3 ^ n := by
  rw [crossed_odds rebuilt]
  simp [vote]

theorem two_conflicts {post : Prob (Fin 2)} (h : replay models fair [(0,1),(1,0)] = some post) :
    post.1 1 = 9/10 := by
  have odds := crossed_odds h
  norm_num [vote] at odds
  have pos := (posterior_support h 0).mpr ⟨by norm_num [fair,binaryPrior],fun _ _ => full_support ..⟩
  have eq := (div_eq_iff pos.ne').mp odds
  have total := post.2.2
  rw [Fin.sum_univ_two] at total
  linarith

theorem earlier_confirmation_counts {post : Prob (Fin 2)} (h : replay models fair [(0,0),(0,1)] = some post) :
    post.1 1 = 1/2 := by
  have odds := crossed_odds h
  norm_num [vote] at odds
  have pos := (posterior_support h 0).mpr ⟨by norm_num [fair,binaryPrior],fun _ _ => full_support ..⟩
  have eq := (div_eq_iff pos.ne').mp odds
  have total := post.2.2
  rw [Fin.sum_univ_two] at total
  linarith

/-- Zero prior mass stays zero even if many observations favor that wire. -/
theorem zero_prior_stays_zero {log : List (Fin 2 × Fin 2)} {post : Prob (Fin 2)}
    (rebuilt : replay models concentratedZero log = some post) : post.1 1 = 0 := by
  have cannot : ¬ 0 < post.1 1 := fun h =>
    (by norm_num [concentratedZero,binaryPrior] : ¬ 0 < concentratedZero.1 1) ((posterior_support rebuilt 1).mp h).1
  exact le_antisymm (le_of_not_gt cannot) (post.2.1 1)

/-- A passive lamp flashes independently of the wiring. An active pulse
drives the input low and reads the resulting output. -/
inductive Calibration where | watch | pulse deriving DecidableEq

def lamp (wire : Fin 2) : Calibration → Prob (Fin 2)
  | .watch => fair
  | .pulse => models wire 0

def watching (readings : List (Fin 2)) : List (Calibration × Fin 2) :=
  readings.map (fun b => (.watch,b))

private theorem lamp_support (wire : Fin 2) (io : Calibration × Fin 2) : 0 < (lamp wire io.1).1 io.2 := by
  obtain ⟨i,o⟩ := io
  cases i with
  | watch => fin_cases o <;> norm_num [lamp,fair,binaryPrior]
  | pulse => exact full_support ..

/-- Every length of passive history leaves the two hypotheses tied.
A single actual pulse breaks that tie in the direction its reading supports. -/
theorem passive_then_pulse (ys : List (Fin 2)) (reading : Fin 2) :
    ∃ before after, replay lamp fair (watching ys) = some before ∧
      replay lamp fair (watching ys ++ [(.pulse,reading)]) = some after ∧
      before.1 1 / before.1 0 = 1 ∧ after.1 1 / after.1 0 = vote (0,reading) := by
  have possible (log : List (Calibration × Fin 2)) : ∃ p, replay lamp fair log = some p :=
    (replay_possible_iff ..).mpr ⟨0,by norm_num [fair,binaryPrior],fun io _ => lamp_support 0 io⟩
  obtain ⟨b,hb⟩ := possible (watching ys)
  obtain ⟨a,ha⟩ := possible (watching ys ++ [(.pulse,reading)])
  have matchLamp : ∀ io ∈ watching ys, (lamp 1 io.1).1 io.2 = (lamp 0 io.1).1 io.2 := by
    intro io h
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp h
    rfl
  have pos0 : 0 < fair.1 0 := by norm_num [fair,binaryPrior]
  have pb := (posterior_support hb 0).mpr ⟨pos0,fun io _ => lamp_support 0 io⟩
  have pa := (posterior_support ha 0).mpr ⟨pos0,fun io _ => lamp_support 0 io⟩
  refine ⟨b,a,hb,ha,?_,?_⟩
  · rw [indistinguishable_odds hb 1 0 pb matchLamp]
    norm_num [fair,binaryPrior]
  · have same : likelihood lamp (watching ys) 1 = likelihood lamp (watching ys) 0 :=
      congrArg List.prod (List.map_congr_left matchLamp)
    have positive := (likelihood_pos_iff lamp (watching ys) 0).mpr (fun io _ => lamp_support 0 io)
    have last (wire : Fin 2) : likelihood lamp (watching ys ++ [(.pulse,reading)]) wire =
        likelihood lamp (watching ys) wire * (models wire 0).1 reading := by simp [likelihood,lamp]
    rw [posterior_odds ha 1 0 pa,last,last,same]
    fin_cases reading <;> norm_num [fair,binaryPrior,models,shiftedPrior,vote] <;> field_simp [positive.ne']

open ActiveInferenceVisit TransformActuation
/-- The sensor-repair trial uses the actual receipt and the actual sensor
reading of the committed turn. No second booking is performed in the repair. -/
theorem repair_committed_turn :
    ∃ last post, crossedSensor.Turn ground Prod.fst installed concentratedZero Visit.renewed
      (.book 1) Visit.renewed last none ∧
      replay models fair [(Visit.readReceipt last,crossedSensor.observeResult last)] = some post ∧
      post.1 1 / post.1 0 = 3 := by
  obtain ⟨last,turn,receipt⟩ := world_commits_but_model_is_surprised
  obtain ⟨post,updated⟩ := always_repairs [(Visit.readReceipt last,crossedSensor.observeResult last)]
  refine ⟨last,post,turn,updated,?_⟩
  rw [crossed_odds updated]
  norm_num [vote,crossedSensor,receipt]

end
end Mettapedia.CognitiveArchitecture.NoisySensorRevision
