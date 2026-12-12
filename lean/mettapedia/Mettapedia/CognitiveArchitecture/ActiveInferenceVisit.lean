module

public import Mettapedia.CognitiveArchitecture.ActiveInferenceActuation
public import Mettapedia.ProbabilityTheory.BayesianInference.Controls

/-! # Expected-free-energy control of a physical appointment

A controller prefers the booking outcome to deferral with odds three to
one. Its sensor reads currently advertised grant issues. A booked visit
holds that specific grant and consumes one slot. Planning can precede
withdrawal and renewal. The old decision still scores well in its original
snapshot, yet only a newly prepared decision can use the renewed grant.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.ActiveInferenceVisit
open ActiveInferenceChoice TransformActuation
open Mettapedia.InformationTheory Mettapedia.ProbabilityTheory.BayesianInference
open Mettapedia.ProbabilityTheory.BayesianInference.Controls
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep NamesOnTheStep.IssuingControls
noncomputable section

inductive Act where | book (issue : ℕ) | defer deriving DecidableEq, Repr

def prediction : Act → Fin 2
  | .book _ => 0
  | .defer => 1

def forecast (b : Prob (Fin 2)) (a : Act) : Forecast (Fin 2) (Fin 2) where
  prior := b
  sensor := fun _ => Prob.dirac (prediction a)
  preferred := b
  preferredSensor := fun _ => shiftedPrior
  support := by
    intro s o positive
    have priorPos := joint_pos_prior_pos b (fun _ => Prob.dirac (prediction a)) s o positive
    rw [joint_apply]
    apply mul_pos priorPos
    fin_cases o <;> norm_num [shiftedPrior,binaryPrior]

def body : Body (Fin 2) (Fin 2) (Finset ℕ) Act Expr Occ where
  read := Visit.grantIssues
  menu := fun _ grants => (grants.sort (· ≤ ·)).map Act.book ++ [.defer]
  forecast := fun b _ => forecast b
  prepare := fun _ a => match a with
    | .book issue => Visit.book issue
    | .defer => Visit.deferBooking
  observeResult := Visit.readReceipt

def installed : Set (RuleInstance Expr) := {Visit.visit,Visit.deferRule}

theorem scores (issue : ℕ) :
    (forecast concentratedZero (.book issue)).score = -Real.log (3/4) ∧
    (forecast concentratedZero .defer).score = -Real.log (1/4) := by
  constructor <;> norm_num [Forecast.score,forecast,expectedFreeEnergy,joint_apply,
    Fin.sum_univ_two,concentratedZero,binaryPrior,shiftedPrior,Prob.dirac_apply,prediction]

theorem prefers_booking (issue : ℕ) :
    (forecast concentratedZero (.book issue)).score < (forecast concentratedZero .defer).score := by
  rw [(scores issue).1,(scores issue).2]
  exact neg_lt_neg (Real.log_lt_log (by norm_num) (by norm_num))

theorem selects_advertised (issue : ℕ) :
    body.choose concentratedZero {issue} = some (.book issue) := by
  have menu : body.menu concentratedZero {issue} = [.book issue,.defer] := by simp [body]
  obtain ⟨a,choice⟩ := body.choice_exists (by rw [menu]; simp)
  have ⟨member,minimal⟩ := body.chosen_minimum choice
  rw [menu] at member minimal
  rcases List.mem_cons.mp member with rfl | other
  · exact choice
  · obtain rfl := List.mem_singleton.mp other
    exact (not_le_of_gt (prefers_booking issue) (minimal _ List.mem_cons_self)).elim

theorem suspended_booking_after_renewal :
    ¬ ∃ last post, body.Turn ground Prod.fst installed concentratedZero Visit.before (.book 0) Visit.renewed last post := by
  rintro ⟨last,post,turn⟩
  exact Visit.stale_after_renewal installed _ concentratedZero ⟨last,turn.1⟩

theorem resensed_booking_fires :
    ∃ last post, body.Turn ground Prod.fst installed concentratedZero Visit.renewed (.book 1) Visit.renewed last post ∧
      Visit.readReceipt last = 0 := by
  have selected : body.choose concentratedZero (body.read Visit.renewed) = some (.book 1) := by
    change body.choose _ (Visit.grantIssues _) = _
    rw [Visit.grant_sensor.2.2]
    exact selects_advertised 1
  obtain ⟨last,step,sensed⟩ := Visit.fresh_booking_reports (m := concentratedZero) installed (by simp [installed])
    (fun b command => body.choose b (body.read Visit.renewed) = some (.book 1) ∧ command = Visit.book 1) ⟨selected,rfl⟩
  exact ⟨last,_,⟨step,rfl⟩,sensed⟩

theorem no_grant_selects_deferral :
    body.choose concentratedZero (body.read Visit.cancelled) = some .defer := by
  have menu : body.menu concentratedZero (body.read Visit.cancelled) = [.defer] := by
    change ((Visit.grantIssues Visit.cancelled).sort (· ≤ ·)).map Act.book ++ [.defer] = _
    simp [Visit.grant_sensor.2.1]
  obtain ⟨a,choice⟩ := body.choice_exists (by rw [menu]; simp)
  have member := (body.chosen_minimum choice).1
  rw [menu,List.mem_singleton] at member
  exact member ▸ choice

theorem resensed_withdrawal_defers :
    ∃ last post, body.Turn ground Prod.fst installed concentratedZero Visit.cancelled .defer Visit.cancelled last post ∧
      Visit.readReceipt last = 1 := by
  obtain ⟨last,step,sensed,_⟩ := Visit.defer_still_works (m := concentratedZero) installed (by simp [installed])
    (fun b command => body.choose b (body.read Visit.cancelled) = some .defer ∧ command = Visit.deferBooking)
    ⟨no_grant_selects_deferral,rfl⟩
  exact ⟨last,_,⟨step,rfl⟩,sensed⟩

/-- Same effector and same proposals, but the result sensor's two wires
are exchanged. The model still predicts the original wiring. -/
def crossedSensor := { body with observeResult := fun c => if Visit.readReceipt c = 0 then 1 else 0 }

theorem world_commits_but_model_is_surprised :
    ∃ last, crossedSensor.Turn ground Prod.fst installed concentratedZero Visit.renewed
      (.book 1) Visit.renewed last none ∧ Visit.readReceipt last = 0 := by
  obtain ⟨last,_,turn,sensed⟩ := resensed_booking_fires
  refine ⟨last,⟨turn.1,?_⟩,sensed⟩
  apply (observe_none_iff ..).mpr
  change evidence concentratedZero (fun _ => (Prob.dirac (0 : Fin 2)).1 (if Visit.readReceipt last = 0 then 1 else 0)) = 0
  simp [sensed,evidence]

end
end Mettapedia.CognitiveArchitecture.ActiveInferenceVisit
