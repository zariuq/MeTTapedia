module

public import Mettapedia.Algorithms.FiniteBayesObservation
public import Mettapedia.GSLT.Dynamics.CalibrationQuestions
public import Mettapedia.GSLT.Scope.AdaptiveReuse

/-!
# Posterior predictions without resolving the trial name

One trial and two competing sampling mechanisms are fixed before
asking which calibration fields suffice. Comparing conditional
posteriors for all alignments is not marginalizing over an unstated
distribution of alignments.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.TrialPrediction

open Mettapedia.Algorithms.FiniteBayes
open Mettapedia.Algorithms.FiniteBayesReduction
open Mettapedia.Logic.WorldModel.TrialCorrespondence
open Mettapedia.GSLT.Scope.AdaptiveReuse
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open Mettapedia.GSLT.Dynamics.ResumptionAlgebra (pure)

variable {A B P V S : Type*} [Fintype S]

/-- For an accepted observation model, identify the competitors
which actually need separating. Proportional evidence need not be
literally the same table. -/
theorem probes_for_posterior (left : A → P → V) (right : B → P → V)
    (fields : Set P) (consistent : (feasible left right fields).Nonempty)
    (x : A) (prior : S → ℚ) (like : B → S → ℚ) (out : B → S → ℚ)
    (accepted : ∀ y, update prior (like y) = some (out y)) (target : B) :
    (∀ e ∈ feasible left right fields, out (e x) = out target) ↔
      ∀ y, ¬ ProportionalOn prior (like y) (like target) →
        ∃ p ∈ fields, left x p ≠ right y p := by
  rw [probes_iff left right fields consistent]
  apply forall_congr'
  intro y
  rw [ne_eq,accepted_iff_proportional _ _ _ _ _ (accepted y) (accepted target)]

/-- Use the same two-request client under early and late selection.
The payoff is the indicator of the recorded pair. -/
def probes (x y : Bool) : Client Bool ℚ :=
  perform 1 fun a => perform 1 fun b => pure (if x = a ∧ y = b then 1 else 0)

def likelihood (x y : Bool) : Fin 2 → ℚ :=
  twoMass (need {false,true} (fun _ => 1/2) (probes x y))
    (name {false,true} (fun _ => 1/2) (probes x y))

theorem sampling (x y : Bool) :
    likelihood x y = twoMass (if x = y then 1/2 else 0) (1/4) := by
  unfold likelihood
  congr 1 <;> cases x <;> cases y <;> decide +kernel

def fair : Fin 2 → ℚ := twoMass (1/2) (1/2)

def mass (x y : Bool) : Fin 2 → ℚ :=
  if x = y then twoMass (2/3) (1/3) else twoMass 0 1

theorem revised (x y : Bool) :
    update fair (likelihood x y) = some (mass x y) := by
  have prior := twoMass_distribution (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [sampling,mass]
  split
  · exact update_twoMass _ _ _ _ prior (by norm_num) (by norm_num) (by norm_num)
      _ _ (by norm_num) (by norm_num)
  · exact update_twoMass _ _ _ _ prior (by norm_num) (by norm_num) (by norm_num)
      _ _ (by norm_num) (by norm_num)

open CalibrationQuestions.Experiment

theorem batch_suffices :
    (∀ e ∈ feasible west east {Channel.batch},
      update fair (likelihood false (prediction (e (false,false)))) =
        some (twoMass (2/3) (1/3))) ∧
    ¬ ∃ partner, ∀ e ∈ feasible west east {Channel.batch}, e (false,false) = partner := by
  constructor
  · intro e ok
    rw [revised,calibrated.1 e ok]
    rfl
  · rintro ⟨y,fixed⟩
    obtain ⟨_,⟨a,m,ha⟩,⟨b,n,hb⟩⟩ := calibrated
    exact Bool.false_ne_true (congrArg Prod.snd
      (hb.symm.trans ((fixed b n).trans ((fixed a m).symm.trans ha))))

end Mettapedia.GSLT.Dynamics.TrialPrediction
