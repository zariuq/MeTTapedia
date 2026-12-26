module

public import Mettapedia.CognitiveArchitecture.IntentAndImpact
public import Mettapedia.MachineLearning.SearchGuidance.ProgramDiscovery.DecisionValueOfInformation

/-!
# When it matters to learn

A decision maker can ignore an observation. Strict improvement over the
best constant choice requires the absence of a common minimizer across
the possible observations. The observation can be useful for other
purposes even when this particular problem has zero decision value.

In a separate model, each action induces its own law of consequences.
The accuracy term needed for a decision is the range of the errors in
predicted impacts, which can vanish even when forecasting the state is
impossible. The impact scale and the admissible alternatives are inputs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Mettapedia.CognitiveArchitecture.InformationAndChoice
open Mettapedia.MachineLearning.SearchGuidance.ProgramDiscovery.DecisionValueOfInformation

section Information
variable {State Signal Choice : Type*} [Fintype State] [Fintype Signal]

/-- Jointly weighted loss in a signal cell. There is no division by the
signal probability. Impossible observations automatically tie all choices. -/
def cell (d : DecisionExperiment State Signal Choice) (s : Signal) (a : Choice) :=
  ∑ w, d.jointWeight w s * d.loss w a

theorem signal_cells (d : DecisionExperiment State Signal Choice) (p : Signal → Choice) :
    signalRisk d p = ∑ s, cell d s (p s) := Finset.sum_comm

/-- A policy has minimal risk iff each of its decisions is optimal in
its own observation cell. Choices in one cell do not constrain another. -/
theorem optimal_iff_cells (d : DecisionExperiment State Signal Choice) (p : Signal → Choice) :
    IsRiskMinimizing d p ↔ ∀ s a, cell d s (p s) ≤ cell d s a := by
  classical
  constructor
  · intro h s a
    let q := Function.update p s a
    have le := h q
    rw [signal_cells, signal_cells] at le
    have eq (t : Signal) :
        cell d t (q t) - cell d t (p t) =
          if t = s then cell d s a - cell d s (p s) else 0 := by
      by_cases ht : t = s <;> simp [q, ht]
    have nonneg := sub_nonneg.mpr le
    rw [← Finset.sum_sub_distrib] at nonneg
    simpa only [eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_nonneg] using nonneg
  · intro h q
    rw [signal_cells, signal_cells]
    exact Finset.sum_le_sum fun s _ => h s (q s)

/-- Information has zero gross value against a fixed choice exactly
when no signal changes the optimality of that choice. -/
theorem no_gain_iff (d : DecisionExperiment State Signal Choice)
    (b : Choice) (p : Signal → Choice) (best : IsRiskMinimizing d p) :
    grossDecisionValue d b p = 0 ↔ ∀ s a, cell d s b ≤ cell d s a := by
  rw [← optimal_iff_cells d (fun _ => b)]
  constructor
  · intro h q
    rw [signalRisk_constant]
    unfold grossDecisionValue at h
    exact (sub_eq_zero.mp h).le.trans (best q)
  · intro h
    have le := h p
    rw [signalRisk_constant] at le
    exact sub_eq_zero.mpr (le.antisymm (optimalSignalRisk_le_staticRisk d p best b))

/-- The strict value criterion. No uniqueness of optima or positive
minimum weight on the signal alphabet is needed. -/
theorem strictly_useful_iff (d : DecisionExperiment State Signal Choice)
    (b : Choice) (bestFixed : ∀ a, staticRisk d b ≤ staticRisk d a)
    (p : Signal → Choice) (best : IsRiskMinimizing d p) :
    0 < grossDecisionValue d b p ↔
      ¬ ∃ a, ∀ s c, cell d s a ≤ cell d s c := by
  constructor
  · rintro pos ⟨a, ha⟩
    have zero := (no_gain_iff d a p best).mpr ha
    unfold grossDecisionValue at *
    linarith [bestFixed a]
  · intro none
    exact lt_of_le_of_ne (grossDecisionValue_nonneg_of_optimal d b p best)
      (fun eq => none ⟨b, (no_gain_iff d b p best).mp eq.symm⟩)

/-- Costed version for a different information channel. A more informative
signal need not repay its acquisition cost. -/
theorem worth_asking_iff (d : DecisionExperiment State Signal Choice)
    (b : Choice) (p : Signal → Choice) (cost : ℝ) :
    0 < netDecisionValue d b p cost ↔
      cost < ∑ s, (cell d s b - cell d s (p s)) := by
  unfold netDecisionValue grossDecisionValue
  rw [← signalRisk_constant d b, signal_cells, signal_cells, Finset.sum_sub_distrib]
  exact sub_pos

end Information

section Outcomes

open Mettapedia.Cybernetics.DistinctionCalculus
open Mettapedia.CognitiveArchitecture.IntentAndImpact

variable {State Act : Type*} [Fintype State]

/-- The act may change its chance of being carried out, induce a response
or affect the external environment. -/
def result (law : Act → Distribution State) (v : Act → State → ℚ) (a : Act) :=
  expected (law a) (v a)

/-- Errors that add the same constant to every choice have zero span. -/
def SpreadBound (f : Act → ℚ) (ε : ℚ) := ∀ a b, f a - f b ≤ ε

/-- Forecast and motive errors need only be controlled on the *relative*
values of alternatives. The two distributions may differ for every act. -/
theorem causal_regret
    (world forecast : Act → Distribution State) (motive impact : Act → State → ℚ)
    (chosen : Act) {m e c : ℚ}
    (motives : SpreadBound (fun a => result forecast impact a - result forecast motive a) m)
    (accuracy : SpreadBound (fun a => result world impact a - result forecast impact a) e)
    (opt : ∀ a, result forecast motive a - result forecast motive chosen ≤ c)
    (other : Act) :
    result world impact other - result world impact chosen ≤ m + e + c := by
  linarith only [motives other chosen, accuracy other chosen, opt other]

/-- A uniform prediction error on the impact functional suffices. -/
theorem prediction_bound (world forecast : Act → Distribution State)
    (impact : Act → State → ℚ) (e : ℚ)
    (accuracy : ∀ a, |result world impact a - result forecast impact a| ≤ e) :
    SpreadBound (fun a => result world impact a - result forecast impact a) (2*e) := by
  intro a b
  linarith only [(abs_le.mp (accuracy a)).2, (abs_le.mp (accuracy b)).1]

/-- Total variation is one sufficient bound. -/
theorem tv_suffices (world forecast : Act → Distribution State)
    (impact : Act → State → ℚ) (e : ℚ) (unit : ∀ a s, 0 ≤ impact a s ∧ impact a s ≤ 1)
    (accuracy : ∀ a, totalVariation (world a) (forecast a) ≤ e) :
    SpreadBound (fun a => result world impact a - result forecast impact a) (2*e) := by
  apply prediction_bound
  intro a
  refine le_trans ?_ (accuracy a)
  simpa only [result, expected, sub_mul, Finset.sum_sub_distrib] using
    abs_expectation_sub_le (world a) (forecast a) (impact a) (unit a)

/-- Maximal error about the underlying state, but no error on comparisons
and nonzero absolute error on each impact. -/
theorem irrelevant_surprise :
    ∃ (world forecast : Bool → Distribution Bool) (v : Bool → Bool → ℚ),
      (∀ a, totalVariation (world a) (forecast a) = 1) ∧
      (∀ a s, 0 ≤ v a s ∧ v a s ≤ 1) ∧
      (∀ a, result world v a ≠ result forecast v a) ∧
      result world v false < result world v true ∧
      SpreadBound (fun a => result world v a - result forecast v a) 0 := by
  refine ⟨fun _ => coin 1 (by decide) le_rfl, fun _ => coin 0 le_rfl (by decide),
    fun a s => (if a then 1/2 else 0) + (if s then 1/2 else 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    norm_num [totalVariation, coin, Fintype.sum_bool]
  · intro a s
    cases a <;> cases s <;> norm_num
  · intro a
    cases a <;> norm_num [result, expected, coin, Fintype.sum_bool]
  · norm_num [result, expected, coin, Fintype.sum_bool]
  · intro a b
    cases a <;> cases b <;> norm_num [result, expected, coin, Fintype.sum_bool]

/-- A change to the zero point of the outcome scale preserves all
expected advantages exactly when the offset has the same expectation
under the consequences of every action. An action-independent offset
at each state need not have this property. -/
theorem baseline_iff (law : Act → Distribution State) (v : Act → State → ℚ)
    (offset : State → ℚ) :
    (∀ a b, result law (fun k s => v k s + offset s) a -
        result law (fun k s => v k s + offset s) b =
          result law v a - result law v b) ↔
      ∀ a b, expected (law a) offset = expected (law b) offset := by
  have add (a : Act) : result law (fun k s => v k s + offset s) a =
      result law v a + expected (law a) offset := by
    unfold result expected
    simp only [mul_add, Finset.sum_add_distrib]
  simp_rw [add]
  constructor <;> intro h a b <;> linarith only [h a b]

/-- Every finite bounded table of outcomes can be represented on a
strictly positive scale while preserving differences in expected value.
This is a fixed-horizon accounting statement. Subjective experience
does not occur in the model. -/
theorem positive_scale (law : Act → Distribution State) (v : Act → State → ℚ)
    (lower : ℚ) (bounded : ∀ a s, lower ≤ v a s) :
    ∃ score : Act → State → ℚ, (∀ a s, 0 < score a s) ∧
      ∀ a b, result law score a - result law score b = result law v a - result law v b := by
  refine ⟨fun a s => v a s + (1-lower), fun a s => by linarith [bounded a s], ?_⟩
  apply (baseline_iff law v (fun _ => 1-lower)).mpr
  intro a b
  simp only [expected, ← Finset.sum_mul, Distribution.normalized]

/-- Exact execution and a strictly positive, state-only reward increment
still permit a reversal when actions change the law of outcomes. -/
theorem background_reversal :
    ∃ (law : Bool → Distribution Bool) (v : Bool → Bool → ℚ) (offset : Bool → ℚ),
      (∀ s, 0 < offset s) ∧ result law v false < result law v true ∧
      result law (fun a s => v a s + offset s) true <
        result law (fun a s => v a s + offset s) false := by
  refine ⟨fun a => if a then coin 1 (by decide) le_rfl else coin 0 le_rfl (by decide),
    fun a _ => if a then 1 else 0, fun s => if s then 1 else 3,
    fun s => by cases s <;> norm_num, ?_, ?_⟩ <;>
    norm_num [result, expected, coin, Fintype.sum_bool]

end Outcomes
end Mettapedia.CognitiveArchitecture.InformationAndChoice
end
