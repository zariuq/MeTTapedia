module

public import Mettapedia.ProbabilityTheory.StoppedObservationGSLT
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Costs accrued along runs that never hit

The caller can assign a fixed value to a miss, or charge the actual
infinite sequence of edges on a miss. These conventions agree on finite
hitting times. The accrued convention permits finite or infinite total
cost and includes the edge entering a finite target.
-/


@[expose] public section

namespace Mettapedia.ProbabilityTheory.StoppedObservation

open MeasureTheory
open scoped ENNReal

variable {Ω State : Type*}

noncomputable def accrued (cost : Nat → State → State → ℝ≥0∞) (X : Nat → Ω → State)
    (τ : Ω → WithTop Nat) (ω : Ω) : ℝ≥0∞ :=
  ∑' n : Nat, if (n : WithTop Nat) < τ ω then cost n (X n ω) (X (n+1) ω) else 0

theorem accrued_at_hit (cost : Nat → State → State → ℝ≥0∞) (X : Nat → Ω → State)
    {τ : Ω → WithTop Nat} {ω : Ω} {k : Nat} (hit : τ ω = k) :
    accrued cost X τ ω = prefixCost cost X k ω := by
  unfold accrued prefixCost
  rw [tsum_eq_sum (s := Finset.range k) (fun n outside => by
    simp only [Finset.mem_range] at outside
    simp [hit,outside])]
  apply Finset.sum_congr rfl
  intro n inside
  simp [hit,Finset.mem_range.mp inside]

theorem accrued_on_miss (cost : Nat → State → State → ℝ≥0∞) (X : Nat → Ω → State)
    {τ : Ω → WithTop Nat} {ω : Ω} (miss : τ ω = ⊤) :
    accrued cost X τ ω = ∑' n, cost n (X n ω) (X (n+1) ω) := by simp [accrued,miss]

theorem measurable_accrued [m : MeasurableSpace Ω] [MeasurableSpace State]
    {F : Filtration Nat m} {X : Nat → Ω → State} (process : Adapted F X)
    {τ : Ω → WithTop Nat} (stop : IsStoppingTime F τ) {cost : Nat → State → State → ℝ≥0∞}
    (charge : ∀ n, Measurable (Function.uncurry (cost n))) : Measurable (accrued cost X τ) := by
  apply Measurable.tsum
  intro n
  apply Measurable.ite _ ((charge n).comp (process.measurable.prodMk process.measurable)) measurable_const
  have same : {ω : Ω | (n : WithTop Nat) < τ ω} = {ω : Ω | τ ω ≤ (n : WithTop Nat)}ᶜ := by
    ext ω
    change (n : WithTop Nat) < τ ω ↔ ¬ τ ω ≤ (n : WithTop Nat)
    exact lt_iff_not_ge
  rw [same]
  exact F.le n _ (stop.measurableSet_le n).compl

theorem accrued_stopped (cost : Nat → State → State → ℝ≥0∞) (X : Nat → Ω → State)
    (τ : Ω → WithTop Nat) (ω : Ω) :
    accrued cost (stoppedProcess X τ) τ ω = accrued cost X τ ω := by
  unfold accrued
  apply tsum_congr
  intro n
  by_cases before : (n : WithTop Nat) < τ ω
  · have endLE : ((n+1 : Nat) : WithTop Nat) ≤ τ ω := by
      cases t : τ ω using WithTop.recTopCoe with
      | top => exact le_top
      | coe k => rw [t] at before; exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp before)
    simp [before,stoppedProcess_eq_of_le (u := X) (i := n) before.le,
      stoppedProcess_eq_of_le (u := X) (i := n+1) endLE]
  · simp [before]

open Mettapedia.GSLT.StoppingMonitor in
theorem GSLTMonitor.expected_accrued {S : Mettapedia.GSLT.GSLT} {A Q : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (r : Reading S A) (m : DFA A Q) (X : Nat → Ω → S.Term)
    (cost : Nat → S.Term → S.Term → ℝ≥0∞) :
    let τ := hittingAfter (memory r m X) m.accept 0
    let Y := stoppedProcess X τ
    (∫⁻ ω, accrued cost Y (hittingAfter (memory r m Y) m.accept 0) ω ∂μ) =
      ∫⁻ ω, accrued cost X τ ω ∂μ := by
  dsimp only
  rw [firstHit_frozen]
  exact lintegral_congr fun ω => accrued_stopped _ _ _ ω

/-- A never-hitting execution incurs a single charge. Erasing missed
executions' costs and charging their actual edges give different results. -/
example :
    let X := fun (_ : Nat) (_ : Unit) => ()
    let never := fun _ : Unit => (⊤ : WithTop Nat)
    let charge := fun (n : Nat) (_ _ : Unit) => if n = 0 then (1 : ℝ≥0∞) else 0
    costAt 0 charge X never () = 0 ∧ accrued charge X never () = 1 := by
  dsimp only
  constructor
  · simp [costAt]
  · simp [accrued]

end Mettapedia.ProbabilityTheory.StoppedObservation
