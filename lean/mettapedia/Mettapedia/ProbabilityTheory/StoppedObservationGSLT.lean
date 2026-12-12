module

public import Mettapedia.GSLT.Core.StoppingMonitor
public import Mettapedia.ProbabilityTheory.StoppedObservation

/-! # Stopping a sampled run of a GSLT monitor

The observer starts by reading the initial GSLT state. A source step then
advances both the state and the deterministic monitor. The observation
filtration need only make the visible letters adapted. On an absorbed
path, equal successive samples after acceptance represent elapsed time.
-/


@[expose] public section

namespace Mettapedia.ProbabilityTheory.StoppedObservation.GSLTMonitor

open MeasureTheory Mettapedia.GSLT
open StoppingMonitor
open scoped ENNReal

variable {Ω A Q : Type*} {S : GSLT}

/-- The memory of the authored monitor along a sampled source path. -/
def memory (r : Reading S A) (m : DFA A Q) (X : ℕ → Ω → S.Term) :=
  observe (m.step m.start) (Function.uncurry m.step) (fun n ω => r.read (X n ω))

theorem isStoppingTime [ambient : MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Q]
    {F : Filtration ℕ ambient} (r : Reading S A) (m : DFA A Q) (X : ℕ → Ω → S.Term)
    (visible : Adapted F (fun n ω => r.read (X n ω)))
    (updates : Measurable (Function.uncurry m.step)) (accepted : MeasurableSet m.accept) :
    IsStoppingTime F (hittingAfter (memory r m X) m.accept 0) :=
  observed_isStoppingTime visible (updates.comp (measurable_const.prodMk measurable_id)) updates accepted

/-- Before the hit, a legal sample gives a step in the pruned GSLT
product, including the step that first enters an accepting state. From
the hit onwards the absorbed process repeats its last sample. -/
theorem absorbed_step (r : Reading S A) (m : DFA A Q) (X : ℕ → Ω → S.Term) (n : ℕ) (ω : Ω)
    (live : (n : WithTop ℕ) < hittingAfter (memory r m X) m.accept 0 ω →
      S.Step (X n ω) (X (n+1) ω)) :
    let τ := hittingAfter (memory r m X) m.accept 0
    let sample := fun k a => (X k a, memory r m X k a)
    let Y := stoppedProcess sample τ
    (τ ω ≤ n ∧ Y (n+1) ω = Y n ω) ∨
      ((n : WithTop ℕ) < τ ω ∧
        (StopAtObservation.stopped (goal r m)).Step (Y n ω) (Y (n+1) ω)) := by
  dsimp only
  let τ := hittingAfter (memory r m X) m.accept 0
  by_cases done : τ ω ≤ n
  · refine Or.inl ⟨done, ?_⟩
    rw [stoppedProcess_eq_of_ge (i := n) done,
      stoppedProcess_eq_of_ge (i := n+1) (done.trans (WithTop.coe_le_coe.mpr (Nat.le_succ n)))]
  · have earlier := lt_of_not_ge done
    have nextLe : ((n+1 : ℕ) : WithTop ℕ) ≤ τ ω := by
      generalize atTime : τ ω = t at earlier ⊢
      cases t with
      | top => exact le_top
      | coe k => exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp earlier))
    refine Or.inr ⟨earlier, ?_⟩
    rw [stoppedProcess_eq_of_le (i := n) earlier.le, stoppedProcess_eq_of_le (i := n+1) nextLe]
    exact ⟨notMem_of_lt_hittingAfter earlier (Nat.zero_le _), live earlier, rfl⟩

theorem firstHit_frozen (r : Reading S A) (m : DFA A Q) (X : ℕ → Ω → S.Term) :
    let τ := hittingAfter (memory r m X) m.accept 0
    hittingAfter (memory r m (stoppedProcess X τ)) m.accept 0 = τ :=
  hittingAfter_observe_stopped (m.step m.start) (Function.uncurry m.step)
    (fun n ω => r.read (X n ω)) m.accept

/-- Replaying the monitor on the frozen source preserves the probability
of every event determined by the time of first acceptance. -/
theorem hit_probability [MeasurableSpace Ω] (μ : Measure Ω)
    (r : Reading S A) (m : DFA A Q) (X : ℕ → Ω → S.Term) (times : Set (WithTop ℕ)) :
    let τ := hittingAfter (memory r m X) m.accept 0
    μ ((hittingAfter (memory r m (stoppedProcess X τ)) m.accept 0) ⁻¹' times) = μ (τ ⁻¹' times) := by
  dsimp only
  rw [firstHit_frozen]

/-- Charge the actual source edges up to first acceptance. -/
theorem expected_cost [MeasurableSpace Ω] (μ : Measure Ω) (noHit : ℝ≥0∞)
    (r : Reading S A) (m : DFA A Q) (X : ℕ → Ω → S.Term)
    (cost : ℕ → S.Term → S.Term → ℝ≥0∞) :
    let τ := hittingAfter (memory r m X) m.accept 0
    let Y := stoppedProcess X τ
    (∫⁻ ω, costAt noHit cost Y (hittingAfter (memory r m Y) m.accept 0) ω ∂μ) =
      ∫⁻ ω, costAt noHit cost X τ ω ∂μ := by
  dsimp only
  rw [firstHit_frozen]
  simp only [costAt_stopped]

end Mettapedia.ProbabilityTheory.StoppedObservation.GSLTMonitor
