module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Discrete first-hit observations

An observer reads the initial sample at time zero and updates its memory
at each later sample. We use Mathlib's unbounded hitting time: a run
that never reaches the target has time infinity. Stopping freezes the
observed process at its first hit.

The cost through time `n` charges the transitions with source indices
`0, …, n-1`. Thus a successful query pays for the transition entering the
target. A caller chooses the cost assigned to a run that never hits.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.StoppedObservation

open MeasureTheory
open scoped ENNReal

variable {Ω State Memory : Type*}

/-- Read each sample once, retaining the memory after the sample. -/
def observe (start : State → Memory) (update : Memory × State → Memory)
    (X : ℕ → Ω → State) : ℕ → Ω → Memory
  | 0, ω => start (X 0 ω)
  | n + 1, ω => update (observe start update X n ω, X (n+1) ω)

theorem observe_eq_of_prefix (start : State → Memory) (update : Memory × State → Memory)
    {X Y : ℕ → Ω → State} {ω : Ω} {n : ℕ} (agree : ∀ k ≤ n, Y k ω = X k ω) :
    observe start update Y n ω = observe start update X n ω := by
  induction n with
  | zero => exact congrArg start (agree 0 le_rfl)
  | succ n ih =>
    simp only [observe, ih (fun k le => agree k (le.trans (Nat.le_succ n))), agree _ le_rfl]

/-- A measurable causal observer preserves adaptation to the caller's filtration. -/
theorem observe_adapted [m : MeasurableSpace Ω] [MeasurableSpace State] [MeasurableSpace Memory]
    {F : Filtration ℕ m} {X : ℕ → Ω → State} (hX : Adapted F X)
    {start : State → Memory} (hs : Measurable start)
    {update : Memory × State → Memory} (hu : Measurable update) :
    Adapted F (observe start update X) := by
  intro n
  induction n with
  | zero => exact hs.comp (hX 0)
  | succ n ih =>
    exact hu.comp ((ih.mono (F.mono (Nat.le_succ n)) le_rfl).prodMk (hX (n+1)))

theorem observed_isStoppingTime [m : MeasurableSpace Ω] [MeasurableSpace State]
    [MeasurableSpace Memory] {F : Filtration ℕ m} {X : ℕ → Ω → State}
    (hX : Adapted F X) {start : State → Memory} (hs : Measurable start)
    {update : Memory × State → Memory} (hu : Measurable update)
    {goal : Set Memory} (hg : MeasurableSet goal) :
    IsStoppingTime F (hittingAfter (observe start update X) goal 0) :=
  (observe_adapted hX hs hu).isStoppingTime_hittingAfter hg

/-- Two readings can differ after the first hit, and can even use
different representations of states and goals. Agreement of goal tests
through the original first hit determines its exact time. -/
theorem hittingAfter_eq_of_prefix {X : ℕ → Ω → State} {Y : ℕ → Ω → Memory}
    {A : Set State} {B : Set Memory} {ω : Ω}
    (agree : ∀ n : ℕ, (n : WithTop ℕ) ≤ hittingAfter X A 0 ω → (Y n ω ∈ B ↔ X n ω ∈ A)) :
    hittingAfter Y B 0 ω = hittingAfter X A 0 ω := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro n
  constructor
  · intro hy
    by_contra hx
    obtain ⟨k, hk, hmem⟩ := hittingAfter_le_iff.mp hy
    have ik : (k : WithTop ℕ) ≤ n := WithTop.coe_le_coe.mpr hk.2
    exact hx ((hittingAfter_le_of_mem hk.1 ((agree k (ik.trans (le_of_not_ge hx))).mp hmem)).trans ik)
  · intro hx
    have fin : hittingAfter X A 0 ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hx
    let k := (hittingAfter X A 0 ω).untop fin
    have ek : (k : WithTop ℕ) = hittingAfter X A 0 ω := WithTop.coe_untop _ _
    have atHit : X k ω ∈ A := by
      simpa [k, WithTop.untopA_eq_untop fin] using hittingAfter_mem_set_of_ne_top fin
    exact (hittingAfter_le_of_mem (Nat.zero_le k) ((agree k ek.le).mpr atHit)).trans (ek.le.trans hx)

/-- Freeze at the first hit. Every sample up to and including entry
remains the same, so a new first-hit query returns the same time. -/
theorem hittingAfter_stopped (X : ℕ → Ω → State) (A : Set State) :
    hittingAfter (stoppedProcess X (hittingAfter X A 0)) A 0 = hittingAfter X A 0 := by
  funext ω
  exact hittingAfter_eq_of_prefix fun n le => by
    rw [stoppedProcess_eq_of_le (u := X) (i := n) le]

/-- Freeze the source and rerun the history observer from the beginning.
Even a monitor whose memory can change on repeated identical samples
has exactly the same first hit. -/
theorem hittingAfter_observe_stopped (start : State → Memory) (update : Memory × State → Memory)
    (X : ℕ → Ω → State) (A : Set Memory) :
    let τ := hittingAfter (observe start update X) A 0
    hittingAfter (observe start update (stoppedProcess X τ)) A 0 = τ := by
  funext ω
  apply hittingAfter_eq_of_prefix
  intro n hn
  have eq := observe_eq_of_prefix start update (ω := ω) (n := n)
    (fun k hk => stoppedProcess_eq_of_le (u := X) (i := k) ((WithTop.coe_le_coe.mpr hk).trans hn))
  rw [eq]

/-- The law of the first hit agrees on every set of times, including
infinite time. The same path law is used on both sides. -/
theorem hitting_event_measure [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → State) (A : Set State) (times : Set (WithTop ℕ)) :
    μ ((hittingAfter (stoppedProcess X (hittingAfter X A 0)) A 0) ⁻¹' times) =
      μ ((hittingAfter X A 0) ⁻¹' times) := by rw [hittingAfter_stopped]

/-- The cost of the observed prefix includes its last edge. -/
noncomputable def prefixCost (cost : ℕ → State → State → ℝ≥0∞) (X : ℕ → Ω → State) (n : ℕ) (ω : Ω) :
    ℝ≥0∞ := ∑ k ∈ Finset.range n, cost k (X k ω) (X (k+1) ω)

/-- At an infinite stopping time the caller supplies the non-hit convention. -/
noncomputable def costAt (noHit : ℝ≥0∞) (cost : ℕ → State → State → ℝ≥0∞)
    (X : ℕ → Ω → State) (τ : Ω → WithTop ℕ) (ω : Ω) : ℝ≥0∞ :=
  if h : τ ω = ⊤ then noHit else prefixCost cost X ((τ ω).untop h) ω

theorem costAt_stopped (noHit : ℝ≥0∞) (cost : ℕ → State → State → ℝ≥0∞)
    (X : ℕ → Ω → State) (τ : Ω → WithTop ℕ) (ω : Ω) :
    costAt noHit cost (stoppedProcess X τ) τ ω = costAt noHit cost X τ ω := by
  classical
  by_cases h : τ ω = ⊤
  · simp [costAt, h]
  · simp only [costAt, dite_eq_right h, prefixCost]
    apply Finset.sum_congr rfl
    intro k hk
    have before := Finset.mem_range.mp hk
    have incl : ((k+1 : ℕ) : WithTop ℕ) ≤ τ ω :=
      (WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt before)).trans (WithTop.coe_untop _ _).le
    rw [stoppedProcess_eq_of_le (u := X) (i := k+1) incl, stoppedProcess_eq_of_le (u := X) (i := k)
      ((WithTop.coe_le_coe.mpr (Nat.le_succ k)).trans incl)]

/-- Measurable costs and an adapted process give a measurable cost at a stopping time. -/
theorem measurable_costAt [m : MeasurableSpace Ω] [MeasurableSpace State]
    {F : Filtration ℕ m} {X : ℕ → Ω → State} (hX : Adapted F X)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime F τ)
    (noHit : ℝ≥0∞) {cost : ℕ → State → State → ℝ≥0∞}
    (hc : ∀ n, Measurable (Function.uncurry (cost n))) :
    Measurable (costAt noHit cost X τ) := by
  let f : WithTop ℕ × Ω → ℝ≥0∞ := fun q => costAt noHit cost X (fun _ => q.1) q.2
  have hf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro t
    cases t with
    | top => simp [f, costAt]
    | coe n =>
      have prefixMeasurable : Measurable (prefixCost cost X n) :=
        Finset.measurable_sum _ fun k _ =>
          (hc k).comp ((hX.measurable (i := k)).prodMk (hX.measurable (i := k+1)))
      have index : ((n : WithTop ℕ).untop WithTop.coe_ne_top) = n :=
        (WithTop.untop_eq_iff _).mpr rfl
      simpa [f, costAt, index] using prefixMeasurable
  exact hf.comp (hτ.measurable'.prodMk measurable_id)

/-- Equality of the nonnegative integrals follows from equality on each
sample, including samples assigned the non-hit cost. -/
theorem expected_hitting_cost [MeasurableSpace Ω] (μ : Measure Ω) (noHit : ℝ≥0∞)
    (cost : ℕ → State → State → ℝ≥0∞) (X : ℕ → Ω → State) (A : Set State) :
    let stopped := stoppedProcess X (hittingAfter X A 0)
    (∫⁻ ω, costAt noHit cost stopped (hittingAfter stopped A 0) ω ∂μ) =
      ∫⁻ ω, costAt noHit cost X (hittingAfter X A 0) ω ∂μ := by
  dsimp only
  rw [hittingAfter_stopped]
  simp only [costAt_stopped]

/-- The stopping test reads observer memory while costs attach to transitions
of the underlying system. Both are evaluated on the stopped source. -/
theorem expected_observed_hitting_cost [MeasurableSpace Ω] (μ : Measure Ω) (noHit : ℝ≥0∞)
    (cost : ℕ → State → State → ℝ≥0∞) (X : ℕ → Ω → State)
    (start : State → Memory) (update : Memory × State → Memory) (A : Set Memory) :
    let τ := hittingAfter (observe start update X) A 0
    let Y := stoppedProcess X τ
    (∫⁻ ω, costAt noHit cost Y (hittingAfter (observe start update Y) A 0) ω ∂μ) =
      ∫⁻ ω, costAt noHit cost X τ ω ∂μ := by
  dsimp only
  rw [hittingAfter_observe_stopped]
  simp only [costAt_stopped]

section Coin

def clock (n : ℕ) (advance : Bool) : ℕ := if advance then n else 0

private theorem hit_one : hittingAfter clock {1} 0 true = (1 : WithTop ℕ) := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro n
  rw [hittingAfter_le_iff (i := n)]
  simp [clock]

private theorem miss_one : hittingAfter clock {1} 0 false = ⊤ := by
  rw [hittingAfter_eq_top_iff]
  simp [clock]

/-- Only the advancing clock reaches one. The stopped clock has exactly
the original Bernoulli probability of a hit by time one. -/
theorem coin_hitting_probability (p : unitInterval) :
    (_root_.ProbabilityTheory.bernoulliMeasure true false p).real
      {ω | hittingAfter (stoppedProcess clock (hittingAfter clock {1} 0)) {1} 0 ω ≤ (1 : WithTop ℕ)}
      = p := by
  rw [hittingAfter_stopped]
  have event : {ω | hittingAfter clock {1} 0 ω ≤ (1 : WithTop ℕ)} = {true} := by
    ext ω
    cases ω <;> simp [miss_one, hit_one]
  rw [event]
  exact _root_.ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
    (measurableSet_singleton _) (by simp) (by simp)

/-- The entering edge costs one, and divergence incurs the chosen infinite cost. -/
example :
    costAt ⊤ (fun _ _ (last : ℕ) => (last : ℝ≥0∞)) clock (hittingAfter clock {1} 0) true = 1 ∧
    costAt ⊤ (fun _ _ (last : ℕ) => (last : ℝ≥0∞)) clock (hittingAfter clock {1} 0) false = ⊤ := by
  simp [costAt, hit_one, miss_one, prefixCost, clock]

/-- At time two the source reaches a different goal from the stopped process. -/
example : clock 2 true = 2 ∧ stoppedProcess clock (hittingAfter clock {1} 0) 2 true = 1 := by
  refine ⟨rfl, ?_⟩
  rw [stoppedProcess_eq_of_ge (i := 2) (by rw [hit_one]; decide), hit_one]
  rfl

end Coin

end Mettapedia.ProbabilityTheory.StoppedObservation
