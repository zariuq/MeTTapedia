module

public import Mettapedia.Logic.WorldModel.DefiniteViews.KindsOfLaws
public import Mettapedia.Logic.WorldModel.DefiniteViews.Coins
public import Mathlib.Probability.ConditionalProbability

/-!
# Credence need not settle

An agent may keep all the evidence instead of a definite view, and answer a question by the probability
of the answer given the laws told so far.  Such an agent never has to take anything back.

* `tendsto_credence`: if the worlds that satisfy all laws have positive prior probability, all these
  probabilities converge.
* `credence_swings`: otherwise they need not.  There is a source of "never" laws, satisfied by the view
  that answers no to everything, for which the probability of the first answer comes arbitrarily close to
  zero and arbitrarily close to one again and again.  A decision by "more likely than not" would change
  for ever.  The agent of `ReflectedOrder` holds the coherent view from the start and never changes it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter MeasureTheory ProbabilityTheory Mettapedia.Computability
open Mettapedia.Logic.WorldModel.OpenEnded Mettapedia.Logic.WorldModel.FiniteEvidence
open scoped ENNReal Topology

universe uW uL uA

variable {World : Type uW} {Law : Type uL}

/-- **Credence**: the prior probability of an event given that the laws told so far hold. -/
noncomputable def credence [MeasurableSpace World] (prior : Measure World) (Sat : World → Law → Prop)
    (laws : List Law) (event : Set World) : ℝ≥0∞ :=
  cond prior (possible Sat laws) event

/-- **When the lawful worlds have positive probability, every credence converges**, to the probability given
all laws of the source. -/
theorem tendsto_credence [MeasurableSpace World] {prior : Measure World} [IsProbabilityMeasure prior]
    {Sat : World → Law → Prop} (measurable : ∀ law, MeasurableSet {w | Sat w law}) {L : ℕ → Law}
    (positive : prior {w | ∀ i, Sat w (L i)} ≠ 0) {event : Set World} (hE : MeasurableSet event) :
    Tendsto (fun n => credence prior Sat (history L n) event) atTop
      (𝓝 (cond prior {w | ∀ i, Sat w (L i)} event)) := by
  have hP (n : ℕ) : MeasurableSet (possible Sat (history L n)) := measurableSet_possible measurable _
  have anti : Antitone fun n => possible Sat (history L n) := possible_anti L
  have all : {w | ∀ i, Sat w (L i)} = ⋂ n, possible Sat (history L n) := by
    ext w
    simp only [mem_iInter, mem_possible_history, mem_ofPred_eq]
    exact ⟨fun lawful n i _ => lawful i, fun lawful i => lawful (i + 1) i (Nat.lt_succ_self i)⟩
  have hAll : MeasurableSet {w | ∀ i, Sat w (L i)} := all ▸ MeasurableSet.iInter hP
  have whole : Tendsto (fun n => prior (possible Sat (history L n))) atTop
      (𝓝 (prior {w | ∀ i, Sat w (L i)})) := by
    rw [all]
    exact tendsto_measure_iInter_atTop (fun n => (hP n).nullMeasurableSet) anti
      ⟨0, measure_ne_top _ _⟩
  have part : Tendsto (fun n => prior (possible Sat (history L n) ∩ event)) atTop
      (𝓝 (prior ({w | ∀ i, Sat w (L i)} ∩ event))) := by
    rw [all, iInter_inter]
    exact tendsto_measure_iInter_atTop (fun n => ((hP n).inter hE).nullMeasurableSet)
      (fun _ _ le => inter_subset_inter_left _ (anti le)) ⟨0, measure_ne_top _ _⟩
  have expand (n : ℕ) : credence prior Sat (history L n) event =
      (prior (possible Sat (history L n)))⁻¹ * prior (possible Sat (history L n) ∩ event) :=
    cond_apply (hP n) prior event
  simp only [expand]
  rw [cond_apply hAll]
  exact ENNReal.Tendsto.mul whole.inv (Or.inl (ENNReal.inv_ne_zero.mpr
    (measure_ne_top _ _))) part (Or.inr (ENNReal.inv_ne_top.mpr positive))

/-! ## Credence that swings for ever -/

/-- The laws bar, in turn, longer and longer stretches of yes-answers after a first answer yes and after a
first answer no. -/
def seesaw (i : ℕ) : Option (Bool × ℕ) := some (decide (i % 2 = 1), i * i)

/-- After law `n + 1` the side that was barred last has almost no probability left. -/
theorem credence_seesaw_le (n : ℕ) :
    credence coinMeasure Barred (history seesaw (n + 2)) {x | x 0 = decide ((n + 1) % 2 = 1)} ≤
      (1 / 2) ^ (n + 1) := by
  let side : Bool := decide ((n + 1) % 2 = 1)
  let start (first : Bool) (k : ℕ) : Fin (k + 1) → Bool := fun i => if (i : ℕ) = 0 then first else false
  -- the side barred last lies in a thin cylinder
  have thin : possible Barred (history seesaw (n + 2)) ∩ {x | x 0 = side} ⊆
      cylinderSet ((n + 1) * (n + 1) + 1) (start side _) := by
    rintro x ⟨lawful, first⟩ i
    have law := mem_possible_history.mp lawful (n + 1) (Nat.lt_succ_self _)
    by_cases zero : (i : ℕ) = 0
    · simp only [start, zero, ite_true]
      exact first
    · simp only [start, zero, ite_false]
      exact law first i (Nat.one_le_iff_ne_zero.mpr zero) (Nat.le_of_lt_succ i.isLt)
  -- the other side still contains a thicker one
  have thick : cylinderSet (n * n + 1) (start (!side) _) ⊆ possible Barred (history seesaw (n + 2)) := by
    intro x inside
    refine mem_possible_history.mpr fun i less first k one le => ?_
    have zero : x 0 = !side := inside ⟨0, Nat.succ_pos _⟩
    have parity : decide (i % 2 = 1) ≠ side := by
      rw [← first, zero]
      cases side <;> decide
    have early : i ≤ n := by
      by_contra late
      have : i = n + 1 := by omega
      exact parity (by rw [this])
    have bound : k ≤ n * n := le.trans (Nat.mul_le_mul early early)
    have value : x k = start (!side) (n * n) ⟨k, Nat.lt_succ_of_le bound⟩ := inside ⟨k, _⟩
    rw [value]
    have : k ≠ 0 := by omega
    simp [start, this]
  have measurable : MeasurableSet (possible Barred (history seesaw (n + 2))) := by
    refine measurableSet_possible (fun law => ?_) _
    have closed := finitelyRefutable_iff_isClosed (id : (ℕ → Bool) → ℕ → Bool) (fun x => Barred x law)
    have := closed.mp (barred_finitelyRefutable law)
    rw [induced_id] at this
    exact this.measurableSet
  have power : ((1 / 2 : ℝ≥0∞)) ^ ((n + 1) * (n + 1) + 1) =
      (1 / 2) ^ (n * n + 1) * (1 / 2) ^ (2 * n + 1) := by
    rw [← pow_add]
    congr 1
    ring
  have nonzero : ((1 / 2 : ℝ≥0∞)) ^ (n * n + 1) ≠ 0 := pow_ne_zero _ (by simp)
  have finite : ((1 / 2 : ℝ≥0∞)) ^ (n * n + 1) ≠ ∞ := ENNReal.pow_ne_top (by simp)
  calc credence coinMeasure Barred (history seesaw (n + 2)) {x | x 0 = side}
      = (coinMeasure (possible Barred (history seesaw (n + 2))))⁻¹ *
          coinMeasure (possible Barred (history seesaw (n + 2)) ∩ {x | x 0 = side}) :=
        cond_apply measurable _ _
    _ ≤ ((1 / 2) ^ (n * n + 1))⁻¹ * (1 / 2) ^ ((n + 1) * (n + 1) + 1) := by
        gcongr
        · rw [← coinMeasure_cylinderSet _ (start (!side) _)]
          exact measure_mono thick
        · rw [← coinMeasure_cylinderSet _ (start side _)]
          exact measure_mono thin
    _ = (1 / 2) ^ (2 * n + 1) := by
        rw [power, ← mul_assoc, ENNReal.inv_mul_cancel nonzero finite, one_mul]
    _ ≤ (1 / 2) ^ (n + 1) := pow_le_pow_right_of_le_one' (by simp) (by omega)

/-- **Credence can swing for ever.**  On this source of "never" laws, which "no to everything" satisfies, the
probability that the first answer is yes comes as close to zero and as close to one as one likes, again and
again. -/
theorem credence_swings :
    (∀ i, Barred (fun _ => false) (seesaw i)) ∧
      (∀ start, ∀ k : ℕ, ∃ n ≥ start,
        credence coinMeasure Barred (history seesaw n) {x | x 0 = true} ≤ (1 / 2) ^ k) ∧
      ∀ start, ∀ k : ℕ, ∃ n ≥ start,
        credence coinMeasure Barred (history seesaw n) {x | x 0 = false} ≤ (1 / 2) ^ k := by
  refine ⟨fun i first _ _ _ => rfl, fun start k => ?_, fun start k => ?_⟩
  · refine ⟨2 * (start + k) + 2, by omega, ?_⟩
    have bound := credence_seesaw_le (2 * (start + k))
    rw [show decide ((2 * (start + k) + 1) % 2 = 1) = true by simp [Nat.add_mod]] at bound
    exact bound.trans (pow_le_pow_right_of_le_one' (by simp) (by omega))
  · refine ⟨2 * (start + k) + 1 + 2, by omega, ?_⟩
    have bound := credence_seesaw_le (2 * (start + k) + 1)
    rw [show decide ((2 * (start + k) + 1 + 1) % 2 = 1) = false by simp; omega] at bound
    exact bound.trans (pow_le_pow_right_of_le_one' (by simp) (by omega))

/-- On the same source the agent of `ReflectedOrder` answers no to everything, from the start and for
ever. -/
theorem run_seesaw (n q : ℕ) :
    run (firstPossible Numbering.bool Barred (id : (ℕ → Bool) → ℕ → Bool) fun _ => ()) seesaw n q = false := by
  classical
  let no : ℕ → Bool := fun _ => false
  have zero (k : ℕ) : place Numbering.bool (fun _ => () = ()) no k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [place_succ_of_mem (B := fun _ => () = ()) (k := k) rfl, ih]
      simp [reflect, Numbering.bool, no]
  have member : no ∈ (id : (ℕ → Bool) → ℕ → Bool) '' possible Barred (history seesaw n) :=
    ⟨no, mem_possible_history.mpr fun i _ => credence_swings.1 i, rfl⟩
  have first := firstView_eq (N := Numbering.bool) (B := fun _ => () = ()) (q := q) rfl member
    (le_antisymm (by rw [zero]; exact Nat.zero_le _) (least_le member _))
  have here : run (firstPossible Numbering.bool Barred (id : (ℕ → Bool) → ℕ → Bool) fun _ => ()) seesaw n q =
      no q := by
    unfold run firstPossible
    convert first
  exact here

end Mettapedia.Logic.WorldModel.DefiniteViews
