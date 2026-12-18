module

public import Mettapedia.TypeTheory.GuardedStages
public import Mettapedia.GSLT.Logic.CircularPropositions
public import Mettapedia.GSLT.Logic.KripkeTruthChecking

/-!
# Comparison: a grounding stage is not a guarded delay

The liar is read along two orders of approximation.

* **Guarded recursion.**  As the guarded definition `L n = !(later L n)`, the
  liar has exactly one solution, and every stage of it is determined: it
  alternates (`guardedLiar_solution`, `guardedLiar_unique`).
* **Grounded truth.**  As a circular proposition under Kripke's grounded
  (least fixed point) truth, the falsity liar is neither true nor false
  (`KripkeTruth.Controls.falsityLiar_undetermined`), and the liar of the
  finite example system has no certificate in either polarity
  (`KripkeTruth.Checking.Controls.liar_has_no_certificate`).

So guarded depth and grounding stage are different stratification axes: the
same self-reference is settled stage by stage by guarded recursion and left
ungrounded by grounded truth (`truth_stage_not_delay`).  The comparison
concerns these two readings of the liar; it does not identify the two
approximation orders in general, which differ already in length (guarded
stages are indexed by the naturals, while grounded truth for arithmetic closes
only at a non-recursive ordinal).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.TruthStageVersusDelay

open Mettapedia.TypeTheory.GuardedStages
open Mettapedia.GSLT.KripkeTruth
open Mettapedia.GSLT.KripkeTruth.Controls

/-- **The guarded liar**: each stage negates the previous one; stage `0` sees
the default `false`. -/
def guardedLiar (a : ℕ → Bool) : ℕ → Bool := fun n => !(later a n)

/-- Its solution: true exactly at even stages. -/
def alternating (n : ℕ) : Bool := n % 2 == 0

theorem guardedLiar_guarded : Guarded guardedLiar :=
  guarded_of_later fun _ value => !value

/-- **The alternating stream solves the guarded liar.** -/
theorem guardedLiar_solution : guardedLiar alternating = alternating := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [guardedLiar, later, alternating]
    rcases Nat.mod_two_eq_zero_or_one n with even | odd
    · have next : (n + 1) % 2 = 1 := by omega
      simp [even, next]
    · have next : (n + 1) % 2 = 0 := by omega
      simp [odd, next]

/-- **It is the only solution.** -/
theorem guardedLiar_unique {a : ℕ → Bool} (fixed : guardedLiar a = a) : a = alternating :=
  guarded_fixedPoint_unique guardedLiar_guarded fixed guardedLiar_solution

/-- **A truth stage is not a delay**: the guarded liar has exactly one solution,
while the falsity liar is neither held nor failed by grounded truth. -/
theorem truth_stage_not_delay :
    (∃! a : ℕ → Bool, guardedLiar a = a) ∧
      (falsityLiar ∉ (universal liars.world).least.holds ∧
        falsityLiar ∉ (universal liars.world).least.fails) :=
  ⟨⟨alternating, guardedLiar_solution, fun _ fixed => guardedLiar_unique fixed⟩,
    falsityLiar_undetermined⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.TruthStageVersusDelay
