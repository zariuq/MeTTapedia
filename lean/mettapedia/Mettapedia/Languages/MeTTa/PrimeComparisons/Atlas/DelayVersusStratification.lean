module

public import Mettapedia.TypeTheory.GuardedStages
public import Mettapedia.Logic.Diagonal.Lawvere

/-!
# Comparison: delay and stratification are different escapes from the diagonal

Requirement 21 asks for a reflective level kept apart from computational delay. Both escape the
diagonal argument, but by relaxing different hypotheses, and neither supplies what the other does:

| | same-level self-reference has a solution | a total two-valued decision of a level's diagonal |
|---|---|---|
| delay (guarded maps) | yes: the guarded liar `L = ¬▷L` has exactly one solution (`delay_solves_self_reference`) | not at the same stage (`delay_no_same_stage_decision`) |
| stratification (levels) | no: `b = ¬b` has no solution at a level (`level_no_self_reference`) | yes, one level up (`stratification_decides_above`), and not at the same level (`stratification_not_at_level`) |

So delay cannot replace stratification for total decisions, and stratification cannot replace delay
for self-reference (`delay_versus_stratification`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.DelayVersusStratification

open Mettapedia.TypeTheory.GuardedStages

/-- The guarded liar: each stage is the negation of the previous one. -/
def guardedLiar (a : ℕ → Bool) : ℕ → Bool := fun n => !later a n

/-- **Under delay, same-level self-negation has exactly one solution.** -/
theorem delay_solves_self_reference : ∃! a : ℕ → Bool, guardedLiar a = a :=
  guarded_existsUnique (guarded_of_later fun _ b => !b)

/-- **Without delay, self-negation at one level has no solution.** -/
theorem level_no_self_reference : ∀ b : Bool, (!b) ≠ b := by decide

/-- **Delay gives no total decision at a stage**: reading any stage-indexed evaluation of codes
on codes at one stage is not onto the Boolean predicates on codes. -/
theorem delay_no_same_stage_decision {Code : Type} (run : Code → Code → ℕ → Bool) (n : ℕ) :
    ¬ Function.Surjective (fun c x => run c x n) :=
  Mettapedia.Logic.Diagonal.not_surjective_bool _

/-- **Stratification decides a level's diagonal one level up**: the negated diagonal of an evaluation
of codes is a total two-valued function at the next level. -/
theorem stratification_decides_above {Code : Type} (run : Code → Code → Bool) :
    ∃ decision : Code → Bool, ∀ c, decision c = !run c c :=
  ⟨fun c => !run c c, fun _ => rfl⟩

/-- **… but not at its own level**: no code represents the negated diagonal. -/
theorem stratification_not_at_level {Code : Type} (run : Code → Code → Bool) :
    ¬ ∃ d, ∀ c, run d c = !run c c := by
  rintro ⟨d, represents⟩
  have diagonal := represents d
  cases h : run d d <;> simp [h] at diagonal

/-- **Delay and stratification are different escapes.** -/
theorem delay_versus_stratification {Code : Type} (run : Code → Code → Bool)
    (staged : Code → Code → ℕ → Bool) (n : ℕ) :
    (∃! a : ℕ → Bool, guardedLiar a = a) ∧ (∀ b : Bool, (!b) ≠ b) ∧
      ¬ Function.Surjective (fun c x => staged c x n) ∧
      (∃ decision : Code → Bool, ∀ c, decision c = !run c c) ∧ ¬ ∃ d, ∀ c, run d c = !run c c :=
  ⟨delay_solves_self_reference, level_no_self_reference, delay_no_same_stage_decision staged n,
    stratification_decides_above run, stratification_not_at_level run⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.DelayVersusStratification
