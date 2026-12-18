module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.TruthStageVersusDelay

/-!
# Comparison: modifying the declarations that govern a call is well defined when staged

A call can inspect the declarations that govern it, and it can install or
remove them.  Consider a call that succeeds when its declaration is present,
removes the declaration when it succeeds and installs it when it fails.

* **Unstaged**: if the call's own modification governs that same call, success
  must equal the presence its own success removes.  The defining equation has
  no solution (`unstaged_has_no_meaning`), and it is not guarded
  (`unstaged_not_guarded`).
* **Staged**: under tMeTTa's rule, an entered call keeps the alternatives
  selected at entry and later calls see the new declarations.  The calls then
  have exactly one meaning, and it alternates (`staged_meaning_unique`).  The
  run computed stage by stage is that meaning (`run_is_meaning`).

Introspection, reading one's own declarations, needs no stage separation.
Intercession, modifying the declarations that govern the modifying call, needs
one.  tMeTTa's rule separates in time: a modification takes effect at a later
call, which is the computational delay of `TypeTheory.GuardedStages` (the
later modality).  A reflective tower (Smith, POPL 1984) separates instead by
reflective level: the interpreter of level `ℓ` is modified from level `ℓ + 1`.
These are two different stratifications, and this module concerns only the
first.  Optimization preserves the declared meaning; staged self-modification
changes it deliberately, from the next stage on.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StagedSelfModification

open Mettapedia.TypeTheory.GuardedStages
open Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.TruthStageVersusDelay

/-- Unstaged: at each stage, the declaration's presence is what that stage's
own success leaves behind. -/
def unstaged (present : ℕ → Bool) : ℕ → Bool := Control.selfNegation present

/-- **Unstaged self-modification has no consistent meaning.** -/
theorem unstaged_has_no_meaning (present : ℕ → Bool) : unstaged present ≠ present :=
  Control.no_solution present

theorem unstaged_not_guarded : ¬ Guarded unstaged := Control.not_guarded

/-- Staged: the declaration is present at the first call, and each later call
sees what the previous call left. -/
def staged (present : ℕ → Bool) : ℕ → Bool := guardedLiar present

/-- **Staged self-modification has exactly one meaning, and it alternates.** -/
theorem staged_meaning_unique (present : ℕ → Bool) :
    staged present = present ↔ present = alternating :=
  ⟨fun fixed => guardedLiar_unique fixed, fun same => same ▸ guardedLiar_solution⟩

/-- The run computed stage by stage. -/
def run : ℕ → Bool
  | 0 => true
  | n + 1 => !run n

/-- **The stage-by-stage run is that meaning.** -/
theorem run_is_meaning : staged run = run := by
  have alternates : run = alternating := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
        change (!run n) = alternating (n + 1)
        rw [ih]
        unfold alternating
        rcases Nat.mod_two_eq_zero_or_one n with even | odd
        · have next : (n + 1) % 2 = 1 := by omega
          simp [even, next]
        · have next : (n + 1) % 2 = 0 := by omega
          simp [odd, next]
  rw [alternates]
  exact guardedLiar_solution

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StagedSelfModification
