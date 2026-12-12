module

public import Mettapedia.Languages.Erlang.ClauseChoice
public import Mettapedia.Languages.Erlang.Assembly

/-!
# Controls of guards and of the exact clause choice

* A pinned closure that needs the identity profile, beside a guard returning `false`, passes to the next clause
  (`pinned_guard_false`). With a guard returning `true`, the machine reports that the profile is required
  (`pinned_guard_true`). Both programs pass the guard check (`pinned_guard_loads`).
* A guard that calls a function is refused at entry (`user_call_refused`).
* Why the restriction is needed: a guard that loops makes the speculative choice loop. The program never halts and
  never stops with a diagnostic (`divergent_never_halts`), and it is refused at entry (`divergent_refused`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Mettapedia.Languages.Erlang.GuardControls

open Mettapedia.Languages.Erlang
open Assembly

/-- Two closures; a `case` on the second against the first, pinned, under `guard`; then a catch-all. -/
def pinnedGuard (guard : Expression) : Program := assemble <|
  letValues 1 (lambda 0 (integer 1)) <|
    letValues 1 (lambda 0 (integer 2)) <|
      caseValues (variableRef 0) [([.pinned 1], guard, atom "first"), ([.wildcard], atom "true", atom "second")]

theorem pinned_guard_loads :
    (pinnedGuard (atom "false")).load = .ok (begin (pinnedGuard (atom "false"))) ∧
      (pinnedGuard (atom "true")).load = .ok (begin (pinnedGuard (atom "true"))) := ⟨rfl, rfl⟩

/-- **A false guard beside a pinned closure passes to the next clause**: whether the closures are equal needs the
profile, and under every completion the first clause is passed over. -/
theorem pinned_guard_false :
    advance (pinnedGuard (atom "false")) 100 (begin (pinnedGuard (atom "false"))) =
      .ok (.halted (.ok [.literal (.atom "second")])) := rfl

/-- **A true guard beside a pinned closure needs the profile.** -/
theorem pinned_guard_true :
    advance (pinnedGuard (atom "true")) 100 (begin (pinnedGuard (atom "true"))) =
      .error (.comparisonProfileRequired (.closure 0 (.lambda 1) [])
        (.closure 0 (.lambda 3) [.closure 0 (.lambda 1) []])) := rfl

/-- **A guard calling a function is refused at entry.** -/
theorem user_call_refused :
    ∃ g, (pinnedGuard (apply (lambda 0 (atom "false")) [])).load = .error (.illFormedGuard g) := ⟨_, rfl⟩

/-- A guard calling a function that calls itself forever, beside a pinned closure that needs the profile. -/
def divergentGuard : Program := assemble <|
  letValues 1 (lambda 0 (integer 1)) <|
    letValues 1 (lambda 0 (integer 2)) <|
      letRecursive [(0, apply (variableRef 0) [])] <|
        caseValues (variableRef 1) [([.pinned 2], apply (variableRef 0) [], atom "first"),
          ([.wildcard], atom "true", atom "second")]

theorem divergent_refused : ∃ g, divergentGuard.load = .error (.illFormedGuard g) := ⟨_, rfl⟩

theorem divergent_cycle : advance divergentGuard 16 (begin divergentGuard) =
    advance divergentGuard 13 (begin divergentGuard) := rfl

theorem divergent_running : ∃ values k, advance divergentGuard 13 (begin divergentGuard) = .ok (.returned values k) :=
  ⟨_, _, rfl⟩

theorem divergent_periodic : ∀ j, advance divergentGuard (13 + 3 * j) (begin divergentGuard) =
    advance divergentGuard 13 (begin divergentGuard)
  | 0 => rfl
  | j + 1 => by
      rw [show 13 + 3 * (j + 1) = (13 + 3 * j) + 3 by omega, advance_add, divergent_periodic j, ← advance_add]
      exact divergent_cycle

/-- **Speculating a looping guard loops**: run without the entry check, the program never halts and never stops with
a diagnostic, where the choice that waits on the profile reports at once. -/
theorem divergent_never_halts (n : Nat) :
    (∀ result, advance divergentGuard n (begin divergentGuard) ≠ .ok (.halted result)) ∧
      ∀ e, advance divergentGuard n (begin divergentGuard) ≠ .error e := by
  obtain ⟨values, k, running⟩ := divergent_running
  have later : advance divergentGuard (13 + 3 * n) (begin divergentGuard) = .ok (.returned values k) := by
    rw [divergent_periodic, running]
  have split : 13 + 3 * n = n + (13 + 2 * n) := by omega
  rw [split, advance_add] at later
  constructor
  · intro result halted
    rw [halted] at later
    have stuck : ∀ m, advance divergentGuard m (.halted result) = .ok (.halted result) := by
      intro m
      cases m <;> rfl
    simp only [Except.bind, stuck] at later
    cases later
  · intro e failed
    rw [failed] at later
    cases later

end Mettapedia.Languages.Erlang.GuardControls
