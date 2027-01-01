module

public import Mettapedia.Machines.MixedExecution.Goals

/-!
# Scripts, for examples

A small evaluator that does one thing after the other, as it is written in its script. The examples and the
counterexamples of `Machines.MixedExecution` use it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

/-- One thing that a script does. -/
inductive Act (A : Type) where
  | works
  | shows (e : ℕ)
  | answers (a : A)
  /-- Leave the next thing out, if this effect has already happened. -/
  | unless (e : ℕ)

/-- What a script does next. -/
def act {A : Type} (past : List ℕ) : List (Act A) → Does (List (Act A)) A ℕ Empty
  | [] => .ends
  | .works :: rest => .works rest
  | .shows e :: rest => .shows e rest
  | .answers a :: rest => .answers a rest
  | .unless e :: rest => .works (if e ∈ past then rest.tail else rest)

/-- Where a machine stands after `n` steps, or where it has stopped before. -/
def last {Y V : Type} (M : CreditSimulation.Machine Y V) : ℕ → Y → Y
  | 0, y => y
  | n + 1, y => match M.next y with
    | some z => last M n z
    | none => y

/-- A machine that has stopped after at most `n` steps. -/
theorem last_ends {Y V : Type} (M : CreditSimulation.Machine Y V) (n : ℕ) (y : Y)
    (stopped : (M.next (last M n y)).isNone) : M.Ends y (· = M.seen (last M n y)) := by
  induction n generalizing y with
  | zero => exact ⟨0, y, rfl, Option.isNone_iff_eq_none.mp stopped, rfl⟩
  | succ n ih =>
      cases next : M.next y with
      | none =>
          have here : last M (n + 1) y = y := by simp only [last, next]
          exact ⟨0, y, rfl, next, by rw [here]⟩
      | some z =>
          have there : last M (n + 1) y = last M n z := by simp only [last, next]
          rw [there] at stopped ⊢
          obtain ⟨m, x, ran, stop, seen⟩ := ih z stopped
          exact ⟨m + 1, x, by rw [CreditSimulation.Machine.run_succ, next]; exact ran, stop, seen⟩

end Mettapedia.Machines.MixedExecution
