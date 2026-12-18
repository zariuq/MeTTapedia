module

public import Mettapedia.GSLT.Scope.InteractionStructures

/-!
# Example: representation independence with state-dependent responses

A small example for `Simulation.run_lift` in which the response type genuinely
varies with the state; it is not a candidate language.  A concrete state is a
counter with a hidden bit, and the abstraction function keeps only the
counter.  Each draw at counter `n` receives one of `n + 1` responses.

* **The response type varies with the abstract state**: `Fin 1`, `Fin 2`, ….
  An environment whose choice depends only on the counter is read
  consistently, so every abstract program, including one that branches on the
  response it receives, runs correctly on the concrete states
  (`draw_run_lift`, `guess_at_one`).
* **Counterexample: a response that depends on the hidden bit.**  Two states
  with the same counter give a branching program different answers, so no
  abstract reading of responses commutes with the run
  (`hidden_response_breaks`).
* **Updates.**  The kernel of the abstraction function is a congruence for
  resetting the hidden bit, so programs transport across the reset
  (`reset_transports`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.HiddenStateSimulation

open Mettapedia.GSLT.Scope.InteractionStructures

/-- Draws on worlds with a hidden bit: at counter `n` one of `n + 1` responses. -/
def draws : InteractionStructure.{0, 0, 0} (ℕ × Bool) where
  Action _ := Unit
  Response world _ := Fin (world.1 + 1)
  next world _ _ := (world.1 + 1, world.2)

/-- The same draws on the counter alone. -/
def counted : InteractionStructure.{0, 0, 0} ℕ where
  Action _ := Unit
  Response n _ := Fin (n + 1)
  next n _ _ := n + 1

/-- The agent keeps the counter. -/
def keepCounter : Simulation Prod.fst draws counted where
  realize _ action := action
  observe _ _ response := response
  next_view _ _ _ := rfl

/-- An environment choosing by the counter only. -/
def byCounter (world : ℕ × Bool) (_ : draws.Action world) : Fin (world.1 + 1) := Fin.last world.1

/-- An environment that also reads the hidden bit. -/
def byHiddenBit (world : ℕ × Bool) (_ : draws.Action world) : Fin (world.1 + 1) :=
  if world.2 then 0 else Fin.last world.1

/-- **Counter-level programs run correctly on the worlds**, with responses that
vary with the counter. -/
theorem draw_run_lift {Answer : Type} (world : ℕ × Bool) (program : Program counted Answer world.1) :
    Prod.map id Prod.fst ((keepCounter.lift program world rfl).run byCounter world) =
      program.run (fun n _ => Fin.last n) world.1 :=
  keepCounter.run_lift byCounter (fun n _ => Fin.last n) (fun _ _ => rfl) _ program world rfl

/-- Draw once and report whether the response was `0`. -/
def guess (n : ℕ) : Program counted Bool n :=
  .act () fun response => .done (response.val == 0)

/-- At counter `1` the environment gives response `1`, so the guess is `false`
on either hidden bit. -/
theorem guess_at_one (bit : Bool) :
    ((keepCounter.lift (guess 1) (1, bit) rfl).run byCounter (1, bit)).1 = false := rfl

/-- **Counterexample: a response that reads the hidden bit breaks the commutation.** -/
theorem hidden_response_breaks :
    ¬ ∃ viewed : (n : ℕ) → counted.Action n → counted.Response n (),
      ∀ (bit : Bool),
        Prod.map id Prod.fst ((keepCounter.lift (guess 1) (1, bit) rfl).run byHiddenBit (1, bit)) =
          (guess 1).run viewed 1 := by
  rintro ⟨viewed, commutes⟩
  have onTrue := congrArg Prod.fst (commutes true)
  have onFalse := congrArg Prod.fst (commutes false)
  exact absurd (onTrue.trans onFalse.symm) (by decide)

/-- Resetting the hidden bit. -/
def reset (world : ℕ × Bool) : ℕ × Bool := (world.1, false)

/-- **Programs transport across a revision the counter supports.** -/
theorem reset_transports {Answer : Type} (world : ℕ × Bool) (program : Program counted Answer world.1) :
    Prod.map id Prod.fst ((keepCounter.lift program (reset world) rfl).run byCounter (reset world)) =
      program.run (fun n _ => Fin.last n) world.1 :=
  keepCounter.run_lift_revised byCounter (fun n _ => Fin.last n) (fun _ _ => rfl) reset id
    (fun _ => rfl) world program

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.HiddenStateSimulation
