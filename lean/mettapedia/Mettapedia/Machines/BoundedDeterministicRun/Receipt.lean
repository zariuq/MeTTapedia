module

public import Mettapedia.Machines.BoundedDeterministicRun

/-!
# Checkpoints for observed deterministic runs

A receipt checks one transition at a time. Its indices retain the initial
state, final state and ordered word, so two independently checked pieces can
be joined only at the same state. Spare fuel after a halt emits no observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BoundedDeterministicRun

universe u v
variable {State : Type u} {Event : Type v}

/-- Read the terminal state and ordered word in one walk of the transition. -/
def runAndRead (step : State → Option State) (read : State → State → List Event) :
    Nat → State → State × List Event
  | 0, state => (state, [])
  | fuel + 1, state =>
      match step state with
      | none => (state, [])
      | some next =>
          let rest := runAndRead step read fuel next
          (rest.1, read state next ++ rest.2)

theorem runAndRead_state (step : State → Option State) (read : State → State → List Event)
    (fuel : Nat) (state : State) : (runAndRead step read fuel state).1 = run step fuel state := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
      cases moved : step state with
      | none => simp only [runAndRead, run, moved]
      | some next => simpa only [runAndRead, run, moved] using ih next

theorem runAndRead_of_none (step : State → Option State) (read : State → State → List Event)
    (fuel : Nat) (state : State) (halt : step state = none) :
    runAndRead step read fuel state = (state, []) := by
  cases fuel <;> simp only [runAndRead, halt]

/-- Each positive-fuel cell either certifies a concrete step or proves there is no step. -/
inductive Receipt (step : State → Option State) (read : State → State → List Event) :
    Nat → State → State → List Event → Prop where
  | zero (state : State) : Receipt step read 0 state state []
  | stop {fuel : Nat} {state : State} (halt : step state = none) :
      Receipt step read fuel state state []
  | step {fuel : Nat} {before next final : State} {word : List Event}
      (moved : step before = some next) (rest : Receipt step read fuel next final word) :
      Receipt step read (fuel + 1) before final (read before next ++ word)

theorem Receipt.exact {step : State → Option State} {read : State → State → List Event}
    {fuel : Nat} {before final : State} {word : List Event}
    (receipt : Receipt step read fuel before final word) :
    runAndRead step read fuel before = (final, word) := by
  induction receipt with
  | zero => rfl
  | stop halt => exact runAndRead_of_none step read _ _ halt
  | step moved _ ih => simp only [runAndRead, moved, ih]

/-- The observer is neither stronger nor weaker than the receipt it checks. -/
theorem Receipt.of_runAndRead (step : State → Option State) (read : State → State → List Event)
    (fuel : Nat) (state : State) :
    Receipt step read fuel state (runAndRead step read fuel state).1 (runAndRead step read fuel state).2 := by
  induction fuel generalizing state with
  | zero => exact .zero state
  | succ fuel ih =>
      cases moved : step state with
      | none => simpa only [runAndRead, moved] using (Receipt.stop (read := read) (fuel := fuel + 1) moved)
      | some next => simpa only [runAndRead, moved] using Receipt.step moved (ih next)

theorem Receipt.append {step : State → Option State} {read : State → State → List Event}
    {firstFuel secondFuel : Nat} {initial middle final : State} {frontWord backWord : List Event}
    (first : Receipt step read firstFuel initial middle frontWord)
    (second : Receipt step read secondFuel middle final backWord) :
    Receipt step read (firstFuel + secondFuel) initial final (frontWord ++ backWord) := by
  induction first with
  | zero => simpa only [Nat.zero_add, List.nil_append] using second
  | stop halt =>
      have ends := (runAndRead_of_none step read secondFuel _ halt).symm.trans second.exact
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ends
      exact .stop halt
  | step moved _ ih =>
      simpa only [Nat.succ_add, List.append_assoc] using Receipt.step moved (ih second)

end Mettapedia.Machines.BoundedDeterministicRun
