module

public import Mathlib.Data.List.Chain
public import Mettapedia.Machines.BoundedDeterministicRun

/-! Finite execution of a partial deterministic step. The recursion laws
let existing engines use the same proofs with their original residuals,
failure cases, and trace representations. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines

variable {State Target View : Type*}

/-- A budgeted prefix returns the current state when its step is undefined. -/
structure Advances (step : State → Option State) (advance : Nat → State → State) : Prop where
  zero : ∀ state, advance 0 state = state
  succ : ∀ fuel state, advance (fuel + 1) state =
    match step state with
    | none => state
    | some next => advance fuel next

namespace Advances

variable {step : State → Option State} {advance : Nat → State → State}

/-- The recursion equations identify the residual with the existing bounded runner. -/
theorem eq_run (law : Advances step advance) (fuel : Nat) (state : State) :
    advance fuel state = BoundedDeterministicRun.run step fuel state := by
  induction fuel generalizing state with
  | zero => exact law.zero _
  | succ fuel ih =>
      rw [law.succ, BoundedDeterministicRun.run]
      cases moved : step state with
      | none => rfl
      | some next => exact ih next

theorem stopped (law : Advances step advance) {state : State}
    (stop : step state = none) (fuel : Nat) : advance fuel state = state :=
  (law.eq_run fuel state).trans (BoundedDeterministicRun.run_of_none step state stop fuel)

theorem split (law : Advances step advance) (first second : Nat) (state : State) :
    advance second (advance first state) = advance (first + second) state := by
  simp only [law.eq_run, BoundedDeterministicRun.run_add]

/-- Lift a reflexive observation relation through the actual step at the
head of a finite run. The relation can keep an exact continuation. -/
theorem relates (law : Advances step advance) {R : State → State → Prop}
    (empty : ∀ state, R state state)
    (prepend : ∀ {state next last}, step state = some next → R next last → R state last)
    (fuel : Nat) (state : State) : R state (advance fuel state) := by
  have readPath {first last : State} (path : Relation.ReflTransGen (fun before after =>
      step before = some after) first last) : R first last := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact empty _
    | head moved _ ih => exact prepend moved ih
  rw [law.eq_run]
  exact readPath (BoundedDeterministicRun.run_reachable step fuel state)

theorem preserves (law : Advances step advance) {valid : State → Prop}
    (localLaw : ∀ {state next}, step state = some next → valid state → valid next)
    (fuel : Nat) {state : State} (inside : valid state) : valid (advance fuel state) :=
  law.relates (R := fun first last => valid first → valid last)
    (fun _ => id) (fun moved later accepted => later (localLaw moved accepted)) fuel state inside

theorem preserves_view (law : Advances step advance) {valid : State → Prop}
    (read : State → View)
    (localLaw : ∀ {state next}, step state = some next → valid state →
      valid next ∧ read next = read state)
    (fuel : Nat) {state : State} (inside : valid state) : read (advance fuel state) = read state := by
  have whole := law.relates (R := fun first last => valid first → valid last ∧ read last = read first)
    (fun _ accepted => ⟨accepted, rfl⟩) (by
      intro first next last moved later accepted
      obtain ⟨nextValid, nextView⟩ := localLaw moved accepted
      obtain ⟨lastValid, lastView⟩ := later nextValid
      exact ⟨lastValid, lastView.trans nextView⟩) fuel state
  exact (whole inside).2

end Advances

/-- Trace emission records each successor occurrence up to the first stop. -/
structure Emits (step : State → Option State) (trace : Nat → State → List State) : Prop where
  zero : ∀ state, trace 0 state = []
  succ : ∀ fuel state, trace (fuel + 1) state =
    match step state with
    | none => []
    | some next => next :: trace fuel next

namespace Emits

variable {step : State → Option State} {trace : Nat → State → List State}

theorem length_le (law : Emits step trace) (fuel : Nat) (state : State) :
    (trace fuel state).length ≤ fuel := by
  induction fuel generalizing state with
  | zero => rw [law.zero]; exact Nat.le_refl 0
  | succ fuel ih =>
      rw [law.succ]
      cases moved : step state with
      | none => exact Nat.zero_le _
      | some next => exact Nat.succ_le_succ (ih next)

/-- Every emitted occurrence contributes its own checked edge to the chain. -/
theorem chain (law : Emits step trace) (decode : State → Target) {R : Target → Target → Prop}
    (sound : ∀ {state next}, step state = some next → R (decode state) (decode next))
    (fuel : Nat) (state : State) : List.IsChain R (decode state :: (trace fuel state).map decode) := by
  induction fuel generalizing state with
  | zero => simp [law.zero]
  | succ fuel ih =>
      rw [law.succ]
      cases moved : step state with
      | none => simp
      | some next => exact List.isChain_cons_cons.mpr ⟨sound moved, ih next⟩

/-- An exact one-step readback, including refusal, identifies the whole
trace's endpoint with the source machine's budgeted residual. -/
theorem endpoint (law : Emits step trace) {next : Target → Option Target}
    {advance : Nat → Target → Target} (runs : Advances next advance)
    (decode : State → Target) (exactStep : ∀ state, (step state).map decode = next (decode state))
    (last : State → List State → State) (empty : ∀ state, last state [] = state)
    (rest : ∀ state after remaining, last state (after :: remaining) = last after remaining)
    (fuel : Nat) (state : State) : decode (last state (trace fuel state)) = advance fuel (decode state) := by
  induction fuel generalizing state with
  | zero => rw [law.zero, empty, runs.zero]
  | succ fuel ih =>
      rw [law.succ, runs.succ, ← exactStep]
      cases moved : step state with
      | none => exact congrArg decode (empty _)
      | some after => rw [rest]; exact ih after

end Emits

end Mettapedia.Machines
