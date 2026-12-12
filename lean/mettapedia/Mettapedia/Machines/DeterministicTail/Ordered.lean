module

public import Mettapedia.Machines.DeterministicTail

/-!
# The deterministic tail loop with ordered effects

The bag model is the quotient of a stronger execution that retains effects in their original
order. The loop uses a reversed accumulator and then reverses it once. It does not need a
continuation stack or repeatedly append to the accumulated prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DeterministicTail.Ordered

universe u v w

variable {State : Type u} {Effect : Type v} {Answer : Type w}

/-- One interpretation of a tail action: return, or go to the next register value with an
ordered batch of effects. -/
abbrev Action (State : Type u) (Effect : Type v) (Answer : Type w) := State → Answer ⊕ (State × List Effect)

def run (act : Action State Effect Answer) : Nat → State → Option (Answer × List Effect)
  | 0, _ => none
  | n + 1, state =>
    match act state with
    | .inl answer => some (answer, [])
    | .inr (next, out) => (run act n next).map fun result => (result.1, out ++ result.2)

def loopFrom (act : Action State Effect Answer) : Nat → State → List Effect → Option (Answer × List Effect)
  | 0, _, _ => none
  | n + 1, state, reversed =>
    match act state with
    | .inl answer => some (answer, reversed.reverse)
    | .inr (next, out) => loopFrom act n next (out.reverseAux reversed)

def loop (act : Action State Effect Answer) (fuel : Nat) (state : State) : Option (Answer × List Effect) :=
  loopFrom act fuel state []

theorem loopFrom_exact (act : Action State Effect Answer) (fuel : Nat) (state : State) (reversed : List Effect) :
    loopFrom act fuel state reversed = (run act fuel state).map fun result => (result.1, reversed.reverse ++ result.2) := by
  induction fuel generalizing state reversed with
  | zero => rfl
  | succ fuel ih =>
    cases stepped : act state with
    | inl answer => simp [loopFrom, run, stepped]
    | inr pair =>
      obtain ⟨next, out⟩ := pair
      simp [loopFrom, run, stepped, ih, List.reverse_append, List.append_assoc, Function.comp_def]

theorem loop_exact (act : Action State Effect Answer) (fuel : Nat) (state : State) :
    loop act fuel state = run act fuel state := by
  rw [loop, loopFrom_exact]
  cases run act fuel state <;> rfl

/-- The older multiset model is the same step with its effect order erased. -/
def asBag (act : Action State Effect Answer) : TailMachine State Effect Answer where
  step := fun state =>
    match act state with
    | .inl answer => .halt answer
    | .inr (next, batch) => .next next (batch : Multiset Effect)

theorem forget_loop (act : Action State Effect Answer) (fuel : Nat) (state : State) :
    (loop act fuel state).map (fun result => (result.1, (result.2 : Multiset Effect))) =
      runIter (asBag act) fuel state := by
  rw [loop_exact, runIter_eq_runFuel]
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    cases stepped : act state with
    | inl answer => simp [run, runFuel, asBag, stepped]
    | inr pair =>
      obtain ⟨next, out⟩ := pair
      have exposed : (asBag act).step state = .next next (out : Multiset Effect) := by
        simp only [asBag, stepped]
      simp only [run, stepped]
      rw [runFuel_succ_next exposed fuel, ← ih next]
      cases run act fuel next <;> simp

end Mettapedia.Machines.DeterministicTail.Ordered
