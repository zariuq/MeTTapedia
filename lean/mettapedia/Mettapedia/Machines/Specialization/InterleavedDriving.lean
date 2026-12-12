module

public import Mettapedia.Machines.Specialization.Driving

/-!
# Interleaving compiled segments and ordinary steps

Unlike a driver for a single region, the driver for a whole invocation can enter another segment
after an ordinary step. Each successful dispatch spends the exact primitive debit, and an
unavailable or too-long segment leaves the source step in charge. The dispatch ledger counts
engine transitions, not time or the expense of choosing a segment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.Driving

variable {Term : Type} (core : MachineCore Term)

/-- The execution's source endpoint and debit, with separate physical dispatch counts. -/
structure Interleaved (allowance : Nat) (start : core.State) where
  target : core.State
  used : Nat
  ordinary : Nat
  compiled : Nat
  exactSlice : core.runSlice allowance start = (target, used)
  boundedDispatches : ordinary + compiled ≤ used

namespace Interleaved

variable (prepare : (start : core.State) → Option (Advance core start))

/-- Run to the requested source boundary, entering a compiled segment where it fits and taking
one original transition otherwise. No fallback recomputes work already covered by a debit. -/
def run : (allowance : Nat) → (start : core.State) → Interleaved core allowance start
  | 0, start => ⟨start, 0, 0, 0, rfl, Nat.le_refl 0⟩
  | n + 1, start =>
    let ordinary := fun (_ : Unit) =>
      match stepped : core.step start with
      | none => ⟨start, 0, 0, 0, by simp [MachineCore.runSlice, stepped], Nat.le_refl 0⟩
      | some next =>
        let tail := run n next
        ⟨tail.target, tail.used + 1, tail.ordinary + 1, tail.compiled, by
          simp [MachineCore.runSlice, stepped, tail.exactSlice], by
          have := tail.boundedDispatches
          omega⟩
    match prepare start with
    | none => ordinary ()
    | some segment =>
      if fits : segment.debit ≤ n + 1 then
        let tail := run (n + 1 - segment.debit) segment.target
        ⟨tail.target, segment.debit + tail.used, tail.ordinary, tail.compiled + 1, by
          conv => lhs; rw [← Nat.add_sub_of_le fits]
          rw [MachineCore.runSlice_add, segment.follows]
          dsimp only
          rw [tail.exactSlice], by
          have := tail.boundedDispatches
          have := segment.positive
          omega⟩
      else ordinary ()
termination_by allowance => allowance
decreasing_by
  all_goals first | omega | have := segment.positive; omega

/-- Read the same reached state under any observation after paying the semantic debit. -/
theorem observe_run {View : Type} (view : core.State → Nat → View)
    (allowance : Nat) (start : core.State) :
    let actual := run core prepare allowance start
    let source := core.runSlice allowance start
    view actual.target actual.used = view source.1 source.2 := by
  simp only [(run core prepare allowance start).exactSlice]

end Interleaved

end Mettapedia.Machines.Specialization.Driving
