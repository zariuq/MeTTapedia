module

public import Mettapedia.Machines.TIsa.WordExecution

/-!
# Counted costs of memory, which never change meaning

A **cost model** assigns a number to each instruction that completes from a
state. The counted machine pairs a word state with a count; its instruction
step is the word step, adding the cost when the instruction completes
(`countedStep`). Structured control is the one definition of
`Structured.execute` at both machines, so:

* **erasure** (`erase`): forgetting the count gives exactly the run of the
  word profile, for every cost model, from every count;
* **additivity** (`count_shift`): a run started from a count adds that count
  to the cost of the run started from zero.

Two cost models are instances. **Mems** (`mems`), in Knuth's sense, count
the words of memory and of the frame that completing instructions read or
write: one for each LOAD, STORE and frame load. **Lines** (`lines`) count
the memory lines of a given size that each completing access touches, a cost
model of a memory hierarchy, which depends on the addresses accessed. Both
erase to the same meaning.

The controls count a store followed by a load across a line boundary, a
loop of loads, and an access refused by its bounds, which costs nothing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.MemoryCost

open SourceSyntax WordExecution

/-- A cost model: the cost of an instruction that completes from a state. -/
abbrev CostModel := State → Instr → Nat

/-- A word state with a count. -/
abbrev Counted := State × Nat

/-- The registers, allowance and receipt of a counted state are its word state's. -/
def countedView : Structured.Machine Counted :=
  ⟨fun state => state.1.registers, fun state register value => (state.1.write register value, state.2),
    fun state => state.1.budget, fun state => state.1.spent,
    fun state spent => ({state.1 with spent}, state.2)⟩

/-- The counted step: the word step, adding the cost of an instruction that completes. -/
def countedStep (cost : CostModel) (state : Counted) (code : Instr) : Except ExitStatus Counted :=
  (instruction state.1 code).map fun after => (after, state.2 + cost state.1 code)

/-- The counted run of a statement. -/
def counted (cost : CostModel) (state : Counted) (statement : Stmt) : Structured.Flow Counted :=
  Structured.execute countedView (countedStep cost) state statement

theorem erase_morphism : Structured.Morphism countedView machineView Prod.fst :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- **Erasing the count gives the meaning.** For every cost model and every starting count, the
counted run, its count forgotten, is the run of the word profile. -/
theorem erase (cost : CostModel) (state : State) (count : Nat) (statement : Stmt) :
    (counted cost (state, count) statement).map Prod.fst = execute state statement :=
  (Structured.execute_map erase_morphism (countedStep cost) instruction id rfl
    (fun code => ⟨code, rfl, fun state => by
      simp only [countedStep]
      cases instruction state.1 code <;> rfl⟩)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) statement (state, count)).symm

/-- Adding to the count of a counted state. -/
def shift (extra : Nat) (state : Counted) : Counted := (state.1, state.2 + extra)

theorem shift_morphism (extra : Nat) : Structured.Morphism countedView countedView (shift extra) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- **Costs add.** A run started from a count adds that count to the cost of the run started
from zero. -/
theorem count_shift (cost : CostModel) (state : State) (count : Nat) (statement : Stmt) :
    counted cost (state, count) statement = (counted cost (state, 0) statement).map (shift count) := by
  have shifted := Structured.execute_map (shift_morphism count) (countedStep cost) (countedStep cost) id rfl
    (fun code => ⟨code, rfl, fun state => by
      simp only [countedStep, shift]
      cases instruction state.1 code with
      | error => rfl
      | ok after =>
        change Except.ok (after, state.2 + count + cost state.1 code) =
          Except.ok (after, state.2 + cost state.1 code + count)
        rw [Nat.add_right_comm]⟩)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) statement (state, 0)
  simpa [shift, counted] using shifted

/-! ## Two cost models -/

/-- **Mems**: one for each word of memory or of the frame that a completing instruction reads or
writes. -/
def mems : CostModel := fun _ code =>
  match code with
  | .load .. | .store .. | .loadFrame .. => 1
  | _ => 0

/-- The lines of `size` bytes that `width` bytes from `address` touch. -/
def touched (size address width : Nat) : Nat := (address + width - 1) / size - address / size + 1

/-- **Lines**: the memory lines of `size` bytes that a completing access touches. -/
def lines (size : Nat) : CostModel := fun state code =>
  match code with
  | .load _ width region _ pointer displacement | .store width region pointer displacement _ =>
    match (state.regions region).access? (state.registers pointer) displacement width.bytes with
    | some address => touched size address width.bytes
    | none => 0
  | _ => 0

namespace Controls

open WordExecution.Controls (start storeThenLoad)

def costOf : Structured.Flow Counted → Option (ExitStatus × Word × Nat)
  | .returned status payload state => some (status, payload, state.2)
  | .continuing _ => none

/-- Four loads of the word at `base`, by a counted loop over `v6` bounded by `v5`. -/
def loads : Stmt :=
  .seq (.instruction (.immediate .u64 5 4))
    (.seq (.counted 6 5 8#32 (.instruction (.load .u64 .word64 0 3 1 0))) (.ret .completed 3))

/-- A store of eight bytes at `base + 1` then a load at `base`: two mems, and three lines of
eight bytes, since the store crosses a line boundary. A loop of four loads: four mems. A load
past the region refuses and costs nothing. Every count erases to the plain outcome. -/
theorem counts :
    costOf (counted mems (start, 0) (storeThenLoad .word64 1 0)) =
        some (.completed, 0x2233445566778801, 2) ∧
      costOf (counted (lines 8) (start, 0) (storeThenLoad .word64 1 0)) =
        some (.completed, 0x2233445566778801, 3) ∧
      costOf (counted mems (start, 0) loads) = some (.completed, 0x0807060504030201, 4) ∧
      costOf (counted mems (start, 0)
        (.seq (.instruction (.load .u64 .word64 0 3 1 9)) (.ret .completed 3))) =
        some (.invalidInput, 3, 0) := by
  decide +kernel

end Controls

end Mettapedia.Machines.TIsa.MemoryCost
