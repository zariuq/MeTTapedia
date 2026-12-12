module

public import Mettapedia.Machines.CellHeapHeldAnswers

/-!
# Allocation windows measured from major collection

A major checkpoint accounts for its reachable mutable cells. Give a trial
an explicit allocation allowance against that baseline. A rejected trial
does no work; an admitted abandoned trial restores its entry frontier and
live contents. Consequently repeating abandoned trials cannot accumulate
occupied cells. An observer's detached cells are charged separately.

This measures occupied semantic cells, not heaps retained by a compiler,
undo bytes, or peak allocator overhead during a move.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapHeadroom

open OrderedCellHeap CellHeapTrail CellHeapReachability CellHeapCollection CellHeapHeldAnswers

variable {Label : Type} {Term : Type*}

def allocation : LocalAction Term → Nat
  | .allocate => 1
  | .write _ _ | .compress _ => 0

def charge (program : List (LocalAction Term)) : Nat := (program.map allocation).sum

theorem charge_append (earlier later : List (LocalAction Term)) :
    charge (earlier ++ later) = charge earlier + charge later := by simp [charge]

theorem prefix_charge {earlier full : List (LocalAction Term)} (included : earlier <+: full) :
    charge earlier ≤ charge full := by
  obtain ⟨later, rfl⟩ := included
  rw [charge_append]
  exact Nat.le_add_right _ _

theorem perform_frontier (machine : Machine Term) (action : LocalAction Term) :
    (machine.perform action).heap.top = machine.heap.top + allocation action := by
  cases action <;> simp [Machine.perform, Machine.allocate, allocation]

theorem program_frontier (machine : Machine Term) (actions : List (LocalAction Term)) :
    (machine.performAll actions).heap.top = machine.heap.top + charge actions := by
  induction actions generalizing machine with
  | nil => rfl
  | cons first rest ih =>
    change ((machine.perform first).performAll rest).heap.top = machine.heap.top + charge (first :: rest)
    rw [ih, perform_frontier]
    simp [charge, Nat.add_assoc]

def heldCells (holders : List (Holder Label)) : Nat := (holders.map (fun holder => holder.cells.length)).sum

def occupied (state : Owned Label) : Nat := state.machine.heap.top + heldCells state.holders

def allowance (multiple spare live : Nat) : Nat := multiple * live + spare

/-- Reserve a trial from an allocation window, then execute and abandon it
at its entered choice. Refusal leaves the input available to the caller. -/
def tryAbandoned (limit : Nat) (state : Owned Label) (actions : List (LocalAction (TermNode Label))) :
    Option (Owned Label) :=
  if charge actions ≤ limit then
    ((state.machine.push.performAll actions).backtrackTo 0).map fun after => ⟨after, state.holders⟩
  else none

theorem refused_trial (limit : Nat) (state : Owned Label) (actions : List (LocalAction (TermNode Label)))
    (exceeded : limit < charge actions) : tryAbandoned limit state actions = none :=
  ite_eq_right (Nat.not_le_of_gt exceeded)

theorem accepted_trial_restores (limit : Nat) (state : Owned Label)
    (actions : List (LocalAction (TermNode Label))) (within : charge actions ≤ limit) :
    ∃ after, tryAbandoned limit state actions = some after ∧
      after.holders = state.holders ∧ after.machine.choices = state.machine.choices ∧
      after.machine.heap.top = state.machine.heap.top ∧
      ∀ slot, after.machine.heap.read slot = state.machine.heap.read slot := by
  obtain ⟨after, finishes, choices, frontier, reads⟩ := backtrack_interval_exact state.machine actions
  refine ⟨⟨after, state.holders⟩, ?_, rfl, choices, frontier, reads⟩
  simp only [tryAbandoned, ite_eq_left within, finishes, Option.map_some]

def repeatAbandoned (limit : Nat) (state : Owned Label) :
    List (List (LocalAction (TermNode Label))) → Option (Owned Label)
  | [] => some state
  | branch :: rest => (tryAbandoned limit state branch).bind fun next => repeatAbandoned limit next rest

/-- No bound on the number of abandoned branches is needed. All admitted
branches finish and their final frontier, holders and live cells are exact. -/
theorem loop_restores (limit : Nat) (state : Owned Label)
    (branches : List (List (LocalAction (TermNode Label))))
    (fits : ∀ branch ∈ branches, charge branch ≤ limit) :
    ∃ after, repeatAbandoned limit state branches = some after ∧
      after.holders = state.holders ∧ after.machine.choices = state.machine.choices ∧
      after.machine.heap.top = state.machine.heap.top ∧
      ∀ slot, after.machine.heap.read slot = state.machine.heap.read slot := by
  induction branches generalizing state with
  | nil => exact ⟨state, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | cons branch rest ih =>
    obtain ⟨next, ran, held, choices, frontier, reads⟩ :=
      accepted_trial_restores limit state branch (fits branch List.mem_cons_self)
    obtain ⟨after, finished, kept, stack, top, equal⟩ := ih next
      (fun later member => fits later (List.mem_cons_of_mem _ member))
    refine ⟨after, ?_, kept.trans held, stack.trans choices, top.trans frontier, fun slot => (equal slot).trans (reads slot)⟩
    simp only [repeatAbandoned, ran]
    exact finished

/-- Once the major checkpoint has been established, every prefix of an
admitted trial is within its allocation allowance. The retained holder
budget is charged from the actual independent copies at that prefix. -/
theorem major_window_peak (state : Generations (TermNode Label)) (roots : Roots)
    (full first : List (LocalAction (TermNode Label))) (included : first <+: full)
    (multiple spare : Nat) (holders : List (Holder Label))
    (fits : charge full ≤ allowance multiple spare (Mode.major.retained state roots).card) :
    let packed := (collect .major state roots).state.machine
    occupied ⟨packed.push.performAll first, holders⟩ ≤
      (multiple + 1) * (Mode.major.retained state roots).card + spare + heldCells holders := by
  simp only [occupied, program_frontier, Machine.push, collect_frontier]
  have bound := Nat.le_trans (prefix_charge included) fits
  unfold allowance at bound
  rw [Nat.add_mul, Nat.one_mul]
  omega

namespace Examples

def initial : Owned Nat := ⟨⟨Heap.empty.allocate, []⟩, []⟩
def branch : List (LocalAction (TermNode Nat)) := [.allocate, .write 0 (.value ⟨10, []⟩), .allocate]

theorem two_reserved_allocations_can_be_reused_by_each_branch :
    (repeatAbandoned 2 initial [branch, branch, branch]).map occupied = some 1 := rfl

theorem a_branch_cannot_allocate_past_its_window : tryAbandoned 1 initial branch = none := rfl

end Examples

#print axioms program_frontier
#print axioms accepted_trial_restores
#print axioms loop_restores
#print axioms major_window_peak
#print axioms Examples.two_reserved_allocations_can_be_reused_by_each_branch
#print axioms Examples.a_branch_cannot_allocate_past_its_window

end Mettapedia.Machines.CellHeapHeadroom
