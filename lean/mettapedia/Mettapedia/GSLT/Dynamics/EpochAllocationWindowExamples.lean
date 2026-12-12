module

public import Mettapedia.GSLT.Dynamics.EpochAllocationWindow
public import Mettapedia.GSLT.Dynamics.EpochScopedSweepExamples

/-! An allocating loop keeps the saved epoch and a rolled-forward loan, but sweeps every
superseded current epoch. The length of the run is arbitrary. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep.Examples

open SweepAccounting RollbackMarks

abbrev Clock := Window Cell Bool Bool

def first : Clock := ⟨{ before with inventory := [2, 0, 1], distinct := by decide }, 0⟩

def borrowedLoop : Nat → Clock
  | 0 => first
  | n + 1 => let prior := borrowedLoop n; (prior.tryOpen 1 true (n + 3)).getD prior

structure Shape (elapsed : Nat) (clock : Clock) : Prop where
  active : clock.domain.state.loans.heap.current = elapsed + 2
  allocated : clock.domain.inventory = [elapsed + 2, 0, 1]
  owners : clock.domain.census.owners = {true}
  pinned : clock.domain.census.epochs true = {0, 1}
  noWindow : clock.sinceSweep = 0

private theorem protected_eq {d : Universe Cell Bool Bool} (current : Nat)
    (active : d.state.loans.heap.current = current) (owners : d.census.owners = {true})
    (pinned : d.census.epochs true = {0, 1}) : d.census.protected = {current, 0, 1} := by
  unfold Census.protected
  change insert d.state.loans.heap.current (d.census.owners.biUnion d.census.epochs) = _
  rw [active, owners, Finset.singleton_biUnion, pinned]

theorem next_tick (n : Nat) (old : Shape n (borrowedLoop n)) :
    Shape (n + 1) (borrowedLoop (n + 1)) ∧
    Window.Advances 2 1 1 2 (borrowedLoop n) (borrowedLoop (n + 1)) := by
  let prior := borrowedLoop n
  have fresh : n + 3 ∉ prior.domain.inventory := by
    change n + 3 ∉ (borrowedLoop n).domain.inventory
    rw [old.allocated]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  have unused : n + 3 ∉ prior.domain.census.protected := by
    rw [protected_eq (n + 2) old.active old.owners old.pinned]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  let opened := prior.domain.openEpoch (n + 3) fresh
  let finish : Clock := ⟨opened.sweep, 0⟩
  have executed : prior.tryOpen 1 true (n + 3) = some finish := by
    simp [Window.tryOpen, fresh, unused, show prior.sinceSweep = 0 from old.noWindow, finish, opened]
  have computed : borrowedLoop (n + 1) = finish := by
    rw [borrowedLoop]
    change (prior.tryOpen 1 true (n + 3)).getD prior = _
    rw [executed]
    rfl
  have afterOpen : opened.census.protected = {n + 3, 0, 1} :=
    protected_eq (n + 3) rfl old.owners old.pinned
  have cooled : opened.sweep.inventory = [n + 3, 0, 1] := by
    change opened.inventory.filter (fun epoch => decide (epoch ∈ opened.census.protected)) = _
    have oldInventory : opened.inventory = (n + 3) :: [n + 2, 0, 1] := congrArg (List.cons (n + 3)) old.allocated
    rw [oldInventory, afterOpen]
    have greaterOne : n + 2 ≠ 1 := by omega
    simp [greaterOne]
  obtain ⟨owners, epochs, epoch⟩ := opened.sweep_census
  have within : prior.domain.HoldersWithin 1 2 := by
    constructor
    · change (borrowedLoop n).domain.census.owners.card ≤ 1
      simp [old.owners]
    · intro o seen
      have inSingle : o ∈ ({true} : Finset Bool) := old.owners ▸ seen
      obtain rfl := Finset.mem_singleton.mp inSingle
      rw [show prior.domain.census.epochs true = {0, 1} from old.pinned]
      decide
  rw [computed]
  exact ⟨⟨epoch, cooled, owners.trans old.owners, (congrFun epochs true).trans old.pinned, rfl⟩,
    .allocate within executed⟩

private theorem loop_shape (n : Nat) : Shape n (borrowedLoop n) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, by decide +kernel, rfl⟩
  | succ n prior => exact (next_tick n prior).1

theorem loop_runs (n : Nat) : Relation.ReflTransGen (Window.Advances 2 1 1 2) first (borrowedLoop n) := by
  induction n with
  | zero => exact .refl
  | succ n prior => exact .tail prior (next_tick n (loop_shape n)).2

theorem retained_three_after_any_number_of_steps (n : Nat) :
    (borrowedLoop n).domain.inventory = [n + 2, 0, 1] := (loop_shape n).allocated

theorem unsafe_request_does_not_extend_the_run (n : Nat) :
    (borrowedLoop n).tryOpen 1 false (n + 3) = none :=
  Window.refuses_an_unsafe_boundary _ _ _ (by rw [(loop_shape n).noWindow]; decide)

theorem loop_is_safe (n : Nat) : Sound 2 (borrowedLoop n).domain.state :=
  (Window.run_bounded (loop_runs n) before_sound (⟨by decide, by decide⟩ : Window.Bounded 1 3 first)).1

theorem loop_origin (n : Nat) : ∃ initial : Window Cell Bool Bool,
    Relation.ReflTransGen (Window.Advances 2 1 1 2) initial (borrowedLoop n) ∧
      Sound 2 initial.domain.state ∧ Window.Bounded 1 3 initial :=
  ⟨first, loop_runs n, before_sound, ⟨by decide, by decide⟩⟩

theorem loop_keeps_holders (n : Nat) :
    (borrowedLoop n).domain.state.loans.frames = before.state.loans.frames ∧
      (borrowedLoop n).domain.state.loans.heap.live = before.state.loans.heap.live := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [borrowedLoop]
    cases opened : (borrowedLoop n).tryOpen 1 true (n + 3) with
    | none => exact ih
    | some next =>
      obtain ⟨frames, live⟩ := Window.tryOpen_keeps_holders opened
      exact ⟨frames.trans ih.1, live.trans ih.2⟩

theorem loan_owner_is_listed (n : Nat) : true ∈ (borrowedLoop n).domain.census.owners := by
  rw [(loop_shape n).owners]
  exact Finset.mem_singleton_self _

/-- A two-open window permits one allocation before a safe point is needed. The next
request at the deadline must wait, or actually free both superseded current epochs. -/
theorem a_window_carries_one_allocation_but_not_two :
    ∃ warm : Clock,
      first.tryOpen 2 false 3 = some warm ∧ warm.domain.inventory = [3, 2, 0, 1] ∧
      warm.tryOpen 2 false 4 = none ∧
      ((warm.tryOpen 2 true 4).map fun r => r.domain.inventory) = some [4, 0, 1] := by
  refine ⟨⟨first.domain.openEpoch 3 (by decide), 1⟩, rfl, rfl, rfl, rfl⟩

end Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep.Examples
