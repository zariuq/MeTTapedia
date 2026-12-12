module

public import Mettapedia.GSLT.Dynamics.EpochSweepAccounting

/-! One suspended root can pin a whole old epoch through arbitrarily many closes. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.EpochReclamation.SweepAccounting.Examples

open Mettapedia.GSLT.Dynamics.StoreReachability (Reach)

def seed : Heap Bool Bool where
  region c := if c then .epoch 1 else .static
  pointsTo _ _ := False
  staticRoot _ := False
  slot c := c = true
  ownerRoot _ _ := False
  live owner := owner = true
  current := 1
  holds _ _ := False

theorem seed_wf : seed.WellFormed where
  staticClosed edge _ := edge.elim
  epochClosed edge _ := edge.elim
  staticRoots root := root.elim
  slotsCurrent found := by change _ = true at found; simp [seed, found]
  ownerRoots _ root := root.elim
  ownedBounded edge _ := edge.elim

/-- A normal read, followed by any number of subsequent closes while the reader is suspended. -/
def round (elapsed : Nat) : Heap Bool Bool := (seed.read true true).close (elapsed + 2)

theorem next_close (elapsed : Nat) : (round elapsed).close (elapsed + 3) = round (elapsed + 1) := rfl

theorem round_wf (elapsed : Nat) : (round elapsed).WellFormed :=
  Heap.close_wellFormed (Heap.read_wellFormed seed_wf (o := true) (s := true) rfl) _

def census (elapsed : Nat) : Census (round elapsed) where
  owners := {true}
  epochs := fun _ => {1}
  live_exact owner := by simp [round, seed, Heap.read, Heap.close]
  held_exact owner member epoch := by
    have same : owner = true := Finset.mem_singleton.mp member
    subst owner
    simp [round, seed, Heap.read, Heap.close]

def allocated (elapsed : Nat) : List Nat := List.range (elapsed + 3)

theorem protected_exact (elapsed : Nat) : (census elapsed).protected = {elapsed + 2, 1} := by
  ext epoch
  simp [Census.protected, census, round, Heap.close]

theorem keeps_two_epochs (elapsed : Nat) : (census elapsed).kept (allocated elapsed).toFinset = {elapsed + 2, 1} := by
  unfold Census.kept
  rw [protected_exact]
  apply Finset.inter_eq_right.mpr
  intro epoch member
  simp [allocated] at member ⊢
  omega

theorem one_reachable_cell (elapsed : Nat) (cell : Bool) : Reach (round elapsed).store cell ↔ cell = true := by
  constructor
  · intro reached
    cases reached with
    | root root => simpa [Heap.store, round, seed, Heap.read, Heap.close] using root
    | step _ through => exact through.elim
  · intro selected
    subst cell
    exact .root (.inr (.inr ⟨true, rfl, .inr ⟨rfl, rfl⟩⟩))

/-- Removing dead epochs cannot turn the suspended reader's root into a dangling reference. -/
theorem root_survives_full_sweep (elapsed : Nat) :
    Reach ((census elapsed).swept (allocated elapsed)).store true :=
  ((census elapsed).swept_safe (allocated elapsed) (round_wf elapsed)).2 true |>.mpr
    ((one_reachable_cell elapsed true).mpr rfl)

/-- The size of the one protected unit can be arbitrarily larger than the root count. -/
theorem charged_whole_unit (elapsed whole : Nat) :
    (∑ epoch ∈ (census elapsed).kept (allocated elapsed).toFinset, if epoch = 1 then whole else 0) = whole := by
  rw [keeps_two_epochs]
  have ne : elapsed + 2 ≠ 1 := by omega
  rw [Finset.sum_insert (by simp [ne]), Finset.sum_singleton]
  simp [ne]

def afterExit (elapsed : Nat) : Census ((round elapsed).exit true) where
  owners := ∅
  epochs := fun _ => ∅
  live_exact owner := by simp [round, seed, Heap.read, Heap.close, Heap.exit]
  held_exact owner member := by cases member

theorem release_drops_the_old_charge (elapsed : Nat) : 1 ∉ (afterExit elapsed).kept (allocated elapsed).toFinset := by
  apply (afterExit elapsed).released_is_not_kept
  · change 1 ≠ elapsed + 2
    omega
  · intro owner live _
    have listed := ((afterExit elapsed).live_exact owner).mpr live
    cases listed

end Mettapedia.GSLT.Dynamics.EpochReclamation.SweepAccounting.Examples
