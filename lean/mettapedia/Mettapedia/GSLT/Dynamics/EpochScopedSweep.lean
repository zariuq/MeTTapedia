module

public import Mettapedia.GSLT.Dynamics.EpochRollbackLifetime
public import Mettapedia.Machines.ScopedCollectionBoundary

/-!
# Scoped sweeps of the holder graph

The activation roots of an allocation universe are its current epoch and the obligations
of every live holder, including suspended holders and loans. An eligible sweep performs the
same queue of deletions in that universe's graph and in its allocation inventory.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep

open SweepAccounting RollbackMarks
open Mettapedia.GSLT.Dynamics.StoreReachability (Reach)
open Mettapedia.Machines

variable {Address Owner Slot U : Type} [DecidableEq Owner] [DecidableEq Slot] [DecidableEq U]

/-- The list enumerations are supplied by the universe. In particular a sweep never needs
to choose an order on owners or to enumerate all possible epoch names. -/
structure Universe (Address Owner Slot : Type) [DecidableEq Owner] where
  state : Guarded Address Owner Slot
  permanent : Census state.loans.heap
  owners : List Owner
  owners_exact : owners.toFinset = permanent.owners
  inventory : List Nat
  distinct : inventory.Nodup

namespace Universe

def census (d : Universe Address Owner Slot) : Census d.state.loans.visible := d.state.loans.census d.permanent

def activations (d : Universe Address Owner Slot) : List (NestedSafePoints.Activation Nat) :=
  ⟨{d.state.loans.heap.current}, ∅⟩ :: d.owners.map fun owner => ⟨d.census.epochs owner, ∅⟩

private theorem union_activations (epochs : Owner → Finset Nat) (owners : List Owner) :
    NestedSafePoints.roots (owners.map fun o => ⟨epochs o, ∅⟩) = owners.toFinset.biUnion epochs := by
  induction owners with
  | nil => simp [NestedSafePoints.roots]
  | cons o rest ih => simp [NestedSafePoints.roots, ih, Finset.biUnion_insert]

omit [DecidableEq Slot] in
theorem roots_exact (d : Universe Address Owner Slot) : NestedSafePoints.roots d.activations = d.census.protected := by
  rw [activations, NestedSafePoints.roots, union_activations, d.owners_exact]
  simp [Census.protected, census, LoanFrames.State.census, LoanFrames.State.visible, Finset.singleton_union]

def queue (d : Universe Address Owner Slot) : List Nat := d.census.queue d.inventory

omit [DecidableEq Slot] in
theorem queue_safe (d : Universe Address Owner Slot) : ∀ e ∈ d.queue, d.state.loans.visible.Freeable e :=
  fun e found => ((d.census.queue_exact d.inventory e).mp found).2

omit [DecidableEq Slot] in
theorem queue_distinct (d : Universe Address Owner Slot) : d.queue.Nodup := d.census.queue_distinct d.distinct

def reapedCensus {state : LoanFrames.State Address Owner} (permanent : Census state.heap)
    (queue : List Nat) : Census (state.reap queue).heap where
  owners := permanent.owners
  epochs := permanent.epochs
  live_exact := by simpa only [(reap_unchanged state queue).2.1] using permanent.live_exact
  held_exact := by simpa only [(reap_unchanged state queue).2.2.1] using permanent.held_exact

def sweep (d : Universe Address Owner Slot) : Universe Address Owner Slot where
  state := changeLoans d.state (d.state.loans.reap d.queue)
  permanent := reapedCensus d.permanent d.queue
  owners := d.owners
  owners_exact := d.owners_exact
  inventory := d.inventory.filter fun epoch => decide (epoch ∈ d.census.protected)
  distinct := d.distinct.filter _

omit [DecidableEq Slot] in
theorem retained_exact (d : Universe Address Owner Slot) :
    d.sweep.inventory.toFinset = d.census.kept d.inventory.toFinset := by
  ext e
  simp [sweep, Census.kept]

omit [DecidableEq Slot] in
theorem sweep_census (d : Universe Address Owner Slot) :
    d.sweep.census.owners = d.census.owners ∧ d.sweep.census.epochs = d.census.epochs ∧
    d.sweep.state.loans.heap.current = d.state.loans.heap.current := by
  obtain ⟨frames, _, _, clock⟩ := reap_unchanged d.state.loans d.queue
  refine ⟨rfl, ?_, clock⟩
  simp only [census, sweep, LoanFrames.State.census, changeLoans, reapedCensus, frames]

theorem sweep_step (d : Universe Address Owner Slot) (limit : Nat) : Step limit d.state d.sweep.state :=
  .quiet d.state (.reap _ d.queue d.queue_safe)

theorem sweep_safe (d : Universe Address Owner Slot) {limit : Nat} (ok : Sound limit d.state) :
    Sound limit d.sweep.state ∧
    ∀ c, Reach d.sweep.state.loans.visible.store c ↔ Reach d.state.loans.visible.store c :=
  ⟨(d.sweep_step limit).sound ok, (d.state.loans.reap_safe d.queue ok.loans d.queue_safe).2⟩

omit [DecidableEq Slot] in
/-- Once the last obligation to a retired unit has gone, the next sweep queues its deletion
once and does not retain its allocation charge. -/
theorem released (d : Universe Address Owner Slot) {e : Nat} (resident : e ∈ d.inventory)
    (free : d.state.loans.visible.Freeable e) : e ∈ d.queue ∧ e ∉ d.sweep.inventory := by
  refine ⟨(d.census.queue_exact d.inventory e).mpr ⟨resident, free⟩, ?_⟩
  exact fun kept => (d.census.freeable_iff e).mp free (by simpa [sweep, resident] using kept)

end Universe

/-- Run an actual sweep only in the active allocation universe. The guard concerns a
quiescent snapshot of the entire holder census; a shared logical space need not allocate here. -/
def offer (active : Option U) (quiet guarded : Bool) (target : U)
    (world : U → Universe Address Owner Slot) : U → Universe Address Owner Slot :=
  if active = some target ∧ quiet = true ∧ guarded = true then
    Function.update world target (world target).sweep
  else world

omit [DecidableEq Slot] in
theorem refused_unchanged (active : Option U) (quiet guarded : Bool) (target : U)
    (world : U → Universe Address Owner Slot) (refused : ¬ (active = some target ∧ quiet = true ∧ guarded = true)) :
    offer active quiet guarded target world = world := by simp [offer, refused]

omit [DecidableEq Slot] in
theorem other_universe_unchanged (active : Option U) (quiet guarded : Bool) (target other : U)
    (world : U → Universe Address Owner Slot) (different : other ≠ target) :
    offer active quiet guarded target world other = world other := by
  simp only [offer]
  split_ifs <;> simp [Function.update_of_ne different]

omit [DecidableEq Slot] in
/-- The original activation collector is exactly the inventory projection of the scoped
graph operation. It counts protected epochs, not just addresses of visible roots. -/
theorem offer_projection (active : Option U) (quiet guarded : Bool) (target : U)
    (world : U → Universe Address Owner Slot) :
    (fun u => (offer active quiet guarded target world u).inventory.toFinset) =
    ScopedCollectionBoundary.offer NestedSafePoints.rootsOnly active quiet guarded target
      (fun u => (world u).activations) (fun u => (world u).inventory.toFinset) := by
  funext u
  by_cases granted : active = some target ∧ quiet = true ∧ guarded = true
  · by_cases same : u = target
    · subst u
      rw [offer, if_pos granted, Function.update_self, Universe.retained_exact,
        ScopedCollectionBoundary.offer, if_pos granted, Function.update_self]
      change (world target).census.kept _ =
        (world target).inventory.toFinset.filter (· ∈ NestedSafePoints.roots (world target).activations)
      rw [Universe.roots_exact]
      ext epoch
      simp [Census.kept]
    · simp [offer, ScopedCollectionBoundary.offer, granted, Function.update_of_ne same]
  · simp [offer, ScopedCollectionBoundary.offer, granted]

theorem admitted_keeps_reach (target : U) (world : U → Universe Address Owner Slot)
    {limit : Nat} (ok : Sound limit (world target).state) :
    let next := offer (some target) true true target world target
    Sound limit next.state ∧
      ∀ c, Reach next.state.loans.visible.store c ↔ Reach (world target).state.loans.visible.store c := by
  simpa [offer] using (world target).sweep_safe ok

omit [DecidableEq Slot] in
theorem admitted_releases (target : U) (world : U → Universe Address Owner Slot) {e : Nat}
    (resident : e ∈ (world target).inventory) (free : (world target).state.loans.visible.Freeable e) :
    e ∈ (world target).queue ∧ e ∉ (offer (some target) true true target world target).inventory := by
  simpa [offer] using (world target).released resident free

end Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep
