module

public import Mettapedia.GSLT.Dynamics.EpochScopedSweep
public import Mathlib.Data.Fintype.Prod

/-!
# A bound over an allocating run

Opening a fresh epoch changes the current epoch and the inventory. Sweeping uses the holder
graph and its actual deletion queue. At the allocation-window boundary a request must either
sweep at an eligible point or wait without changing the universe. The byte bound includes
whole retained epochs, private storage, and mark slots including their tombstones.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep

open RollbackMarks SweepAccounting

variable {Address Owner Slot : Type} [DecidableEq Owner]

namespace Universe

def openEpoch (d : Universe Address Owner Slot) (next : Nat) (fresh : next ∉ d.inventory) :
    Universe Address Owner Slot where
  state := changeLoans d.state (rotate d.state.loans next)
  permanent := ⟨d.permanent.owners, d.permanent.epochs, d.permanent.live_exact, d.permanent.held_exact⟩
  owners := d.owners
  owners_exact := d.owners_exact
  inventory := next :: d.inventory
  distinct := List.nodup_cons.mpr ⟨fresh, d.distinct⟩

theorem openEpoch_step [DecidableEq Slot] (d : Universe Address Owner Slot) (next : Nat)
    (fresh : next ∉ d.inventory) (unused : next ∉ d.census.protected) (limit : Nat) :
    Step limit d.state (d.openEpoch next fresh).state :=
  .quiet d.state (.rotate _ next ((d.census.freeable_iff next).mpr unused))

def HoldersWithin (d : Universe Address Owner Slot) (holders perHolder : Nat) : Prop :=
  d.census.owners.card ≤ holders ∧ ∀ o ∈ d.census.owners, (d.census.epochs o).card ≤ perHolder

theorem sweep_footprint (d : Universe Address Owner Slot) {holders perHolder : Nat}
    (limited : d.HoldersWithin holders perHolder) : d.sweep.inventory.length ≤ 1 + holders * perHolder := by
  rw [← List.toFinset_card_of_nodup d.sweep.distinct, d.retained_exact]
  exact (d.census.kept_bound _ _ limited.2).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ limited.1) _)

end Universe

structure Window (Address Owner Slot : Type) [DecidableEq Owner] where
  domain : Universe Address Owner Slot
  sinceSweep : Nat

namespace Window

/-- `safePoint` records whether this universe is selected, quiescent, and guarded at the
proposed collection point. Refusal here is backpressure, not a partial open. -/
def tryOpen (window : Nat) (safePoint : Bool) (r : Window Address Owner Slot) (next : Nat) :
    Option (Window Address Owner Slot) :=
  if fresh : next ∉ r.domain.inventory then
    if next ∉ r.domain.census.protected then
      let opened := r.domain.openEpoch next fresh
      if r.sinceSweep + 1 < window then some ⟨opened, r.sinceSweep + 1⟩
      else if safePoint then some ⟨opened.sweep, 0⟩ else none
    else none
  else none

theorem refuses_an_unsafe_boundary (r : Window Address Owner Slot) (window next : Nat)
    (due : ¬ r.sinceSweep + 1 < window) : tryOpen window false r next = none := by
  simp [tryOpen, due]

def Bounded (window base : Nat) (r : Window Address Owner Slot) : Prop :=
  r.sinceSweep < window ∧ r.domain.inventory.length ≤ base + r.sinceSweep

/-- Before a due sweep starts, opening its final fresh epoch may use one more unit
than the bound on published states. -/
theorem open_peak {window base : Nat} {r : Window Address Owner Slot} (ok : Bounded window base r)
    (epoch : Nat) (fresh : epoch ∉ r.domain.inventory) :
    (r.domain.openEpoch epoch fresh).inventory.length ≤ base + window := by
  change r.domain.inventory.length + 1 ≤ base + window
  have since := ok.1
  have heap := ok.2
  omega

theorem tryOpen_bounded {window holders perHolder : Nat} {safePoint : Bool}
    {r next : Window Address Owner Slot} {epoch : Nat}
    (stored : tryOpen window safePoint r epoch = some next)
    (ok : Bounded window (1 + holders * perHolder) r)
    (limited : r.domain.HoldersWithin holders perHolder) :
    Bounded window (1 + holders * perHolder) next := by
  unfold tryOpen at stored
  split at stored
  next fresh =>
    split at stored
    · dsimp only at stored
      split at stored
      next room =>
        obtain rfl := Option.some.inj stored.symm
        exact ⟨room, by simpa [Universe.openEpoch, Nat.add_assoc] using Nat.add_le_add_right ok.2 1⟩
      · split at stored
        · obtain rfl := Option.some.inj stored.symm
          have bound : (r.domain.openEpoch epoch fresh).HoldersWithin holders perHolder := limited
          exact ⟨Nat.zero_lt_of_lt ok.1, by simpa using Universe.sweep_footprint _ bound⟩
        · cases stored
    · cases stored
  · cases stored

theorem tryOpen_sound [DecidableEq Slot] {window limit : Nat} {safePoint : Bool}
    {r next : Window Address Owner Slot} {epoch : Nat}
    (stored : tryOpen window safePoint r epoch = some next) (ok : Sound limit r.domain.state) :
    Sound limit next.domain.state := by
  unfold tryOpen at stored
  split at stored
  next fresh =>
    split at stored
    next unused =>
      have opened := (r.domain.openEpoch_step epoch fresh unused limit).sound ok
      dsimp only at stored
      split at stored
      · obtain rfl := Option.some.inj stored.symm
        exact opened
      · split at stored
        · obtain rfl := Option.some.inj stored.symm
          exact ((r.domain.openEpoch epoch fresh).sweep_step limit).sound opened
        · cases stored
    · cases stored
  · cases stored

/-- Opening and any due sweep leave the saved stacks and active-or-paused
holder set unchanged. Detachment and rollback are distinct transitions. -/
theorem tryOpen_keeps_holders {window : Nat} {safePoint : Bool}
    {r next : Window Address Owner Slot} {epoch : Nat} (stored : tryOpen window safePoint r epoch = some next) :
    next.domain.state.loans.frames = r.domain.state.loans.frames ∧
      next.domain.state.loans.heap.live = r.domain.state.loans.heap.live := by
  unfold tryOpen at stored
  split at stored
  · split at stored
    · dsimp only at stored
      split at stored
      · obtain rfl := Option.some.inj stored.symm
        exact ⟨rfl, rfl⟩
      · split at stored
        · obtain rfl := Option.some.inj stored.symm
          exact ⟨(reap_unchanged _ _).1, (reap_unchanged _ _).2.1⟩
        · cases stored
    · cases stored
  · cases stored

/-- Between successful allocations the machine can suspend, lend, resume or roll back.
Those transitions cannot knowingly allocate an epoch without charging the window. -/
inductive Advances [DecidableEq Slot] (limit window holders perHolder : Nat) :
    Window Address Owner Slot → Window Address Owner Slot → Prop where
  | allocate {r next} {epoch : Nat} {safePoint : Bool} :
      r.domain.HoldersWithin holders perHolder → tryOpen window safePoint r epoch = some next →
      Advances limit window holders perHolder r next
  | lifecycle {r next} : Step limit r.domain.state next.domain.state →
      next.sinceSweep = r.sinceSweep → next.domain.inventory = r.domain.inventory →
      Advances limit window holders perHolder r next

theorem run_bounded [DecidableEq Slot] {limit window holders perHolder : Nat} {r next : Window Address Owner Slot}
    (run : Relation.ReflTransGen (Advances limit window holders perHolder) r next)
    (ok : Sound limit r.domain.state) (bounded : Bounded window (1 + holders * perHolder) r) :
    Sound limit next.domain.state ∧ Bounded window (1 + holders * perHolder) next := by
  induction run with
  | refl => exact ⟨ok, bounded⟩
  | tail _ step ih =>
    rcases ih with ⟨sound, inv⟩
    cases step with
    | allocate limited opened => exact ⟨tryOpen_sound opened sound, tryOpen_bounded opened inv limited⟩
    | lifecycle transition clocks still =>
      exact ⟨transition.sound sound, clocks ▸ inv.1, by rw [clocks, still]; exact inv.2⟩

section Accounting

variable [Fintype Owner] [Fintype Slot]

def markSlots (r : Window Address Owner Slot) : Finset (Owner × Slot) :=
  Finset.univ.filter fun key => (r.domain.state.table.slots key).isSome

/-- An occupied slot may hold a tombstone. Its cost remains even when no mark is usable.
The registry is a fixed finite collection of slots; all its used slots are counted. -/
theorem mark_charge_le (r : Window Address Owner Slot) (charge : Owner × Slot → Nat) (maxMark : Nat)
    (marked : ∀ k ∈ r.markSlots, charge k ≤ maxMark) :
    (∑ k ∈ r.markSlots, charge k) ≤ (Fintype.card Owner * Fintype.card Slot) * maxMark := by
  calc
    _ ≤ ∑ _k ∈ r.markSlots, maxMark := Finset.sum_le_sum marked
    _ = r.markSlots.card * maxMark := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ r.markSlots)

/-- After any number of successful allocations and holder updates the charge depends on
the holder limits and the allocation window, not on the number of earlier openings. -/
theorem run_bytes [DecidableEq Slot] {limit window holders perHolder : Nat} {r next : Window Address Owner Slot}
    (run : Relation.ReflTransGen (Advances limit window holders perHolder) r next)
    (ok : Sound limit r.domain.state) (bounded : Bounded window (1 + holders * perHolder) r)
    (epochBytes : Nat → Nat) (markBytes : Owner × Slot → Nat)
    (privateBytes maxPrivate maxEpoch maxMark : Nat)
    (privateBound : privateBytes ≤ maxPrivate)
    (epochBound : ∀ e ∈ next.domain.inventory, epochBytes e ≤ maxEpoch)
    (markBound : ∀ k ∈ next.markSlots, markBytes k ≤ maxMark) :
    (∑ e ∈ next.domain.inventory.toFinset, epochBytes e) + privateBytes + (∑ k ∈ next.markSlots, markBytes k) ≤
      (1 + holders * perHolder + (window - 1)) * maxEpoch + maxPrivate +
        (Fintype.card Owner * Fintype.card Slot) * maxMark := by
  obtain ⟨cap, count⟩ := (run_bounded run ok bounded).2
  have fits : next.domain.inventory.length ≤ 1 + holders * perHolder + (window - 1) := by omega
  have epochs : (∑ e ∈ next.domain.inventory.toFinset, epochBytes e) ≤
      (1 + holders * perHolder + (window - 1)) * maxEpoch := by
    calc
      _ ≤ ∑ _e ∈ next.domain.inventory.toFinset, maxEpoch :=
        Finset.sum_le_sum fun e inside => epochBound e (List.mem_toFinset.mp inside)
      _ = next.domain.inventory.length * maxEpoch := by
        rw [Finset.sum_const, List.toFinset_card_of_nodup next.domain.distinct, Nat.nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ fits
  exact Nat.add_le_add (Nat.add_le_add epochs privateBound) (next.mark_charge_le markBytes _ markBound)

end Accounting
end Window

end Mettapedia.GSLT.Dynamics.EpochReclamation.LoanFrames.ScopedSweep
