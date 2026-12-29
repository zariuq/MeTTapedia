module

public import Mettapedia.Machines.ProducerSchedule
public import Mettapedia.Machines.ScopedAllowances

/-!
# What a scheduler must know about wake times

While a producer is asleep it may be woken by any of several timers.
At a scheduling point we deliver all timers due by the current tick, then
the ordinary producer order decides who runs. A failed trial, return to a
caller or replacement of a wait may install a new collection of timers.

One minimum suffices for the decision to stay idle. Delivering to named
producers requires one minimum per rank. These are exact quotients for
a single wake batch before service, without assumptions about arrival
order or unique timers. They do not predict the result of a race in the
presence of effects, or the duration of a physical time slice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TimedProducerSchedule

open ProducerSchedule ScopedAllowances

abbrev Timer := Nat × Option Nat

def times (ts : List Timer) (rank : Nat) : List (Option Nat) :=
  (ts.filter fun t => t.1 == rank).map Prod.snd

/-- An empty collection or only unbounded requests permits indefinite sleep. -/
def untilWake (ts : List Timer) : Option Nat := active (ts.map Prod.snd)

/-- A scan of timers, in any discovery order. -/
def notify (now : Nat) : List Timer → Pending → Pending
  | [], p => p
  | (_, none) :: ts, p => notify now ts p
  | (rank, some atTick) :: ts, p =>
      notify now ts (if atTick ≤ now then wake p rank else p)

theorem wake_rank (p : Pending) (i j : Nat) :
    i ∈ pendingRanks (wake p j) ↔ i ∈ pendingRanks p ∨ i = j := by
  unfold wake
  split <;> simp only [pendingRanks, Finset.mem_union, Finset.mem_insert] <;> tauto

theorem notify_valid (now : Nat) (ts : List Timer) {p : Pending} (ok : Valid p) :
    Valid (notify now ts p) ∧ (notify now ts p).cursor = p.cursor := by
  induction ts generalizing p with
  | nil => exact ⟨ok, rfl⟩
  | cons t ts ih =>
    obtain ⟨r, _ | d⟩ := t
    · exact ih ok
    rw [notify]
    split
    · obtain ⟨h, c⟩ := ih (wake_valid p r ok)
      exact ⟨h, c.trans (by unfold wake; split <;> rfl)⟩
    · exact ih ok

theorem notify_rank (now : Nat) (ts : List Timer) (p : Pending) (i : Nat) :
    i ∈ pendingRanks (notify now ts p) ↔
      i ∈ pendingRanks p ∨ ∃ d ≤ now, (i, some d) ∈ ts := by
  induction ts generalizing p with
  | nil => simp [notify]
  | cons t ts ih =>
    obtain ⟨r, _ | d⟩ := t
    · simp [notify, ih]
    rw [notify, ih]
    have head : (∃ t ≤ now, (i, some t) ∈ (r, some d) :: ts) ↔
        (i = r ∧ d ≤ now) ∨ ∃ t ≤ now, (i, some t) ∈ ts := by
      simp [and_or_left, exists_or, and_assoc, and_comm]
    rw [head]
    split
    · rw [wake_rank]
      tauto
    · tauto

/-- A rank is due just when the next tick would pass a bound. -/
theorem clear_iff (now i : Nat) (ts : List Timer) :
    Fits (times ts i) (now + 1) ↔ ¬ ∃ d ≤ now, (i, some d) ∈ ts := by
  have mem (d : Nat) : some d ∈ times ts i ↔ (i, some d) ∈ ts := by
    simp [times, List.mem_filter]
  simp only [Fits, mem]
  grind

theorem can_sleep (now : Nat) (ts : List Timer) :
    allows (untilWake ts) (now + 1) ↔ pendingRanks (notify now ts initial) = ∅ := by
  rw [untilWake, ← fits_iff, Finset.eq_empty_iff_forall_notMem]
  have empty : pendingRanks initial = ∅ := by simp [pendingRanks, initial]
  simp only [notify_rank, empty, Finset.notMem_empty, false_or]
  constructor
  · intro fit i due
    obtain ⟨d, le, present⟩ := due
    have ok := fit d (List.mem_map.mpr ⟨(i, some d), present, rfl⟩)
    omega
  · intro clear d present
    obtain ⟨⟨i, t⟩, h, rfl⟩ := List.mem_map.mp present
    exact Nat.lt_of_not_ge (fun le => clear i ⟨d, le, h⟩)

/-- A valid cursor uniquely partitions all pending ranks into two passes. -/
private theorem determined {p q : Pending} (hp : Valid p) (hq : Valid q)
    (cursor : p.cursor = q.cursor) (same : ∀ i, i ∈ pendingRanks p ↔ i ∈ pendingRanks q) :
    p = q := by
  simp only [pendingRanks, Finset.mem_union] at same
  have cur : p.current = q.current := by
    ext i
    grind [Valid]
  have late : p.later = q.later := by
    ext i
    grind [Valid]
  cases p; cases q
  congr

/-- Equality of every batch on every valid incoming frontier is exactly
equality of the earliest timer at each rank. -/
theorem batches_iff (ts us : List Timer) :
    (∀ now p, Valid p → notify now ts p = notify now us p) ↔
    ∀ i, active (times ts i) = active (times us i) := by
  constructor
  · intro h i
    apply (active_eq_iff _ _).mpr
    rintro (_ | now)
    · simp [Fits]
    rw [clear_iff, clear_iff]
    have atEmpty := congrArg (fun q => i ∈ pendingRanks q) (h now initial initial_valid)
    simpa [notify_rank, show pendingRanks initial = ∅ by simp [pendingRanks, initial]]
      using not_congr (iff_of_eq atEmpty)
  · intro same now p ok
    obtain ⟨ht, ct⟩ := notify_valid now ts ok
    obtain ⟨hu, cu⟩ := notify_valid now us ok
    apply determined ht hu (ct.trans cu.symm)
    intro i
    have clear := (active_eq_iff _ _).mp (same i) (now + 1)
    rw [clear_iff, clear_iff] at clear
    rw [notify_rank, notify_rank]
    exact or_congr Iff.rfl (not_iff_not.mp clear)

theorem notify_append (now : Nat) (ts us : List Timer) (p : Pending) :
    notify now (ts ++ us) p = notify now us (notify now ts p) := by
  induction ts generalizing p with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨r, _ | d⟩ := t <;> simp only [List.cons_append, notify, ih]

/-- At one scheduling point, sources may report in either order. -/
theorem notify_commutes (now : Nat) (ts us : List Timer) {p : Pending} (ok : Valid p) :
    notify now us (notify now ts p) = notify now ts (notify now us p) := by
  rw [← notify_append, ← notify_append]
  obtain ⟨ht, ct⟩ := notify_valid now (ts ++ us) ok
  obtain ⟨hu, cu⟩ := notify_valid now (us ++ ts) ok
  apply determined ht hu (ct.trans cu.symm)
  intro i
  simp only [notify_rank, List.mem_append, or_comm]

/-- One timer per rank realizes every vector of finite ticks and infinity. -/
def clocks {r b : Nat} (xs : Fin r → Fin (b + 2)) : List Timer :=
  List.ofFn fun i => (i.val, request (xs i))

theorem active_clocks {r b : Nat} (xs : Fin r → Fin (b + 2)) (i : Fin r) :
    active (times (clocks xs) i.val) = request (xs i) := by
  have mem (d : Nat) : (i.val, some d) ∈ clocks xs ↔ request (xs i) = some d := by
    simp only [clocks, List.mem_ofFn, Prod.mk.injEq]
    constructor
    · rintro ⟨j, h, v⟩
      exact Fin.ext h ▸ v
    · exact fun h => ⟨i, rfl, h⟩
  apply allows_ext
  rintro (_ | now)
  · simp [allows]
  rw [← fits_iff, clear_iff]
  simp only [mem, allows]
  grind

/-- An encoding observable at all ticks cannot discard the identity
of any sleeping rank. The count is attained by recording its first
deadline or infinity, for each rank. -/
theorem bit_capacity {r b bits : Nat} (save : List Timer → Fin bits → Bool)
    (sound : ∀ ts us, save ts = save us →
      ∀ now p, Valid p → notify now ts p = notify now us p) :
    (b + 2) ^ r ≤ 2 ^ bits := by
  have inj : Function.Injective (fun xs : Fin r → Fin (b + 2) => save (clocks xs)) := by
    intro xs ys same
    have eq := (batches_iff _ _).mp (sound _ _ same)
    funext i
    apply request_injective
    simpa only [active_clocks] using eq i.val
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

theorem equal_idle_different_work :
    untilWake [(0, some 1), (1, some 2)] = untilWake [(1, some 1), (0, some 2)] ∧
    notify 1 [(0, some 1), (1, some 2)] initial ≠
      notify 1 [(1, some 1), (0, some 2)] initial := by decide

end Mettapedia.Machines.TimedProducerSchedule
