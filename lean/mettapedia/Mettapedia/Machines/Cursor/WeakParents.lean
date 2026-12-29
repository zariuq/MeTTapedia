module

public import Mettapedia.Machines.ParentSiblings

/-!
# Weak parents across changes in the collected region

An append operation records stores to older cells only. A later
collection can preserve a newly allocated child without preserving
its parent. The earlier log covers the prefix of cells. Visiting the
surviving suffix as well covers both sources of weak links.

The boundary for recording *writes to a cell* and the set of parent
values reclaimable under a mark play different roles. Neither needs
to be reconstructed from the other.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.WeakParents

open Mettapedia.Machines.ParentIndex
open Mettapedia.Machines.ParentIndex.Siblings

universe u v
variable {K : Type u} {V : Type v}
  (t : Index K V Nat) (recent : V → Bool) (bound : Nat) (log : Nat → Bool)

/-- A write barrier on a prefix. A logged cell may have changed again. -/
def Recorded : Prop :=
  ∀ i, i < bound → ∀ k v, t.child i = .occupied k v → recent v → log i

def visit (i : Nat) : Bool := log i || decide (bound ≤ i)

/-- Cell zero can be an ordinary site here. A missing log is represented
by a barrier of width zero, which scans the entire domain. -/
theorem full : Recorded t recent 0 log := by
  intro i h
  exact False.elim (Nat.not_lt_zero i h)

theorem covered (recorded : Recorded t recent bound log) {i : Nat} {k : K} {v : V}
    (cell : t.child i = .occupied k v) (young : recent v) :
    visit bound log i := by
  by_cases lt : i < bound
  · simp [visit, recorded i lt k v cell young]
  · simp [visit, Nat.le_of_not_gt lt]

/-- A write may conservatively log an unchanged site. -/
def note (site : Option Nat) (i : Nat) : Bool :=
  log i || decide (i < bound ∧ site = some i)

theorem put_recorded [DecidableEq K] (recorded : Recorded t recent bound log)
    (route : K → Option Nat) (key : K) (value : V) :
    Recorded (put route t key value) recent bound (note bound log (route key)) := by
  intro i lt k v cell young
  by_cases h : route key = some i
  · simp [note, lt, h]
  · have old : t.child i = .occupied k v := by
      cases site : route key with
      | none => simpa [put, site] using cell
      | some a =>
        have ne : i ≠ a := by rintro rfl; exact h site
        cases atSite : t.child a with
        | occupied other prior =>
          by_cases eq : other = key <;> simpa [put, site, atSite, ne, eq] using cell
        | _ => simpa [put, site, atSite, ne] using cell
    simp [note, recorded i lt k v old young]

variable (flag : Nat → Bool) (keep : V → Bool)

/-- The side index has its own liveness pass. Visiting a cell tests
only its direct link, never its siblings. -/
def partialSweep (inspect : Nat → Bool) : Index K V Nat where
  child i := if inspect i then sweep keep (flag i) (t.child i) else t.child i
  overflow k := (t.overflow k).filter keep

theorem occupied (recorded : Recorded t recent bound log)
    (old : ∀ v, recent v = false → keep v) {i : Nat} {k : K} {v : V} :
    (partialSweep t flag keep (visit bound log)).child i = .occupied k v ↔
      t.child i = .occupied k v ∧ keep v := by
  unfold partialSweep
  simp only
  split
  · exact sweep_occupied keep _
  · rename_i skipped
    refine ⟨fun h => ⟨h, old v ?_⟩, And.left⟩
    cases hv : recent v with
    | false => rfl
    | true => exact False.elim (skipped (covered t recent bound log recorded h hv))

/-- The extra sites visited on the suffix do not change resource
identity. A skipped tombstone can remain a tombstone. -/
theorem valid [DecidableEq K] (route : K → Option Nat)
    (h : Valid route t flag) (recorded : Recorded t recent bound log)
    (old : ∀ v, recent v = false → keep v) :
    Valid route (partialSweep t flag keep (visit bound log)) flag := by
  refine ⟨?_, ?_, ?_⟩
  · rintro k ⟨i, atSite, vacant⟩
    have same : (collect t flag keep).child i = .unused := by
      simp only [partialSweep] at vacant
      split at vacant
      · exact vacant
      · simp [collect, vacant, sweep]
    exact (valid_collect route t flag keep h).sound k ⟨i, atSite, same⟩
  · intro i k v cell
    obtain ⟨before, _⟩ := (occupied t recent bound log flag keep recorded old).mp cell
    obtain ⟨site, free⟩ := h.separate i k v before
    exact ⟨site, by simp [partialSweep, free]⟩
  · intro k i v site entry
    exact h.covers k i v site (Option.filter_eq_some_iff.mp entry).1

theorem read [DecidableEq K] (route : K → Option Nat)
    (h : Valid route t flag) (recorded : Recorded t recent bound log)
    (old : ∀ v, recent v = false → keep v) (k : K) :
    probe route (partialSweep t flag keep (visit bound log)) k =
      (probe route t k).filter keep := by
  rw [(probe_iff route _).mpr (valid t recent bound log flag keep route h recorded old).sound,
    (probe_iff route t).mpr h.sound, ← lookup_collect route t flag keep h.separate k]
  cases site : route k with
  | none => simp [lookup, partialSweep, collect, site]
  | some i =>
    cases cell : t.child i with
    | occupied q v =>
      cases live : keep v with
      | true => simp [lookup, partialSweep, collect, cell, site, sweep, live]
      | false =>
        have young : recent v := by
          cases hv : recent v with
          | true => rfl
          | false => exact False.elim (by simpa [live] using old v hv)
        have hit := covered t recent bound log recorded cell young
        simp [lookup, partialSweep, collect, site, hit]
    | _ => cases bit : flag i <;> cases hit : visit bound log i <;>
        simp [lookup, partialSweep, collect, cell, site, sweep, clear, bit, hit]

/-- Carry just those visited links whose parents are still eligible
for the next sweep. The next write barrier may be wider. -/
def survivors (i : Nat) : Bool :=
  visit bound log i && match t.child i with
    | .occupied _ v => recent v && keep v
    | _ => false

theorem recorded_again (recorded : Recorded t recent bound log)
    (old : ∀ v, recent v = false → keep v) (next : Nat) :
    Recorded (partialSweep t flag keep (visit bound log)) recent next
      (survivors t recent bound log keep) := by
  intro i _ k v cell young
  have before := (occupied t recent bound log flag keep recorded old).mp cell
  simp [survivors, before.1, before.2, young, covered t recent bound log recorded before.1 young]

open Mettapedia.Machines.ParentIndex.Siblings.Examples

/-- Child 1 was created past a protected prefix. Its first parent dies.
A log-only collector reports the dead parent, and a full scan would
also have to retain the second parent's identity. -/
theorem unlogged :
    let stale := partialSweep two hints dropFirst (fun _ => false)
    let fresh := partialSweep two hints dropFirst (visit 1 (fun _ => false))
    probe one stale 2 = some 3 ∧ probe one fresh 2 = none ∧ probe one fresh 4 = some 5 := by
  decide

/-- The deletion of a key cannot introduce a new direct link. -/
theorem remove_recorded [DecidableEq K] (recorded : Recorded t recent bound log)
    (route : K → Option Nat) (key : K) :
    Recorded (remove route t key) recent bound log := by
  intro i lt k v cell young
  apply recorded i lt k v _ young
  cases site : route key with
  | none => simpa [remove, site] using cell
  | some a =>
    cases atSite : t.child a with
    | occupied q prior =>
      by_cases eq : q = key
      · by_cases hi : i = a
        · simp [remove, site, atSite, eq, hi] at cell
        · simpa [remove, site, atSite, eq, hi] using cell
      · simpa [remove, site, atSite, eq] using cell
    | _ => simpa [remove, site, atSite] using cell

structure Tracked (K : Type u) (V : Type v) where
  table : Index K V Nat
  hint : Nat → Bool
  limit : Nat
  dirty : Nat → Bool

variable [DecidableEq K] (route : K → Option Nat)

def Ready (s : Tracked K V) : Prop :=
  Valid route s.table s.hint ∧ Recorded s.table recent s.limit s.dirty

/-- Only young entries may be reclaimed while a mark is in force. -/
def Allowed (op : Operation K V) : Prop :=
  ∀ live, op = .retain live → ∀ v, recent v = false → live v

def advance (next : Nat) (s : Tracked K V) : Operation K V → Tracked K V
  | .insert k v => ⟨put route s.table k v, mark route s.table s.hint k, s.limit,
      note s.limit s.dirty (route k)⟩
  | .delete k => {s with table := remove route s.table k}
  | .retain live => ⟨partialSweep s.table s.hint live (visit s.limit s.dirty), s.hint, next,
      survivors s.table recent s.limit s.dirty live⟩

theorem advance_ok (next : Nat) (s : Tracked K V) (ready : Ready recent route s)
    (op : Operation K V) (allow : Allowed recent op) :
    let after := advance recent route next s op
    Ready recent route after ∧
      lookup route after.table = meaning (lookup route s.table) op := by
  obtain ⟨h, r⟩ := ready
  obtain ⟨carried, same⟩ := step route s.table s.hint h op
  cases op with
  | insert k v => exact ⟨⟨carried, put_recorded _ _ _ _ r route k v⟩, same⟩
  | delete k => exact ⟨⟨carried, remove_recorded _ _ _ _ r route k⟩, same⟩
  | retain live =>
    have allow := allow live rfl
    have ok := valid _ _ _ _ _ live route h r allow
    refine ⟨⟨ok, recorded_again _ _ _ _ _ live r allow next⟩, ?_⟩
    funext k
    have result := read _ _ _ _ _ live route h r allow k
    rw [(probe_iff route _).mpr ok.sound, (probe_iff route _).mpr h.sound] at result
    exact result

/-- Any number of collections under a mark have the same visible map
as updating keys and filtering the map itself, including later reuse
of a vacant site. -/
theorem sequence (next : Nat) (s : Tracked K V) (ready : Ready recent route s)
    (ops : List (Operation K V)) (allowed : ∀ op ∈ ops, Allowed recent op) :
    let after := ops.foldl (advance recent route next) s
    Ready recent route after ∧
      probe route after.table = ops.foldl meaning (lookup route s.table) := by
  induction ops generalizing s with
  | nil => exact ⟨ready, (probe_iff route _).mpr ready.1.sound⟩
  | cons op ops ih =>
    obtain ⟨ok, same⟩ := advance_ok recent route next s ready op (allowed _ (by simp))
    have tail := ih _ ok (fun q mem => allowed q (List.mem_cons_of_mem _ mem))
    rw [same] at tail
    exact tail

end Mettapedia.Machines.Cursor.WeakParents
