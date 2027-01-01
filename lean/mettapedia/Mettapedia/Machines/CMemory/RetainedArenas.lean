module

public import Mettapedia.Machines.CMemory.RetainedLoans

/-!
# Exact checkpoint bounds for retained borrows

A mark is itself a live occurrence. Its cut preserves the mark and every
earlier occurrence in its arena. A list of shared dependencies has a least
sufficient cut in each arena, calculated by taking maxima. This criterion
is exact for arbitrary logs and arbitrary sets of release candidates.

Invalidating a revision has a different action. Slots stay in place and the
old stamp is retired everywhere, including at other occurrences that shared
it. The retired stamp cannot be made valid again by recycling a position.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CMemory.Retained

open Mettapedia.Machines.CMemory.Borrowing
open Mettapedia.Machines.ArenaHeldResources

variable {A : Type} {s : World A} {d : Origin A} {xs ys : List (Origin A)}

section Arenas

variable [DecidableEq A]

/-- The first unused slot of an arena at the point of allocation. -/
def next (s : World A) (a : A) (v : Nat) (r : Region) : Origin A :=
  ⟨a, (s.arenas a).length, v, r⟩

theorem next_live (s : World A) (a : A) (v : Nat) (r : Region) :
    Live (alloc s a [(r.root,v)]) (next s a v r) := by
  refine ⟨[(r.root,v)], ?_, by simp [next, Origin.stamp]⟩
  simp [next, alloc]

theorem Live.alloc (h : Live s d) (a : A) (entry : List Stamp) :
    Live (ArenaHeldResources.alloc s a entry) d := by
  obtain ⟨e, hit, present⟩ := h
  refine ⟨e, ?_, present⟩
  by_cases same : d.arena = a
  · subst a
    have old := (List.getElem?_eq_some_iff.mp hit).1
    simp only [ArenaHeldResources.alloc, Function.update_self, List.getElem?_append_left old, hit]
  · simp [ArenaHeldResources.alloc, same, hit]

theorem Current.alloc (valid : Current s xs) (a : A) (entry : List Stamp) :
    Current (ArenaHeldResources.alloc s a entry) xs :=
  fun d hd => (valid d hd).alloc a entry

/-- The count of entries that must survive in arena a, including its
last retained slot. An untouched arena contributes zero. -/
def horizon (a : A) : List (Origin A) → Nat
  | [] => 0
  | x :: rest => max (if x.arena = a then x.slot + 1 else 0) (horizon a rest)

theorem horizon_le_iff (a : A) (ds : List (Origin A)) (k : Nat) :
    horizon a ds ≤ k ↔ ∀ d ∈ ds, d.arena = a → d.slot < k := by
  induction ds with
  | nil => simp [horizon]
  | cons d t ih =>
    rw [horizon, max_le_iff, ih]
    by_cases same : d.arena = a <;> simp [same, Nat.succ_le_iff]

@[simp] theorem horizon_append (a : A) (ds es : List (Origin A)) :
    horizon a (ds ++ es) = max (horizon a ds) (horizon a es) := by
  induction ds with
  | nil => simp [horizon]
  | cons d t ih => simp only [List.cons_append, horizon, ih, max_assoc]

theorem Covers.horizon_le (cover : Covers xs ys) (a : A) :
    horizon a ys ≤ horizon a xs := by
  rw [horizon_le_iff]
  intro d hd same
  obtain ⟨large, hl, ok⟩ := cover d hd
  rw [← ok.2.1]
  exact (horizon_le_iff a xs _).mp le_rfl large hl (ok.1.trans same)

theorem live_reset_iff (s : World A) (a : A) (k : Nat) (candidates : Finset Stamp) (d : Origin A) :
    Live (reset s a k candidates) d ↔ Live s d ∧ (d.arena = a → d.slot < k) := by
  by_cases same : d.arena = a
  · subst a
    by_cases old : d.slot < k
    · simp [Live, reset, List.getElem?_take_of_lt old, old]
    · simp [Live, reset, old]
  · simp [Live, reset, same]

theorem current_reset_iff (s : World A) (a : A) (k : Nat)
    (candidates : Finset Stamp) (ds : List (Origin A)) :
    Current (reset s a k candidates) ds ↔ Current s ds ∧ horizon a ds ≤ k := by
  rw [horizon_le_iff]
  constructor
  · intro retained
    exact ⟨fun d hd => ((live_reset_iff _ _ _ _ d).mp (retained d hd)).1,
      fun d hd => ((live_reset_iff _ _ _ _ d).mp (retained d hd)).2⟩
  · rintro ⟨valid, bound⟩ d hd
    exact (live_reset_iff _ _ _ _ d).mpr ⟨valid d hd, bound d hd⟩

/-- A checkpoint belongs to its originating arena and remains valid only
while its own stamp survives. -/
def MayRewind (s : World A) (a : A) (mark : Origin A) (ds : List (Origin A)) : Prop :=
  mark.arena = a ∧ Live s mark ∧ horizon a ds ≤ mark.slot + 1

theorem mayRewind_iff (valid : Current s xs) (a : A) (mark : Origin A) (candidates : Finset Stamp) :
    MayRewind s a mark xs ↔
      mark.arena = a ∧ Current (reset s a (mark.slot + 1) candidates) (mark :: xs) := by
  rw [current_cons, live_reset_iff, current_reset_iff]
  simp [MayRewind, valid]

theorem no_rewind_past_dependency {a : A} {mark : Origin A} (inUse : d ∈ xs)
    (same : d.arena = a) (younger : mark.slot < d.slot) : ¬MayRewind s a mark xs := by
  intro allowed
  have bound := (horizon_le_iff a xs _).mp allowed.2.2 d inUse same
  omega

/-- A later cut that preserves this aggregate bound preserves every
resource used by any of the individual components. -/
theorem composed_reset (a : A) (k : Nat) (candidates : Finset Stamp)
    (left : Current s xs) (right : Current s ys) :
    Current (reset s a k candidates) (xs ++ ys) ↔
      max (horizon a xs) (horizon a ys) ≤ k := by
  rw [current_reset_iff, horizon_append, current_append]
  simp [left, right]

/-- A checkpoint taken after installation of the dependencies protects
them even after the arena grows. -/
theorem rewind_to_later_mark (valid : Current s xs) (a : A) (v : Nat) (r : Region) :
    MayRewind (alloc s a [(r.root,v)]) a (next s a v r) xs := by
  refine ⟨rfl, next_live s a v r, (horizon_le_iff _ _ _).mpr ?_⟩
  intro d hd atArena
  obtain ⟨_, hit, _⟩ := valid d hd
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  rw [atArena] at bound
  exact Nat.lt_succ_of_lt bound

end Arenas

/-- Revoke a resource revision wherever it was held. Keeping empty entries
in the log ensures that older marks still have their original positions. -/
def revoke (s : World A) (key : Stamp) : World A :=
  { arenas := fun a => (s.arenas a).map (fun row => row.filter (· != key))
    released := insert key s.released }

theorem inv_revoke (inv : Inv s) (key : Stamp) : Inv (revoke s key) := by
  intro a row present stamp refers
  obtain ⟨entry, found, rfl⟩ := List.mem_map.mp present
  obtain ⟨member, different⟩ := List.mem_filter.mp refers
  have ne : stamp ≠ key := by simpa using different
  exact fun bad => (Finset.mem_insert.mp bad).elim ne (inv a entry found stamp member)

theorem live_revoke_iff (s : World A) (key : Stamp) (d : Origin A) :
    Live (revoke s key) d ↔ Live s d ∧ d.stamp ≠ key := by
  unfold Live
  simp only [revoke, List.getElem?_map]
  cases hit : (s.arenas d.arena)[d.slot]? <;> simp

theorem current_revoke_iff (s : World A) (key : Stamp) (ds : List (Origin A)) :
    Current (revoke s key) ds ↔ Current s ds ∧ ∀ d ∈ ds, d.stamp ≠ key := by
  constructor
  · intro now
    exact ⟨fun d hd => ((live_revoke_iff _ _ _).mp (now d hd)).1,
           fun d hd => ((live_revoke_iff _ _ _).mp (now d hd)).2⟩
  · rintro ⟨before, different⟩ d hd
    exact (live_revoke_iff _ _ _).mpr ⟨before d hd, different d hd⟩

theorem no_revival {later : World A} (valid : Inv later)
    (past : (revoke s d.stamp).released ⊆ later.released) : ¬ Live later d :=
  fun live => live.unreleased valid (past (Finset.mem_insert_self _ _))

end Mettapedia.Machines.CMemory.Retained
