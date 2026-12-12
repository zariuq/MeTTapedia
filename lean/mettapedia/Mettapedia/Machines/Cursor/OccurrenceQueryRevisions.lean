module

public import Mettapedia.Machines.Cursor.StampedSnapshotsIndex

/-!
# Versioning ordered column queries

A column read observes an ordered list of (birth slot, tuple) pairs. Its
revision counts matching insertions and live retirements on the same history.
An edit is classified from the written tuple or retired slot, not by scanning
either query result. Old readers keep their entry observation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Machines.Cursor.OccurrenceQueryRevisions
open StampedSnapshots StampedSnapshotsIndex
variable {K : Type} [DecidableEq K]

abbrev Request (K : Type) := Nat × K
abbrev Answers (K : Type) := List (Nat × Tuple K)

def observe (s : Store (Tuple K)) (q : Request K) : Answers K :=
  sourceQuery s (start s) q.1 q.2

/-- No birth or death in a store's records lies in its future. -/
def Past {V : Type} (s : Store V) : Prop :=
  ∀ i r, s.row i = some r → r.born ≤ s.clock ∧ ∀ d ∈ r.death, d ≤ s.clock

theorem past_empty {V : Type} : Past (empty : Store V) := by
  intro i r h
  cases h

theorem past_add {V : Type} (s : Store V) (v : V) (h : Past s) :
    Past (StampedSnapshots.add s v) := by
  intro i r found
  by_cases eq : i = s.next
  · subst i
    simp [StampedSnapshots.add] at found
    subst r
    exact ⟨le_rfl, by simp⟩
  · simp only [StampedSnapshots.add, Function.update_of_ne eq] at found
    obtain ⟨b, dead⟩ := h _ _ found
    exact ⟨b.trans (add_clock ..), fun d hd => (dead d hd).trans (add_clock ..)⟩

theorem past_remove {V : Type} (s : Store V) (i : Nat) (h : Past s) : Past (remove s i) := by
  unfold remove
  split
  · exact h
  · rename_i r hr
    split
    · exact h
    · intro j row found
      by_cases eq : j = i
      · subst j
        simp at found
        subst row
        exact ⟨(h i r hr).1.trans (Nat.le_succ _), by simp⟩
      · simp only [Function.update_of_ne eq] at found
        obtain ⟨b, dead⟩ := h _ _ found
        exact ⟨b.trans (Nat.le_succ _), fun d hd => (dead d hd).trans (Nat.le_succ _)⟩

def live {V : Type} (s : Store V) (i : Nat) : Option (Nat × V) := do
  let r ← s.row i
  if r.death.isNone then some (i, r.value) else none

theorem at_clock {V : Type} (s : Store V) (h : Past s) (i : Nat) :
    atTime s s.clock i = live s i := by
  cases hr : s.row i with
  | none => simp [atTime, live, hr]
  | some r =>
    obtain ⟨b, dead⟩ := h i r hr
    cases hd : r.death with
    | none => simp [atTime, live, hr, visible, b, hd]
    | some d =>
      have past := dead d (by simp [hd])
      simp [atTime, live, hr, visible, b, hd, Nat.not_lt.mpr past]

theorem observe_slots (s : Store (Tuple K)) (q : Request K) (h : Past s) :
    observe s q = (List.range s.next).filterMap (fun i => selectReply q.1 q.2 (live s i)) := by
  simp [observe, sourceQuery, snapshot, start, List.filterMap_map, at_clock s h]

theorem live_remove {V : Type} (s : Store V) (i j : Nat) :
    live (remove s i) j = if j = i then none else live s j := by
  cases hr : s.row i with
  | none => by_cases eq : j = i <;> simp [remove, hr, live, eq]
  | some r =>
    cases hd : r.death with
    | none => by_cases eq : j = i <;> simp [remove, hr, hd, live, eq, Function.update_of_ne]
    | some d => by_cases eq : j = i <;> simp [remove, hr, hd, live, eq]

theorem observe_add (s : Store (Tuple K)) (v : Tuple K) (q : Request K) (h : Past s) :
    observe (StampedSnapshots.add s v) q =
      observe s q ++ (selectReply q.1 q.2 (some (s.next,v))).toList := by
  rw [observe_slots _ _ (past_add _ _ h), observe_slots _ _ h]
  change (List.range (s.next+1)).filterMap _ = _
  rw [List.range_succ, List.filterMap_append]
  congr 1
  · apply List.filterMap_congr
    intro i hi
    simp only [live, add_keeps_old_slot s v i (List.mem_range.mp hi)]
  · simp [live, StampedSnapshots.add, List.filterMap_cons, Option.toList]
    cases selectReply q.1 q.2 (some (s.next,v)) <;> rfl

inductive Edit (K : Type) where
  | put (v : Tuple K)
  | erase (id : Nat)
  deriving DecidableEq

def write (s : Store (Tuple K)) : Edit K → Store (Tuple K)
  | .put v => StampedSnapshots.add s v
  | .erase i => remove s i

omit [DecidableEq K] in
theorem past_write (s : Store (Tuple K)) (e : Edit K) (h : Past s) : Past (write s e) := by
  cases e with
  | put v => exact past_add _ _ h
  | erase i => exact past_remove _ _ h

def touches (s : Store (Tuple K)) (q : Request K) : Edit K → Bool
  | .put v => keyMatch (some v) q.1 q.2
  | .erase i => (selectReply q.1 q.2 (live s i)).isSome && decide (i < s.next)

theorem quiet_write (s : Store (Tuple K)) (q : Request K) (e : Edit K)
    (h : Past s) (quiet : touches s q e = false) : observe (write s e) q = observe s q := by
  cases e with
  | put v =>
    simp only [touches] at quiet
    simp [write, observe_add _ _ _ h, selectReply, quiet]
  | erase i =>
    rw [observe_slots _ _ (past_write _ _ h), observe_slots _ _ h]
    simp only [write, remove_next, live_remove]
    apply List.filterMap_congr
    intro j hj
    by_cases eq : j = i
    · subst j
      have lt := List.mem_range.mp hj
      simp [touches, lt] at quiet
      simpa [selectReply] using quiet.symm
    · simp [eq]

private theorem selected_id (s : Store (Tuple K)) (q : Request K) (i : Nat)
    {row : Nat × Tuple K} (found : selectReply q.1 q.2 (live s i) = some row) : row.1 = i := by
  cases hr : s.row i with
  | none => simp [live, hr, selectReply] at found
  | some r =>
    cases hd : r.death with
    | some d => simp [live, hr, hd, selectReply] at found
    | none =>
      by_cases ok : keyMatch (some r.value) q.1 q.2 = true <;>
        simp [live, hr, hd, selectReply, ok] at found
      exact congrArg Prod.fst found.symm

/-- For a single edit the test is necessary as well as sufficient for the
full occurrence observer. A sequence can change the answer and change it back. -/
theorem quiet_iff (s : Store (Tuple K)) (q : Request K) (e : Edit K) (h : Past s) :
    touches s q e = false ↔ observe (write s e) q = observe s q := by
  refine ⟨quiet_write s q e h, ?_⟩
  intro same
  cases e with
  | put v =>
    cases ok : keyMatch (some v) q.1 q.2 with
    | false => exact ok
    | true =>
      have sizes := congrArg List.length same
      simp [write, observe_add _ _ _ h, selectReply, ok] at sizes
  | erase i =>
    by_contra changed
    obtain ⟨found,lt⟩ : (selectReply q.1 q.2 (live s i)).isSome = true ∧ i < s.next := by
      simpa [touches] using changed
    obtain ⟨row,hr⟩ := Option.isSome_iff_exists.mp found
    have origin := selected_id s q i hr
    have member : row ∈ observe s q := by
      rw [observe_slots _ _ h]
      exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr lt,hr⟩
    rw [← same] at member
    change row ∈ observe (remove s i) q at member
    rw [observe_slots _ _ (past_remove _ _ h)] at member
    obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp member
    have id := selected_id (remove s i) q j hj
    have eq : j = i := id.symm.trans origin
    rw [live_remove] at hj
    simp [eq, selectReply] at hj

structure State (K : Type) where
  store : Store (Tuple K)
  revision : Request K → Nat

def initial : State K := ⟨StampedSnapshots.empty, fun _ => 0⟩

def advance (s : State K) (e : Edit K) : State K :=
  ⟨write s.store e, fun q => s.revision q + (touches s.store q e).toNat⟩

def run (s : State K) (es : List (Edit K)) := es.foldl advance s

theorem validate (s : State K) (q : Request K) (es : List (Edit K)) (h : Past s.store) :
    s.revision q ≤ (run s es).revision q ∧
      (s.revision q = (run s es).revision q → observe (run s es).store q = observe s.store q) := by
  induction es generalizing s with
  | nil => exact ⟨le_rfl, fun _ => rfl⟩
  | cons e es ih =>
    obtain ⟨mono, stable⟩ := ih (advance s e) (past_write _ _ h)
    have one : s.revision q ≤ (advance s e).revision q := Nat.le_add_right _ _
    refine ⟨one.trans mono, ?_⟩
    intro same
    have equal := le_antisymm one (mono.trans same.ge)
    have quiet : touches s.store q e = false := by
      change s.revision q = s.revision q + (touches s.store q e).toNat at equal
      cases ht : touches s.store q e
      · rfl
      · simp [ht] at equal
    exact (stable (equal.symm.trans same)).trans (quiet_write _ _ _ h quiet)

theorem pinned (s : State K) (r : Reader) (hr : Admissible s.store r)
    (es : List (Edit K)) (q : Request K) (consumed : Nat) :
    (sourceQuery (run s es).store r q.1 q.2).drop consumed =
      (sourceQuery s.store r q.1 q.2).drop consumed := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have adm : Admissible (advance s e).store r := by
      cases e with
      | put v => exact admissible_add _ _ _ hr
      | erase i => exact admissible_remove _ _ _ hr
    rw [show run s (e::es) = run (advance s e) es from rfl, ih _ adm]
    unfold sourceQuery
    cases e with
    | put v => rw [show (advance s (.put v)).store = StampedSnapshots.add s.store v from rfl,
        snapshot_add _ _ _ hr]
    | erase i => rw [show (advance s (.erase i)).store = remove s.store i from rfl, snapshot_remove _ _ _ hr]

end Mettapedia.Machines.Cursor.OccurrenceQueryRevisions
