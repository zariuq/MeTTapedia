module

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation

/-!
# Marked undo logs

A logged store is a store with the records that undo the changes made to it, oldest first
(`Logged`).  A mark is the length the log had, the height of the log read as a stack; rolling
back to a mark undoes the records above it, newest first, and keeps those below
(`Logged.rollback`).  When every step pushes records that undo it, the whole history does
(`Logged.Undoes`, `Logged.undoes_of_history`), and rolling back to the mark taken at its start
restores the store and the log exactly (`Logged.rollback_restores`); marks nest
(`Logged.rollback_rollback`).  A mark kept from a branch that a rollback abandoned names a
different log and does not restore that branch (`Logged.Controls.stale_mark_control`).

**Local and keyed records.**  The laws below see a store through an observation `get` of a
value at every key.  Undoing is local (`LocalUndo`) when undoing a record changes only its key,
and the new value there depends only on the old.  Records of different keys then commute
(`LocalUndo.foldr_comm`), so the newest record of a key may be applied now and dropped from
the log (`Logged.earlyReset`): the rollback to every mark below it is unchanged, and a mark above
it counts one record fewer (`Logged.rollback_earlyReset_of_le`,
`Logged.rollback_earlyReset_of_lt`).  Rolling back to a mark restores after any history of
pushes, inner backtracking and early resets above the mark
(`Logged.NestedStep.rollback_restores`).  These laws equate stores, so they ask the observation
to be faithful (`Logged.Controls.early_reset_needs_faithful`).  Undoing is keyed (`KeyedUndo`)
when it also gives the record's key a value that does not depend on the store, as when the
record saves the old value.  A rollback then reads a key only when no record of the key lies
above the mark (`KeyedUndo.foldr_congr_at`), and a write is undone by the records of the values
it replaces (`KeyedUndo.undoes_write`).

Two kinds of records here are keyed: in a store with a value of its own type at every key, such
as bindings, summary bits and ranks, a record is a key with its previous value (`Logged.Keyed`,
`Logged.restore_keyed`); in a store with one payload type, a record is a pair of a slot and its
complete old payload (`restore_keyed`), and `rollback` rolls back its whole log.

**Coalescing at marked boundaries.**  Within one interval of a log only the oldest record of each
key affects undoing, and coalescing retains just those (`Logged.coalesce`,
`KeyedUndo.foldr_coalesce`).  Applied separately between marks, it preserves rollback to every
marked boundary, at offsets computed from the retained prefix lengths
(`KeyedUndo.rollback_coalesceIntervals`).  It is not safe across a mark
(`global_coalescing_loses_inner_boundary`), nor for records that are local but not keyed
(`Logged.Controls.keyed_undo_controls`).  The scan compares keys only, never saved values.

These are laws of the abstract log.  They do not verify native code or allocation.

## References

* D. H. D. Warren, *An abstract Prolog instruction set*, Technical Note 309, SRI International,
  1983: the trail, whose top a choice point saves.
* H. Aït-Kaci, *Warren's Abstract Machine: A Tutorial Reconstruction*, MIT Press, 1991, §4.2:
  the trail works as a stack with its top in the register TR, which a choice point saves as the
  boundary to unwind to.
* J. Wielemaker, T. Schrijvers, M. Triska and T. Lager, *SWI-Prolog*, Theory and Practice of
  Logic Programming 12(1–2), 67–96, 2012, §7.4: backtrackable assignment (`setarg/3`,
  `b_setval/2`) keeps the old value in its trail entry.
* R. Vandeginste and B. Demoen, *Incremental copying garbage collection for WAM-based Prolog
  systems*, Theory and Practice of Logic Programming 7(5), 505–536, 2007: the trail is
  chronological, and tidy trail removes the entries that a cut makes useless.
* S. Conchon and J.-C. Filliâtre, *A persistent union-find data structure*, ACM SIGPLAN Workshop
  on ML, 37–46, 2007, and *Semi-persistent data structures*, ESOP 2008, LNCS 4960, 322–336:
  only the versions on the current history are valid.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MarkedUndoLog

universe u v w

/-! ## Logged stores -/

/-- A store and the records that undo the changes made to it, oldest first. -/
structure Logged (Store : Type u) (Record : Type v) where
  store : Store
  log : List Record

namespace Logged

section Generic

variable {Store : Type u} {Record : Type v} (undo : Record → Store → Store)

/-- Roll back to the mark taken when the log had `mark` records: undo the records above it,
newest first, and keep those below. -/
def rollback (L : Logged Store Record) (mark : ℕ) : Logged Store Record :=
  ⟨(L.log.drop mark).foldr undo L.store, L.log.take mark⟩

/-- `L'` is `L` with records pushed that undo the difference. -/
def Undoes (L L' : Logged Store Record) : Prop :=
  ∃ records, L'.log = L.log ++ records ∧ records.foldr undo L'.store = L.store

theorem Undoes.refl (L : Logged Store Record) : Undoes undo L L :=
  ⟨[], (List.append_nil _).symm, rfl⟩

theorem Undoes.trans {L₁ L₂ L₃ : Logged Store Record} (first : Undoes undo L₁ L₂)
    (second : Undoes undo L₂ L₃) : Undoes undo L₁ L₃ := by
  obtain ⟨older, olderLog, olderUndo⟩ := first
  obtain ⟨newer, newerLog, newerUndo⟩ := second
  exact ⟨older ++ newer, by rw [newerLog, olderLog, List.append_assoc],
    by rw [List.foldr_append, newerUndo, olderUndo]⟩

/-- Steps that each push records undoing them form histories that do. -/
theorem undoes_of_history {step : Logged Store Record → Logged Store Record → Prop}
    (undoing : ∀ L L', step L L' → Undoes undo L L') {L L' : Logged Store Record}
    (history : Relation.ReflTransGen step L L') : Undoes undo L L' := by
  induction history with
  | refl => exact Undoes.refl undo L
  | tail _ last ih => exact Undoes.trans undo ih (undoing _ _ last)

/-- **Rollback restores the store and the log at the mark.** -/
theorem rollback_restores {L L' : Logged Store Record} (undoes : Undoes undo L L') :
    L'.rollback undo L.log.length = L := by
  obtain ⟨records, hlog, hundo⟩ := undoes
  obtain ⟨store, log⟩ := L
  simp only at hlog hundo
  simp only [rollback, hlog, List.drop_left, List.take_left, hundo]

/-- Rolling back to the length of the log undoes nothing. -/
theorem rollback_length (L : Logged Store Record) : L.rollback undo L.log.length = L :=
  rollback_restores undo (Undoes.refl undo L)

/-- **Marks nest.**  Rolling back to a mark and then to an older one is rolling back to the
older one (`Controls.rollback_rollback_controls`). -/
theorem rollback_rollback (L : Logged Store Record) {older newer : ℕ} (le : older ≤ newer) :
    (L.rollback undo newer).rollback undo older = L.rollback undo older := by
  have above : L.log.drop newer = (L.log.drop older).drop (newer - older) := by
    rw [List.drop_drop, Nat.add_sub_of_le le]
  simp only [rollback, List.take_take, Nat.min_eq_left le, List.drop_take, above,
    ← List.foldr_append, List.take_append_drop]

/-- A record above a mark after a rollback was above that mark before it. -/
theorem mem_above_rollback (L : Logged Store Record) {mark mark' : ℕ} {r : Record}
    (above : r ∈ (L.rollback undo mark).log.drop mark') : r ∈ L.log.drop mark' := by
  simp only [rollback, List.drop_take] at above
  exact List.mem_of_mem_take above

/-- Rolling back to a mark no older than `L₀`'s keeps the records that undo back to `L₀`. -/
theorem undoes_rollback {L₀ L : Logged Store Record} (undoes : Undoes undo L₀ L) {mark : ℕ}
    (above : L₀.log.length ≤ mark) : Undoes undo L₀ (L.rollback undo mark) := by
  obtain ⟨records, hlog, hundo⟩ := undoes
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le above
  refine ⟨records.take i, by simp only [rollback, hlog, List.take_length_add_append], ?_⟩
  simp only [rollback, hlog, List.drop_length_add_append]
  rw [← List.foldr_append, List.take_append_drop, hundo]

/-- Apply the record `r` of the log `older ++ r :: newer` now, and drop it from the log. -/
def earlyReset (store : Store) (older : List Record) (r : Record) (newer : List Record) :
    Logged Store Record :=
  ⟨undo r store, older ++ newer⟩

end Generic

end Logged

/-! ## Coalescing at marked boundaries -/

section Coalescing

variable {Record : Type w} {Key : Type u} [DecidableEq Key]

/-- A mark is the number of entries before an interval boundary. -/
def boundaryMark {Entry : Type w} (intervals : List (List Entry)) (boundary : Nat) : Nat :=
  ((intervals.take boundary).flatten).length

theorem drop_boundaryMark {Entry : Type w} (intervals : List (List Entry)) (boundary : Nat) :
    intervals.flatten.drop (boundaryMark intervals boundary) =
      (intervals.drop boundary).flatten := by
  have split := congrArg List.flatten (List.take_append_drop boundary intervals)
  rw [List.flatten_append] at split
  rw [boundaryMark, ← split, List.drop_left]

theorem boundaryMark_le {Entry : Type w} (intervals : List (List Entry)) (boundary : Nat) :
    boundaryMark intervals boundary ≤ intervals.flatten.length := by
  conv_rhs => rw [← List.take_append_drop boundary intervals, List.flatten_append,
    List.length_append]
  exact Nat.le_add_right _ _

namespace Logged

variable (key : Record → Key)

/-- Scan from oldest to newest, retaining a record only at the first occurrence of its key;
`seen` holds the keys already retained in the current interval. -/
def coalesceFrom (seen : List Key) : List Record → List Record
  | [] => []
  | r :: rest =>
      if key r ∈ seen then coalesceFrom seen rest else r :: coalesceFrom (key r :: seen) rest

/-- Within one interval, retain the oldest record of each key. -/
def coalesce (log : List Record) : List Record := coalesceFrom key [] log

/-- Coalesce each interval between marks separately.  An empty interval keeps its repeated
mark; neighbouring intervals are never combined. -/
def coalesceIntervals (intervals : List (List Record)) : List (List Record) :=
  intervals.map (coalesce key)

variable {key}

/-- Coalescing only removes whole records, and keeps the order of those retained. -/
theorem coalesceFrom_sublist (seen : List Key) (log : List Record) :
    (coalesceFrom key seen log).Sublist log := by
  induction log generalizing seen with
  | nil => exact .slnil
  | cons r rest ih =>
      by_cases old : key r ∈ seen
      · simpa [coalesceFrom, old] using (ih seen).cons r
      · simpa [coalesceFrom, old] using (ih (key r :: seen)).cons_cons r

/-- A retained record has a key not seen before, and no two retained records share a key. -/
theorem coalesceFrom_pairwise (seen : List Key) (log : List Record) :
    (∀ r ∈ coalesceFrom key seen log, key r ∉ seen) ∧
      (coalesceFrom key seen log).Pairwise fun r s => key r ≠ key s := by
  induction log generalizing seen with
  | nil => simp [coalesceFrom]
  | cons r rest ih =>
      by_cases old : key r ∈ seen
      · simpa [coalesceFrom, old] using ih seen
      · obtain ⟨fresh, distinct⟩ := ih (key r :: seen)
        simp only [coalesceFrom, old, ↓reduceIte, List.mem_cons, List.pairwise_cons]
        refine ⟨?_, fun s kept same => fresh s kept (by simp [same]), distinct⟩
        rintro s (rfl | kept)
        · exact old
        · exact fun inSeen => fresh s kept (List.mem_cons_of_mem _ inSeen)

/-- Coalescing retains every key of the interval that was not seen before. -/
theorem mem_coalesceFrom_keys (seen : List Key) (log : List Record) (k : Key) :
    k ∈ (coalesceFrom key seen log).map key ↔ k ∉ seen ∧ k ∈ log.map key := by
  induction log generalizing seen with
  | nil => simp [coalesceFrom]
  | cons r rest ih =>
      by_cases old : key r ∈ seen <;> by_cases same : k = key r <;> simp_all [coalesceFrom]

/-- Coalescing compares keys only, so it commutes with a change of record that keeps the key. -/
theorem coalesceFrom_map {Other : Type*} {key' : Other → Key} (f : Record → Other)
    (keeps : ∀ r, key' (f r) = key r) (seen : List Key) (log : List Record) :
    (coalesceFrom key seen log).map f = coalesceFrom key' seen (log.map f) := by
  induction log generalizing seen with
  | nil => rfl
  | cons r rest ih => by_cases old : key r ∈ seen <;> simp [coalesceFrom, old, keeps, ih]

end Logged

end Coalescing

/-! ## Local and keyed undo -/

section KeyedLaws

variable {Store : Type*} {Record : Type w} {Key : Type u} {Value : Key → Type v}

/-- Undoing is local to `key`, as the observation `get` sees a store, when undoing a record
changes only the record's key, and the new value there depends only on the old
(`Logged.Controls.keyed_undo_controls`). -/
structure LocalUndo (get : Store → (k : Key) → Value k) (key : Record → Key)
    (undo : Record → Store → Store) : Prop where
  of_ne : ∀ r store k, k ≠ key r → get (undo r store) k = get store k
  local_at : ∀ r store store', get store (key r) = get store' (key r) →
    get (undo r store) (key r) = get (undo r store') (key r)

/-- Undoing is keyed when it is local and gives the record's key a value that does not depend
on the store. -/
structure KeyedUndo (get : Store → (k : Key) → Value k) (key : Record → Key)
    (undo : Record → Store → Store) : Prop extends LocalUndo get key undo where
  at_key : ∀ r store store', get (undo r store) (key r) = get (undo r store') (key r)
  local_at r store store' _ := at_key r store store'

variable {get : Store → (k : Key) → Value k} {key : Record → Key}
  {undo : Record → Store → Store}

namespace LocalUndo

/-- Undoing records of other keys leaves a key alone. -/
theorem foldr_of_ne (loc : LocalUndo get key undo) (records : List Record) (store : Store)
    {k : Key} (other : ∀ r ∈ records, key r ≠ k) :
    get (records.foldr undo store) k = get store k := by
  induction records with
  | nil => rfl
  | cons r rs ih =>
      rw [List.foldr_cons, loc.of_ne r _ k (other r List.mem_cons_self).symm]
      exact ih fun s mem => other s (List.mem_cons_of_mem r mem)

variable [DecidableEq Key]

/-- Stores that agree at a key still agree there after undoing the same records. -/
theorem foldr_congr (loc : LocalUndo get key undo) (records : List Record)
    {store store' : Store} {k : Key} (agree : get store k = get store' k) :
    get (records.foldr undo store) k = get (records.foldr undo store') k := by
  induction records with
  | nil => exact agree
  | cons r rs ih =>
      by_cases same : k = key r
      · subst same
        exact loc.local_at r _ _ ih
      · simpa only [List.foldr_cons, loc.of_ne r _ k same] using ih

/-- Undoing a record of another key first is, as observed, undoing it last. -/
theorem foldr_comm (loc : LocalUndo get key undo) (records : List Record) (store : Store)
    (r : Record) (other : ∀ s ∈ records, key s ≠ key r) :
    get (records.foldr undo (undo r store)) = get (undo r (records.foldr undo store)) := by
  funext k
  by_cases atR : k = key r
  · subst atR
    rw [loc.foldr_of_ne _ _ other]
    exact loc.local_at r _ _ (loc.foldr_of_ne _ _ other).symm
  · rw [loc.of_ne r _ k atR]
    exact loc.foldr_congr records (loc.of_ne r store k atR)

/-- Dropping the records of keys outside `live` leaves every key in `live` alike after
undoing. -/
theorem foldr_filter (loc : LocalUndo get key undo) (live : Key → Bool) (records : List Record)
    (store : Store) {k : Key} (observed : live k = true) :
    get ((records.filter fun r => live (key r)).foldr undo store) k =
      get (records.foldr undo store) k := by
  induction records with
  | nil => rfl
  | cons r rs ih =>
      by_cases kept : live (key r) = true
      · rw [List.filter_cons, ite_eq_left kept]
        exact loc.foldr_congr [r] ih
      · rw [List.filter_cons, ite_eq_right kept, List.foldr_cons,
          loc.of_ne r _ k fun same => kept (same ▸ observed), ih]

end LocalUndo

namespace KeyedUndo

variable [DecidableEq Key]

/-- The value at a key after undoing depends on the value there before only when no record of
the key is undone. -/
theorem foldr_congr_at (keyed : KeyedUndo get key undo) (records : List Record)
    {store store' : Store} {k : Key}
    (agree : get store k = get store' k ∨ ∃ r ∈ records, key r = k) :
    get (records.foldr undo store) k = get (records.foldr undo store') k := by
  rcases agree with agree | ⟨r, mem, rfl⟩
  · exact keyed.foldr_congr records agree
  · obtain ⟨older, newer, rfl⟩ := List.append_of_mem mem
    simp only [List.foldr_append, List.foldr_cons]
    exact keyed.foldr_congr older (keyed.at_key r _ _)

/-- **A keyed write.**  A store that differs from `L.store` only at the keys of records, each of
which gives its key back its value in `L.store`, is undone by pushing the records. -/
theorem undoes_write (keyed : KeyedUndo get key undo) (faithful : Function.Injective get)
    {L : Logged Store Record} {store : Store} {records : List Record}
    (saved : ∀ r ∈ records, get (undo r L.store) (key r) = get L.store (key r))
    (written : ∀ k, (∀ r ∈ records, key r ≠ k) → get store k = get L.store k) :
    Logged.Undoes undo L ⟨store, L.log ++ records⟩ := by
  refine ⟨records, rfl, faithful (funext fun k => ?_)⟩
  have unlogged := written k
  clear written
  induction records with
  | nil => exact unlogged nofun
  | cons r rs ih =>
      by_cases same : k = key r
      · subst same
        exact (keyed.at_key r _ _).trans (saved r List.mem_cons_self)
      · rw [List.foldr_cons, keyed.of_ne r _ k same]
        exact ih (fun s mem => saved s (List.mem_cons_of_mem r mem)) fun others =>
          unlogged (List.forall_mem_cons.2 ⟨Ne.symm same, others⟩)

/-- Within an interval only the oldest record of each key affects undoing: coalescing keeps the
value at every key not seen before. -/
theorem foldr_coalesceFrom (keyed : KeyedUndo get key undo) (seen : List Key)
    (log : List Record) (store : Store) {k : Key} (fresh : k ∉ seen) :
    get ((Logged.coalesceFrom key seen log).foldr undo store) k =
      get (log.foldr undo store) k := by
  induction log generalizing seen with
  | nil => rfl
  | cons r rest ih =>
      by_cases same : k = key r
      · subst same
        simp only [Logged.coalesceFrom, fresh, ↓reduceIte, List.foldr_cons]
        exact keyed.at_key r _ _
      · rw [List.foldr_cons, keyed.of_ne r _ k same, Logged.coalesceFrom]
        split
        · exact ih seen fresh
        · rw [List.foldr_cons, keyed.of_ne r _ k same]
          exact ih _ (by simp [same, fresh])

/-- Coalescing an interval keeps what undoing it gives. -/
theorem foldr_coalesce (keyed : KeyedUndo get key undo) (log : List Record) (store : Store) :
    get ((Logged.coalesce key log).foldr undo store) = get (log.foldr undo store) :=
  funext fun _ => keyed.foldr_coalesceFrom [] log store List.not_mem_nil

/-- Coalescing every interval separately keeps what undoing the whole log gives. -/
theorem foldr_coalesceIntervals (keyed : KeyedUndo get key undo) (intervals : List (List Record))
    (store : Store) :
    get ((Logged.coalesceIntervals key intervals).flatten.foldr undo store) =
      get (intervals.flatten.foldr undo store) := by
  induction intervals with
  | nil => rfl
  | cons interval rest ih =>
      funext k
      simp only [Logged.coalesceIntervals, List.map_cons, List.flatten_cons,
        List.foldr_append] at ih ⊢
      rw [congrFun (keyed.foldr_coalesce interval _) k]
      exact keyed.foldr_congr interval (congrFun ih k)

/-- **Coalescing at marked boundaries.**  Coalescing every interval separately keeps the rollback
to every marked boundary, at the offsets of the coalesced log. -/
theorem rollback_coalesceIntervals (keyed : KeyedUndo get key undo)
    (intervals : List (List Record)) (boundary : ℕ) (store : Store) :
    get (Logged.rollback undo ⟨store, (Logged.coalesceIntervals key intervals).flatten⟩
        (boundaryMark (Logged.coalesceIntervals key intervals) boundary)).store =
      get (Logged.rollback undo ⟨store, intervals.flatten⟩
        (boundaryMark intervals boundary)).store := by
  simp only [Logged.rollback, drop_boundaryMark, Logged.coalesceIntervals, ← List.map_drop]
  exact keyed.foldr_coalesceIntervals (intervals.drop boundary) store

end KeyedUndo

namespace Logged

/-- A step of a history since `mark`: a push of records that undo it, a rollback to a mark no
older than `mark` (backtracking to an inner alternative), or the early reset of the newest record
of its key above `mark`.  A rollback or an early reset below `mark` leaves the history
(`Controls.stale_mark_control`, `Controls.early_reset_below_mark_control`). -/
inductive NestedStep (key : Record → Key) (undo : Record → Store → Store) (mark : ℕ) :
    Logged Store Record → Logged Store Record → Prop
  | push {L L' : Logged Store Record} : Undoes undo L L' → NestedStep key undo mark L L'
  | rollback (L : Logged Store Record) (inner : ℕ) : mark ≤ inner →
      NestedStep key undo mark L (L.rollback undo inner)
  | reset {L : Logged Store Record} {older newer : List Record} {r : Record} :
      L.log = older ++ r :: newer → (∀ s ∈ newer, key s ≠ key r) →
      mark ≤ older.length → NestedStep key undo mark L (earlyReset undo L.store older r newer)

/-- Without a record of the key above the mark, a rollback reads the key's current value. -/
theorem rollback_of_unlogged (loc : LocalUndo get key undo) (L : Logged Store Record)
    (mark : ℕ) {k : Key} (unlogged : ∀ r ∈ L.log.drop mark, key r ≠ k) :
    get (L.rollback undo mark).store k = get L.store k :=
  loc.foldr_of_ne _ _ unlogged

variable [DecidableEq Key]

/-- **What a rollback reads.**  Two stores with the same log agree at a key after rolling back
when they agree there before, or when a record of the key lies above the mark. -/
theorem rollback_congr_at (keyed : KeyedUndo get key undo) {L L' : Logged Store Record}
    (log : L'.log = L.log) (mark : ℕ) {k : Key}
    (agree : get L.store k = get L'.store k ∨ ∃ r ∈ L.log.drop mark, key r = k) :
    get (L.rollback undo mark).store k = get (L'.rollback undo mark).store k := by
  simp only [rollback, log]
  exact keyed.foldr_congr_at _ agree

/-- **Early reset, at the marks below the record.**  Applying the newest record of a key now
gives the same rollback to every mark the record lies above. -/
theorem rollback_earlyReset_of_le (loc : LocalUndo get key undo)
    (faithful : Function.Injective get) {L : Logged Store Record} {older newer : List Record}
    {r : Record} (split : L.log = older ++ r :: newer) (newest : ∀ s ∈ newer, key s ≠ key r)
    {mark : ℕ} (below : mark ≤ older.length) :
    (earlyReset undo L.store older r newer).rollback undo mark = L.rollback undo mark := by
  obtain ⟨store, log⟩ := L
  simp only at split
  subst split
  simp only [earlyReset, rollback, List.drop_append_of_le_length below,
    List.take_append_of_le_length below, List.foldr_append, List.foldr_cons,
    faithful (loc.foldr_comm newer store r newest)]

/-- **Early reset, at the marks above the record.**  A mark taken after the record counts one
record fewer once the record is reset, and rolling back to it gives the old rollback with the
record applied early. -/
theorem rollback_earlyReset_of_lt (loc : LocalUndo get key undo)
    (faithful : Function.Injective get) {L : Logged Store Record} {older newer : List Record}
    {r : Record} (split : L.log = older ++ r :: newer) (newest : ∀ s ∈ newer, key s ≠ key r)
    {mark : ℕ} (above : older.length < mark) :
    (earlyReset undo L.store older r newer).rollback undo (mark - 1) =
      earlyReset undo (L.rollback undo mark).store older r
        (newer.take (mark - 1 - older.length)) := by
  obtain ⟨store, log⟩ := L
  simp only at split
  subst split
  obtain ⟨j, rfl⟩ : ∃ j, mark = older.length + (j + 1) :=
    ⟨mark - older.length - 1, by omega⟩
  have shift : older.length + (j + 1) - 1 = older.length + j := by omega
  simp only [earlyReset, rollback, shift, Nat.add_sub_cancel_left, List.drop_length_add_append,
    List.take_length_add_append, List.drop_succ_cons, List.take_succ_cons]
  rw [faithful (loc.foldr_comm (newer.drop j) store r fun s mem =>
    newest s (List.mem_of_mem_drop mem))]

/-- Resetting early the newest record of its key, when the record lies above `L₀`'s mark, keeps
the records that undo back to `L₀`. -/
theorem undoes_earlyReset (loc : LocalUndo get key undo) (faithful : Function.Injective get)
    {L₀ L : Logged Store Record} (undoes : Undoes undo L₀ L)
    {older newer : List Record} {r : Record} (split : L.log = older ++ r :: newer)
    (newest : ∀ s ∈ newer, key s ≠ key r) (above : L₀.log.length ≤ older.length) :
    Undoes undo L₀ (earlyReset undo L.store older r newer) := by
  obtain ⟨records, hlog, hundo⟩ := undoes
  have inLog : L₀.log <+: L.log := by rw [hlog]; exact List.prefix_append _ _
  have olderInLog : older <+: L.log := by rw [split]; exact List.prefix_append _ _
  obtain ⟨mid, hmid⟩ := List.prefix_of_prefix_length_le inLog olderInLog above
  have hrec : records = mid ++ r :: newer :=
    List.append_cancel_left (as := L₀.log) (by rw [← hlog, split, ← hmid, List.append_assoc])
  refine ⟨mid ++ newer, show older ++ newer = L₀.log ++ (mid ++ newer) by
    rw [← hmid, List.append_assoc], ?_⟩
  show (mid ++ newer).foldr undo (undo r L.store) = L₀.store
  rw [List.foldr_append, faithful (loc.foldr_comm newer L.store r newest), ← hundo, hrec,
    List.foldr_append, List.foldr_cons]

/-- **Rollback restores** after any history since the mark of pushes, inner backtracking and
early resets above the mark (`Controls.nested_restoring_control`). -/
theorem NestedStep.rollback_restores (loc : LocalUndo get key undo)
    (faithful : Function.Injective get) {L L' : Logged Store Record}
    (history : Relation.ReflTransGen (NestedStep key undo L.log.length) L L') :
    L'.rollback undo L.log.length = L := by
  refine Logged.rollback_restores undo ?_
  induction history with
  | refl => exact Undoes.refl undo L
  | tail _ last ih =>
      cases last with
      | push undoes => exact Undoes.trans undo ih undoes
      | rollback inner le => exact undoes_rollback undo ih le
      | reset split newest above => exact undoes_earlyReset loc faithful ih split newest above

end Logged

end KeyedLaws

/-! ## Records of a store with a value of its own type at every key -/

section DependentRecords

variable {Key : Type u} [DecidableEq Key] {Value : Key → Type v}

namespace Logged

/-- A store with a value of its own type at every key; a record is a key with its previous
value. -/
abbrev Keyed (Value : Key → Type v) := Logged ((k : Key) → Value k) ((k : Key) × Value k)

/-- Give a key back its previous value. -/
def restore (record : (k : Key) × Value k) (store : (k : Key) → Value k) :
    (k : Key) → Value k :=
  Function.update store record.1 record.2

theorem restore_keyed :
    KeyedUndo (fun store => store) Sigma.fst (restore (Value := Value)) where
  of_ne _ _ _ ne := Function.update_of_ne ne _ _
  at_key _ _ _ := by simp [restore]

/-- Write `value` at `k`, recording the value it replaces. -/
def write (L : Keyed Value) (k : Key) (value : Value k) : Keyed Value :=
  ⟨Function.update L.store k value, L.log ++ [⟨k, L.store k⟩]⟩

/-- A logged write pushes the record that undoes it. -/
theorem write_undoes (L : Keyed Value) (k : Key) (value : Value k) :
    Undoes restore L (L.write k value) :=
  restore_keyed.undoes_write Function.injective_id (by simp [restore]) fun _ other =>
    Function.update_of_ne (other _ List.mem_cons_self).symm _ _

/-- A logged write is a step of every history. -/
theorem NestedStep.write {mark : ℕ} (L : Keyed Value) (k : Key) (value : Value k) :
    NestedStep Sigma.fst restore mark L (L.write k value) :=
  .push (L.write_undoes k value)

end Logged

end DependentRecords

namespace Logged.Controls

/-- Undo by adding the record's amount to its counter. -/
def adding (r : Bool × ℕ) (s : Bool → ℕ) : Bool → ℕ := Function.update s r.1 (s r.1 + r.2)

/-- **Local and keyed undo, controls.**  Undoing by `adding` is local, but it gives the record's
key a value that depends on the store, and coalescing changes it: undoing two records that each
add `1` adds `2`, the coalesced log adds `1`.  Undoing by clearing every counter changes other
keys. -/
theorem keyed_undo_controls :
    LocalUndo (fun s => s) Prod.fst adding ∧ ¬ KeyedUndo (fun s => s) Prod.fst adding ∧
      (coalesce Prod.fst [(true, 1), (true, 1)]).foldr adding (fun _ => 0) true = 1 ∧
      [(true, 1), (true, 1)].foldr adding (fun _ => 0) true = 2 ∧
      ¬ LocalUndo (fun s => s) Prod.fst (fun (_ : Bool × ℕ) (_ : Bool → ℕ) (_ : Bool) => 0) := by
  refine ⟨⟨fun _ _ _ ne => Function.update_of_ne ne _ _, fun _ _ _ same => by simp [adding, same]⟩,
    fun keyed => ?_, by decide, by decide, fun loc => ?_⟩
  · have := keyed.at_key (true, 1) (fun _ => 0) (fun _ => 1)
    simp [adding] at this
  · have := loc.of_ne (true, 1) (fun _ => 1) false (by decide)
    simp at this

/-- Two counters at zero, nothing logged. -/
def counters : Keyed (fun _ : Bool => ℕ) := ⟨fun _ => 0, []⟩

/-- Positive control: two writes, then rollback to the start, give the start back. -/
theorem restoring_control :
    ((counters.write true 1).write false 5).rollback restore 0 = counters :=
  NestedStep.rollback_restores restore_keyed.toLocalUndo Function.injective_id
    (.tail (.single (.write _ _ _)) (.write _ _ _))

/-- **A record must hold the value it replaces.**  Writing `true := 1` with the record
`true := 1` instead of `true := 0` pushes a record that does not undo the write. -/
theorem wrong_record_control :
    ¬ Undoes restore counters ⟨(counters.write true 1).store, [⟨true, 1⟩]⟩ := by
  rintro ⟨records, log, undone⟩
  obtain rfl : records = [⟨true, 1⟩] := by simpa [counters] using log.symm
  exact absurd (congrFun undone true) (by decide)

/-- **A stale mark.**  A mark taken after `true := 1` counts one record.  After `true := 2`,
a rollback to the start and `false := 5`, the log again has one record, so rolling back to
the stale mark undoes nothing and does not give back `true := 1`.  Only a mark on the
current history restores, the discipline of semi-persistent structures. -/
theorem stale_mark_control :
    (counters.write true 1).store true = 1 ∧
      (((((counters.write true 1).write true 2).rollback restore 0).write false 5).rollback
        restore (counters.write true 1).log.length).store true = 0 := by
  decide

/-- `rollback_rollback` needs its marks in order: rolling back to `0` and then to `1` keeps
neither write, rolling back to `1` keeps the first.  A mark beyond the log undoes nothing,
so the law holds there without a bound. -/
theorem rollback_rollback_controls :
    ((((counters.write true 1).write false 5).rollback restore 0).rollback restore 1).store
        true = 0 ∧
      (((counters.write true 1).write false 5).rollback restore 1).store true = 1 ∧
      (((counters.write true 1).write false 5).rollback restore 7).rollback restore 1 =
        ((counters.write true 1).write false 5).rollback restore 1 :=
  ⟨by decide, by decide, rollback_rollback restore _ (by decide)⟩

/-- **What a rollback reads, controls.**  After `true := 1`, a store that differs at `true`,
which the record above the start restores, rolls back to the start alike; one that differs
at `false`, which no record restores, does not. -/
theorem rollback_reads_controls :
    ((⟨Function.update (counters.write true 1).store true 7, (counters.write true 1).log⟩ :
        Keyed (fun _ : Bool => ℕ)).rollback restore 0).store true =
      ((counters.write true 1).rollback restore 0).store true ∧
    ((⟨Function.update (counters.write true 1).store false 7, (counters.write true 1).log⟩ :
        Keyed (fun _ : Bool => ℕ)).rollback restore 0).store false ≠
      ((counters.write true 1).rollback restore 0).store false :=
  ⟨by decide, by decide⟩

/-- `true := 1`, a mark, then `false := 5`. -/
def trueThenFalse : Keyed (fun _ : Bool => ℕ) := (counters.write true 1).write false 5

/-- **Early reset, positive control.**  The record of `true := 1` is applied now: `true` reads
`0` at once, and rolling back to the start gives what it gave before.  The mark taken after the
record saw `true = 1`; it now counts one record fewer and sees `true` reset. -/
theorem early_reset_control :
    (earlyReset restore trueThenFalse.store [] ⟨true, 0⟩ [⟨false, 0⟩]).store true = 0 ∧
      (earlyReset restore trueThenFalse.store [] ⟨true, 0⟩ [⟨false, 0⟩]).rollback restore
        0 = trueThenFalse.rollback restore 0 ∧
      (trueThenFalse.rollback restore 1).store true = 1 ∧
      ((earlyReset restore trueThenFalse.store [] ⟨true, 0⟩ [⟨false, 0⟩]).rollback restore
        0).store true = 0 :=
  ⟨by decide, rollback_earlyReset_of_le restore_keyed.toLocalUndo Function.injective_id rfl
    (by simp) (Nat.zero_le _), by decide, by decide⟩

/-- **Early reset needs the newest record of its key.**  After `true := 1` and `true := 2`,
applying the record of the first write early leaves the record of the second, which a
rollback to the start now undoes last: `true` comes back as `1`, not `0`. -/
theorem early_reset_needs_newest :
    ((counters.write true 1).write true 2).log = [] ++ ⟨true, 0⟩ :: [⟨true, 1⟩] ∧
      ((earlyReset restore ((counters.write true 1).write true 2).store [] ⟨true, 0⟩
        [⟨true, 1⟩]).rollback restore 0).store true = 1 ∧
      (((counters.write true 1).write true 2).rollback restore 0).store true = 0 :=
  ⟨rfl, by decide, by decide⟩

/-- Undo a counter, and note its key where the observation `Prod.fst` does not look. -/
def noting (r : Bool × ℕ) (s : (Bool → ℕ) × List Bool) : (Bool → ℕ) × List Bool :=
  (Function.update s.1 r.1 r.2, r.1 :: s.2)

/-- **Early reset needs a faithful observation.**  Undoing by `noting` is keyed as `Prod.fst`
sees it, yet an early reset of `true := 0` changes the store a rollback to the start gives. -/
theorem early_reset_needs_faithful :
    KeyedUndo Prod.fst Prod.fst noting ∧
      (earlyReset noting (fun _ => 5, []) [] (true, 0) [(false, 0)]).rollback noting 0 ≠
        (⟨(fun _ => 5, []), [(true, 0), (false, 0)]⟩ : Logged _ _).rollback noting 0 :=
  ⟨{ of_ne := fun _ _ _ ne => Function.update_of_ne ne _ _, at_key := by simp [noting] },
    fun same => by simpa [earlyReset, rollback, noting] using congrArg (·.store.2) same⟩

/-- **Inner backtracking and early reset, positive control.**  After `true := 1` and a mark:
`false := 5`, a rollback to that mark, `true := 7` and the early reset of its record, which lies
above the mark; rolling back to the mark gives the state there. -/
theorem nested_restoring_control :
    (earlyReset restore ((((counters.write true 1).write false 5).rollback restore 1).write
        true 7).store [⟨true, 0⟩] ⟨true, 1⟩ []).rollback restore
        (counters.write true 1).log.length =
      counters.write true 1 :=
  NestedStep.rollback_restores restore_keyed.toLocalUndo Function.injective_id
    (.tail (.tail (.tail (.single (.write _ _ _)) (.rollback _ 1 (by decide))) (.write _ _ _))
      (.reset rfl (by simp) (by decide)))

/-- **Early reset inside a history needs the record above the mark.**  The record of
`true := 1` lies below the mark taken after it; resetting it early loses the state at that mark,
numbered as before or one fewer. -/
theorem early_reset_below_mark_control : ∀ mark ≤ 1,
    ((earlyReset restore trueThenFalse.store [] ⟨true, 0⟩ [⟨false, 0⟩]).rollback restore
      mark).store true ≠ (counters.write true 1).store true := by
  decide

end Logged.Controls

/-! ## Records of a store with one payload type -/

variable {Slot : Type u} {Payload : Type v} [DecidableEq Slot]

/-- Restore the complete saved payload at one slot. -/
def restore (entry : Slot × Payload) (store : Slot → Payload) : Slot → Payload :=
  fun slot => if slot = entry.1 then entry.2 else store slot

/-- The oldest entry is applied last: this is reverse execution of a
chronological log, not forward replay of updates. -/
def rollback (log : List (Slot × Payload)) (store : Slot → Payload) : Slot → Payload :=
  log.foldr restore store

/-- Restoring a pair is keyed by its slot. -/
theorem restore_keyed :
    KeyedUndo (fun store => store) Prod.fst (restore (Slot := Slot) (Payload := Payload)) where
  of_ne _ _ _ ne := by simp [restore, ne]
  at_key _ _ _ := by simp [restore]

theorem rollback_reverse_foldl (log : List (Slot × Payload))
    (store : Slot → Payload) :
    rollback log store = log.reverse.foldl (fun state entry => restore entry state) store := by
  simp [rollback]

theorem rollback_append (older newer : List (Slot × Payload))
    (store : Slot → Payload) :
    rollback (older ++ newer) store = rollback older (rollback newer store) := by
  simp [rollback, List.foldr_append]

/-- Coalescing a log of pairs, at the slot of each entry: within one interval, only the first
old payload for each slot affects rollback to the interval's beginning. -/
abbrev coalesceFrom (seen : List Slot) (log : List (Slot × Payload)) : List (Slot × Payload) :=
  Logged.coalesceFrom Prod.fst seen log

abbrev coalesce (log : List (Slot × Payload)) : List (Slot × Payload) :=
  coalesceFrom [] log

/-- Each interval is transformed independently. Empty intervals retain repeated
marks; the transformation never silently combines neighboring intervals. -/
abbrev coalesceIntervals (intervals : List (List (Slot × Payload))) :
    List (List (Slot × Payload)) :=
  intervals.map coalesce

/-- One interval can be coalesced for every current store, including stores
not produced by the logged writes. The complete slot payload is preserved. -/
theorem rollback_coalesce (log : List (Slot × Payload)) (store : Slot → Payload) :
    rollback (coalesce log) store = rollback log store :=
  restore_keyed.foldr_coalesce log store

theorem coalesce_length_le (log : List (Slot × Payload)) :
    (coalesce log).length ≤ log.length :=
  (Logged.coalesceFrom_sublist [] log).length_le

/-- Coalescing compares only slots, so it commutes with any change of
payload representation. -/
theorem coalesce_map_payload {Stored : Type w} (encode : Payload → Stored)
    (log : List (Slot × Payload)) :
    (coalesce log).map (fun entry => (entry.1, encode entry.2)) =
      coalesce (log.map fun entry => (entry.1, encode entry.2)) :=
  Logged.coalesceFrom_map (key := Prod.fst) (fun entry => (entry.1, encode entry.2))
    (fun _ => rfl) [] log

/-- A coalesced interval still records every distinct written slot.
It preserves address-only tests; it does not preserve write counts. -/
theorem coalesce_slot_support (log : List (Slot × Payload)) (slot : Slot) :
    slot ∈ (coalesce log).map Prod.fst ↔ slot ∈ log.map Prod.fst := by
  simpa using Logged.mem_coalesceFrom_keys (key := Prod.fst) [] log slot

/-- Coalescing only removes whole historical entries, preserving the order and
complete payloads of those retained. -/
theorem coalesceFrom_sublist (log : List (Slot × Payload)) (seen : List Slot) :
    List.Sublist (coalesceFrom seen log) log :=
  Logged.coalesceFrom_sublist seen log

theorem coalesceFrom_distinct_slots (log : List (Slot × Payload)) (seen : List Slot) :
    (coalesceFrom seen log).Pairwise (fun left right => left.1 ≠ right.1) :=
  (Logged.coalesceFrom_pairwise seen log).2

/-- Store observation after undoing the suffix: the store of the rollback to `mark`. The
correspondence theorems use computed in-bounds marks; an invalid raw runtime mark is not
modeled. -/
def rollbackAt (log : List (Slot × Payload)) (mark : Nat)
    (store : Slot → Payload) : Slot → Payload :=
  (Logged.rollback restore ⟨store, log⟩ mark).store

/-- Additional writes after compaction can be undone before rolling back any
older marked interval. -/
theorem rollback_coalesceIntervals_append
    (intervals : List (List (Slot × Payload))) (later : List (Slot × Payload))
    (store : Slot → Payload) :
    rollback ((coalesceIntervals intervals).flatten ++ later) store =
      rollback (intervals.flatten ++ later) store := by
  simp only [rollback_append]
  exact restore_keyed.foldr_coalesceIntervals intervals (rollback later store)

/-- New writes after compaction also preserve every older marked rollback,
not only the oldest interval boundary. -/
theorem rollbackAt_coalesceIntervals_append
    (intervals : List (List (Slot × Payload))) (boundary : Nat)
    (later : List (Slot × Payload)) (store : Slot → Payload) :
    rollbackAt ((coalesceIntervals intervals).flatten ++ later)
        (boundaryMark (coalesceIntervals intervals) boundary) store =
      rollbackAt (intervals.flatten ++ later) (boundaryMark intervals boundary) store := by
  simp only [rollbackAt, Logged.rollback,
    List.drop_append_of_le_length (boundaryMark_le _ _), List.foldr_append]
  exact restore_keyed.rollback_coalesceIntervals intervals boundary (rollback later store)

/-- Positive control: repeated writes within one interval really disappear. -/
example : coalesce ([(0, 7), (1, 4), (0, 9)] : List (Nat × Nat)) = [(0, 7), (1, 4)] := by
  decide

/-- Two intervals retain both saved values of a repeatedly written slot. -/
example : coalesceIntervals ([[(0, 0)], [(0, 1)]] : List (List (Nat × Nat))) =
    [[(0, 0)], [(0, 1)]] := by
  decide

/-- Global coalescing preserves the outer rollback, but cannot preserve an
inner mark: old value 0, then old value 1, with current value 2. No offset in
the globally coalesced log recovers the required inner value 1. -/
theorem global_coalescing_loses_inner_boundary (mark : Nat) :
    rollbackAt (coalesce ([(0, 0), (0, 1)] : List (Nat × Nat))) mark (fun _ => 2) 0 ≠
      rollbackAt [(0, 0), (0, 1)] 1 (fun _ => 2) 0 := by
  cases mark <;> simp [coalesce, coalesceFrom, Logged.coalesceFrom, rollbackAt, Logged.rollback,
    restore]

/-! ## Forgetting slots outside the live rollback support

An older choice observes only its protected prefix. Entries for slots outside
every live choice's prefix may therefore be removed, but the theorem is now
restricted to that support, not equality of all initialized storage. Current
goals must remain separately rooted; this operation changes only the undo log.
-/

/-- Retain only history for slots observable by the remaining rollback clients. -/
def retainLive (live : Slot → Bool) (log : List (Slot × Payload)) :
    List (Slot × Payload) :=
  log.filter (fun entry => live entry.1)

/-- Restoring a slot never consults the current payload of another slot. -/
theorem rollback_congr_at (log : List (Slot × Payload))
    (left right : Slot → Payload) (slot : Slot) (same : left slot = right slot) :
    rollback log left slot = rollback log right slot :=
  restore_keyed.foldr_congr log same

theorem rollback_retainLive (live : Slot → Bool) (log : List (Slot × Payload))
    (store : Slot → Payload) (slot : Slot) (observed : live slot = true) :
    rollback (retainLive live log) store slot = rollback log store slot :=
  restore_keyed.foldr_filter live log store observed

/-- Drop dead-slot history and coalesce separately within each marked interval. -/
def compactLiveIntervals (live : Slot → Bool)
    (intervals : List (List (Slot × Payload))) : List (List (Slot × Payload)) :=
  intervals.map (fun interval => coalesce (retainLive live interval))

theorem rollback_compactLiveIntervals (live : Slot → Bool)
    (intervals : List (List (Slot × Payload))) (store : Slot → Payload)
    (slot : Slot) (observed : live slot = true) :
    rollback (compactLiveIntervals live intervals).flatten store slot =
      rollback intervals.flatten store slot := by
  have coalesced := congrFun (restore_keyed.foldr_coalesceIntervals
    (intervals.map (List.filter fun entry => live entry.1)) store) slot
  rw [Logged.coalesceIntervals, List.map_map, ← List.filter_flatten] at coalesced
  exact coalesced.trans (restore_keyed.foldr_filter live intervals.flatten store observed)

/-- Every retained marked rollback has exactly the same observed slots after
filtering and coalescing. Marks are translated by actual retained lengths. -/
theorem rollbackAt_compactLiveIntervals (live : Slot → Bool)
    (intervals : List (List (Slot × Payload))) (boundary : Nat)
    (store : Slot → Payload) (slot : Slot) (observed : live slot = true) :
    rollbackAt (compactLiveIntervals live intervals).flatten
        (boundaryMark (compactLiveIntervals live intervals) boundary) store slot =
      rollbackAt intervals.flatten (boundaryMark intervals boundary) store slot := by
  simp only [rollbackAt, Logged.rollback, drop_boundaryMark, compactLiveIntervals,
    ← List.map_drop]
  exact rollback_compactLiveIntervals live (intervals.drop boundary) store slot observed

/-- Undoing arbitrary later writes before an older retained boundary keeps the
same live-slot guarantee; no assumption restricts which slots later writes use. -/
theorem rollbackAt_compactLiveIntervals_append (live : Slot → Bool)
    (intervals : List (List (Slot × Payload))) (boundary : Nat)
    (later : List (Slot × Payload)) (store : Slot → Payload)
    (slot : Slot) (observed : live slot = true) :
    rollbackAt ((compactLiveIntervals live intervals).flatten ++ later)
        (boundaryMark (compactLiveIntervals live intervals) boundary) store slot =
      rollbackAt (intervals.flatten ++ later)
        (boundaryMark intervals boundary) store slot := by
  simp only [rollbackAt, Logged.rollback,
    List.drop_append_of_le_length (boundaryMark_le _ _), List.foldr_append]
  exact rollbackAt_compactLiveIntervals live intervals boundary
    (rollback later store) slot observed

/-- Specialization to a live goal-stack prefix; an individual choice can
observe any shorter prefix without requiring equality above its height. -/
theorem rollbackAt_compact_prefix
    (intervals : List (List (Nat × Payload))) (boundary protectedHeight choiceHeight : Nat)
    (store : Nat → Payload) (choiceBound : choiceHeight ≤ protectedHeight)
    (slot : Nat) (belowChoice : slot < choiceHeight) :
    rollbackAt (compactLiveIntervals (fun index => decide (index < protectedHeight))
        intervals).flatten
        (boundaryMark (compactLiveIntervals (fun index => decide (index < protectedHeight))
          intervals) boundary) store slot =
      rollbackAt intervals.flatten (boundaryMark intervals boundary) store slot := by
  exact rollbackAt_compactLiveIntervals _ intervals boundary store slot
    (by simpa using Nat.lt_of_lt_of_le belowChoice choiceBound)

/-- A future mark is relative to the new log end. Undoing only subsequent
writes does not inspect older history at all, including discarded high slots. -/
theorem rollbackAt_append_future (older later : List (Slot × Payload))
    (offset : Nat) (store : Slot → Payload) :
    rollbackAt (older ++ later) (older.length + offset) store =
      rollbackAt later offset store := by
  simp [rollbackAt, Logged.rollback, List.drop_append, List.drop_eq_nil_of_le, Nat.le_add_right]

/-- Replacement of any older history preserves a future marked rollback on
the entire store, even if future choices protect a larger prefix. -/
theorem rollbackAt_future_history_independent
    (oldHistory newHistory later : List (Slot × Payload))
    (offset : Nat) (store : Slot → Payload) :
    rollbackAt (newHistory ++ later) (newHistory.length + offset) store =
      rollbackAt (oldHistory ++ later) (oldHistory.length + offset) store := by
  rw [rollbackAt_append_future, rollbackAt_append_future]

/-- A necessary scope control: dropping slot 1 preserves prefix [0,1), but
does not preserve rollback's value at the discarded slot itself. -/
example :
    rollback (retainLive (fun index => decide (index < 1))
      ([(0, 4), (1, 7)] : List (Nat × Nat))) (fun _ => 9) 1 = 9 ∧
    rollback [(0, 4), (1, 7)] (fun _ => 9) 1 = 7 := by
  decide

end Mettapedia.Machines.MarkedUndoLog
