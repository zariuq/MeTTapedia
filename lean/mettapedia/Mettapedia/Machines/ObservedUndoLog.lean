module

public import Mettapedia.Machines.MarkedUndoLog
public import Mathlib.Data.List.Nodup

/-!
# The keys that need history

A search has several observers. Each reads some keys at its own mark.
A key needs an undo record only when two readers of that key see different
values. In particular a binding that only a retry sees can be restored now,
even when the current store holds a different value.

This concerns complete observations at the given marks. A client with
indirect reads must include the reachable keys at each mark. Observing
variable order, for instance, can require more keys than printing a term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ObservedUndoLog

open MarkedUndoLog (Logged)
open MarkedUndoLog.Logged (Keyed restore restore_keyed)

universe u v w
variable {Key : Type u} [DecidableEq Key] {Value : Key → Type v} {I : Type w}

/-- Retain all records of selected keys. The others have a single
value at every mark, which can differ from their current value. -/
def project (L : Keyed Value) (keep : Key → Bool) (fixed : ∀ k, Value k) : Keyed Value :=
  ⟨fun k => if keep k then L.store k else fixed k, L.log.filter fun r => keep r.1⟩

/-- Count the retained prefix. Two marks can become one. -/
def offset (L : Keyed Value) (keep : Key → Bool) (mark : ℕ) : ℕ :=
  ((L.log.take mark).filter fun r => keep r.1).length

omit [DecidableEq Key] in
theorem offset_mono (L : Keyed Value) (keep : Key → Bool) :
    ∀ ⦃i j⦄, i ≤ j → offset L keep i ≤ offset L keep j := by
  intro i j le
  have pre : L.log.take i <+: L.log.take j := by
    have h := List.take_prefix i (L.log.take j)
    simpa only [List.take_take, Nat.min_eq_left le] using h
  exact (pre.filter (fun r => keep r.1)).length_le

/-- Projection commutes with rollback, including the remaining history.
This applies repeatedly even if the next retry precedes the last one. -/
theorem rollback_project (L : Keyed Value) (keep : Key → Bool)
    (fixed : ∀ k, Value k) (mark : ℕ) :
    (project L keep fixed).rollback restore (offset L keep mark) =
      project (L.rollback restore mark) keep fixed := by
  let test := fun r : (k : Key) × Value k => keep r.1
  have split : (project L keep fixed).log =
      (L.log.take mark).filter test ++ (L.log.drop mark).filter test := by
    rw [← List.filter_append, List.take_append_drop]
    rfl
  have drop : (project L keep fixed).log.drop (offset L keep mark) =
      (L.log.drop mark).filter test := by
    rw [split]
    exact List.drop_left
  have take : (project L keep fixed).log.take (offset L keep mark) =
      (L.log.take mark).filter test := by
    rw [split]
    exact List.take_left
  simp only [Logged.rollback, drop, take]
  refine congrArg (fun s => Logged.mk s ((L.log.take mark).filter test)) ?_
  funext k
  have keyed := restore_keyed (Value := Value)
  by_cases kept : keep k = true
  · have same : (project L keep fixed).store k = L.store k := by simp [project, kept]
    exact (keyed.foldr_filter keep (L.log.drop mark) _ kept).trans
      ((keyed.foldr_congr (L.log.drop mark) same).trans (by simp [kept]))
  · have other : ∀ r ∈ (L.log.drop mark).filter test, r.1 ≠ k := by
      intro r mem eq
      exact kept (eq ▸ (List.mem_filter.mp mem).2)
    exact (keyed.foldr_of_ne _ _ other).trans (by simp [project, kept])

/-- Source and replacement may place the marks differently. -/
def Preserves (L : Keyed Value) (mark : I → ℕ) (reads : I → Key → Prop)
    (K : Keyed Value) (atMark : I → ℕ) : Prop :=
  ∀ i k, reads i k →
    (K.rollback restore (atMark i)).store k = (L.rollback restore (mark i)).store k

def Varies (L : Keyed Value) (mark : I → ℕ) (reads : I → Key → Prop) (k : Key) : Prop :=
  ∃ i j, reads i k ∧ reads j k ∧
    (L.rollback restore (mark i)).store k ≠ (L.rollback restore (mark j)).store k

theorem project_preserves_iff (L : Keyed Value) (mark : I → ℕ) (reads : I → Key → Prop)
    (keep : Key → Bool) (fixed : ∀ k, Value k) :
    Preserves L mark reads (project L keep fixed) (offset L keep ∘ mark) ↔
      ∀ i k, reads i k → keep k = false → fixed k = (L.rollback restore (mark i)).store k := by
  constructor
  · intro h i k read gone
    have e := h i k read
    rw [Function.comp_apply, rollback_project] at e
    simpa [project, gone] using e
  · intro h i k read
    rw [Function.comp_apply, rollback_project]
    cases eq : keep k with
    | true => simp [project, eq]
    | false => simpa [project, eq] using h i k read eq

/-- If two observations disagree, any representation by keyed undo
records needs an entry for that key. No order on the readers is needed. -/
theorem Varies.required {L K : Keyed Value} {mark atMark : I → ℕ}
    {reads : I → Key → Prop} {k : Key} (varies : Varies L mark reads k)
    (correct : Preserves L mark reads K atMark) :
    k ∈ K.log.map Sigma.fst := by
  obtain ⟨i, j, ri, rj, ne⟩ := varies
  by_contra absent
  have constant (t : ℕ) : (K.rollback restore t).store k = K.store k := by
    apply Logged.rollback_of_unlogged (restore_keyed (Value := Value)).toLocalUndo
    intro r mem eq
    exact absent (List.mem_map.mpr ⟨r, List.mem_of_mem_drop mem, eq⟩)
  apply ne
  rw [← correct i k ri, ← correct j k rj, constant, constant]

/-- Exactly the varying keys need history. A fixed value for a discarded
key can be taken from any of its readers, or chosen freely if it has none. -/
theorem can_project_iff (L : Keyed Value) (mark : I → ℕ) (reads : I → Key → Prop)
    (keep : Key → Bool) :
    (∃ fixed, Preserves L mark reads (project L keep fixed) (offset L keep ∘ mark)) ↔
      ∀ k, Varies L mark reads k → keep k = true := by
  classical
  constructor
  · rintro ⟨fixed, h⟩ k change
    obtain ⟨r, mem, rfl⟩ := List.mem_map.mp (change.required h)
    exact (List.mem_filter.mp mem).2
  · intro needs
    let fixed := fun k => if h : ∃ i, reads i k then
        (L.rollback restore (mark h.choose)).store k else L.store k
    refine ⟨fixed, (project_preserves_iff ..).2 ?_⟩
    intro i k read gone
    have seen : ∃ i, reads i k := ⟨i, read⟩
    dsimp [fixed]
    rw [dite_eq_left seen]
    by_contra diff
    have yes := needs k ⟨seen.choose, i, seen.choose_spec, read, diff⟩
    simp [gone] at yes

/-- For a single-assignment trail, retaining just the varying keys also
minimizes the number of records among all correct keyed undo logs. -/
theorem minimal_length {L K : Keyed Value} {mark atMark : I → ℕ}
    {reads : I → Key → Prop} (single : (L.log.map Sigma.fst).Nodup)
    (keep : Key → Bool) (exactKeys : ∀ k, keep k = true ↔ Varies L mark reads k)
    (fixed : ∀ k, Value k) (correct : Preserves L mark reads K atMark) :
    (project L keep fixed).log.length ≤ K.log.length := by
  have sub : (project L keep fixed).log.Sublist L.log := List.filter_sublist
  have distinct := (sub.map Sigma.fst).nodup single
  have incl : (project L keep fixed).log.map Sigma.fst ⊆ K.log.map Sigma.fst := by
    intro k mem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    exact ((exactKeys _).mp (List.mem_filter.mp hr).2).required correct
  simpa only [List.length_map] using distinct.length_le_of_subset incl

/-- Both bounds are attained by one projection. The comparison even
allows a replacement log to place its marks at arbitrary offsets. -/
theorem exists_minimum (L : Keyed Value) (mark : I → ℕ) (reads : I → Key → Prop)
    (single : (L.log.map Sigma.fst).Nodup) :
    ∃ (keep : Key → Bool) (fixed : ∀ k, Value k),
      Preserves L mark reads (project L keep fixed) (offset L keep ∘ mark) ∧
      (∀ k, keep k = true ↔ Varies L mark reads k) ∧
      ∀ (K : Keyed Value) (atMark : I → ℕ), Preserves L mark reads K atMark →
        (project L keep fixed).log.length ≤ K.log.length := by
  classical
  let keep := fun k => decide (Varies L mark reads k)
  have exactKeys : ∀ k, keep k = true ↔ Varies L mark reads k := by simp [keep]
  obtain ⟨fixed, correct⟩ :=
    (can_project_iff L mark reads keep).2 fun k => (exactKeys k).mpr
  exact ⟨keep, fixed, correct, exactKeys, fun _ _ => minimal_length single keep exactKeys fixed⟩

/-- Replace a live value without growing the undo log. -/
def replace (L : Keyed Value) (k : Key) (x : Value k) : Keyed Value :=
  ⟨Function.update L.store k x, L.log⟩

/-- An in-place change is invisible to every saved observer exactly when
each observer of that key rolls back through an existing undo record.
The current execution is the writer. It sees the new value. -/
theorem replace_preserves_iff (L : Keyed Value) (mark : I → ℕ) (reads : I → Key → Prop)
    (k : Key) (x : Value k) (changed : x ≠ L.store k) :
    Preserves L mark reads (replace L k x) mark ↔
      ∀ i, reads i k → ∃ r ∈ L.log.drop (mark i), r.1 = k := by
  have keyed := restore_keyed (Value := Value)
  constructor
  · intro h i read
    by_contra none
    push Not at none
    have old := Logged.rollback_of_unlogged keyed.toLocalUndo L (mark i) (k := k) none
    have new := Logged.rollback_of_unlogged keyed.toLocalUndo (replace L k x) (mark i)
      (k := k) none
    apply changed
    have eq := new.symm.trans ((h i k read).trans old)
    simpa [replace] using eq
  · intro safe i j read
    refine Logged.rollback_congr_at (L := replace L k x) (L' := L) keyed rfl
      (mark i) (k := j) ?_
    by_cases same : j = k
    · subst j
      exact Or.inr (safe i read)
    · exact Or.inl (Function.update_of_ne same _ _)

/-- A saved vector length is an upper bound on the roots a retry can
read. In particular a younger root can be overwritten repeatedly, even
with multiple pending retries and no entry for the root in the log. -/
theorem replace_above_prefix {V : ℕ → Type v} (L : Keyed V) (mark size : I → ℕ)
    (k : ℕ) (x : V k) (fresh : ∀ i, size i ≤ k) :
    Preserves L mark (fun i j => j < size i) (replace L k x) mark := by
  intro i j read
  have ne : j ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le read (fresh i))
  exact Logged.rollback_congr_at (L := replace L k x) (L' := L)
    (restore_keyed (Value := V)) rfl (mark i) (k := j)
    (Or.inl (Function.update_of_ne ne _ _))

namespace Controls

/-- Two slots were written. The first is only read before its write,
the second only after its write. Neither one needs any history. -/
def exampleLog : Keyed (fun _ : Bool => Nat) :=
  ((⟨fun _ => 0, []⟩ : Keyed (fun _ : Bool => Nat)).write false 1).write true 2

def exampleMark (later : Bool) : Nat := if later then 2 else 0

theorem disjoint_reads :
    Preserves exampleLog exampleMark (fun i k => i = k)
      (project exampleLog (fun _ => false) (fun k => if k then 2 else 0)) (fun _ => 0) := by
  rintro i k rfl
  cases i <;> decide

/-- One additional observation forces a record in every implementation
of the keyed log. The current value of the first slot is now visible. -/
theorem shared_read_needs_history (K : Keyed (fun _ : Bool => Nat)) (marks : Bool → ℕ)
    (ok : Preserves exampleLog exampleMark (fun i k => i = k ∨ k = false) K marks) :
    false ∈ K.log.map Sigma.fst := by
  apply Varies.required _ ok
  exact ⟨false, true, Or.inl rfl, Or.inr rfl, by decide⟩

/-- An earlier write protects the old reader. A reader stopped *after*
that same write rules out the in-place change. -/
theorem overwrite_boundary :
    Preserves exampleLog exampleMark (fun i k => i = k) (replace exampleLog false 8) exampleMark ∧
    ¬ Preserves exampleLog exampleMark (fun _ k => k = false) (replace exampleLog false 8)
      exampleMark := by
  constructor
  · rintro i k rfl
    cases i <;> decide
  · intro h
    obtain ⟨r, mem, _⟩ :=
      (replace_preserves_iff exampleLog exampleMark (fun _ k => k = false) false 8
        (by decide)).mp h true rfl
    exact List.not_mem_nil (a := r) mem

end Controls

end Mettapedia.Machines.ObservedUndoLog
