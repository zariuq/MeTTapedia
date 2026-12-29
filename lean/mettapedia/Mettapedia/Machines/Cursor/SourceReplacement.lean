module

public import Mettapedia.Machines.Cursor.ScopedPublication

/-!
# Replacing one contribution to an ordered clause space

The maximal unchanged prefix preserves occurrence identities, even for
equal clauses. Its remaining positions are retired. Later matches cannot
recover their old positions after the first displacement.

During loading, the expanding reader sees exactly the confirmed prefix.
Other readers can keep reading the preceding edition through publication.
Slots of other sources are outside the edit, including other contributions
to the same predicate. Clause values may be taken modulo renaming.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.SourceReplacement

open StampedSnapshots ScopedPublication

variable {V : Type}

abbrev Rows (V : Type) := List (Nat × V)

section Reuse

variable [DecidableEq V]

def unchanged : Rows V → List V → Rows V
  | (i,x) :: old, y :: next =>
      if x = y then (i,x) :: unchanged old next else []
  | _, _ => []

theorem common (old : Rows V) (next : List V) :
    unchanged old next <+: old ∧ (unchanged old next).map Prod.snd <+: next := by
  induction old generalizing next with
  | nil => simp [unchanged]
  | cons p old ih =>
    obtain ⟨i,x⟩ := p
    cases next with
    | nil => simp [unchanged]
    | cons y ys =>
      by_cases h : x = y
      · subst y
        simpa [unchanged] using ih ys
      · simp [unchanged, h]

theorem longest {old rows : Rows V} {next : List V}
    (occurrences : rows <+: old) (values : rows.map Prod.snd <+: next) :
    rows <+: unchanged old next := by
  induction rows generalizing old next with
  | nil => exact List.nil_prefix
  | cons p tail ih =>
    obtain ⟨i,x⟩ := p
    cases old with
    | nil => simp at occurrences
    | cons q earlier =>
      obtain ⟨rfl, hp⟩ := List.cons_prefix_cons.mp occurrences
      cases next with
      | nil => simp at values
      | cons y later =>
        obtain ⟨rfl,hv⟩ := List.cons_prefix_cons.mp values
        simpa [unchanged] using ih hp hv

theorem edition (old : Rows V) (next : List V) (added : Rows V)
    (tail : added.map Prod.snd = next.drop (unchanged old next).length) :
    (unchanged old next ++ added).map Prod.snd = next := by
  have p := List.prefix_iff_eq_take.mp (common old next).2
  rw [List.length_map] at p
  rw [List.map_append, p, tail, List.take_append_drop]

end Reuse

theorem duplicates_survive :
    unchanged [(7,1),(3,1),(8,2),(4,1)] [1,1,3,1] = [(7,1),(3,1)] := by decide

/-- Only confirmed old positions and newly allocated rows are in the new text. -/
def Valid (s : Store V) (owned : List Nat) (rows : Rows V) : Prop :=
  (rows.map Prod.fst).Nodup ∧ ∀ p ∈ rows,
    if p.1 ∈ owned then atTime s s.clock p.1 = some p
    else p.1 < s.next ∧ s.row p.1 = none

theorem valid_replacement [DecidableEq V] (s : Store V) (old added : Rows V) (next : List V)
    (distinct : (old.map Prod.fst ++ added.map Prod.fst).Nodup)
    (current : ∀ p ∈ old, atTime s s.clock p.1 = some p)
    (reserved : ∀ p ∈ added, p.1 < s.next ∧ s.row p.1 = none) :
    Valid s (old.map Prod.fst) (unchanged old next ++ added) := by
  have before := (common old next).1
  obtain ⟨ids,slots,diff⟩ := List.nodup_append.mp distinct
  constructor
  · rw [List.map_append]
    exact List.nodup_append.mpr ⟨(before.map Prod.fst).nodup ids, slots,
      fun i hi => diff i ((before.map Prod.fst).subset hi)⟩
  · intro p h
    rcases List.mem_append.mp h with h | h
    · have hp := before.subset h
      rw [ite_eq_left (List.mem_map_of_mem hp)]
      exact current p hp
    · have away : p.1 ∉ old.map Prod.fst :=
        fun hp => diff _ hp p.1 (List.mem_map_of_mem h) rfl
      rw [ite_eq_right away]
      exact reserved p h

def edit (owned : List Nat) (confirmed : Rows V) : Changes V := fun i =>
  match confirmed.lookup i with
  | some value => if i ∈ owned then .keep else .place value
  | none => if i ∈ owned then .retire else .keep

theorem by_position {rows : Rows V} (unique : (rows.map Prod.fst).Nodup)
    {p : Nat × V} (member : p ∈ rows) : rows.lookup p.1 = some p.2 := by
  induction rows with
  | nil => simp at member
  | cons q rows ih =>
    obtain ⟨i,v⟩ := q
    obtain ⟨outside,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with rfl | h
    · simp
    · have different : p.1 ≠ i := by
        intro hi
        apply outside
        change i ∈ rows.map Prod.fst
        rw [←hi]
        exact List.mem_map_of_mem h
      simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr different] using ih rest h

theorem absent {rows : Rows V} {i : Nat} (missing : i ∉ rows.map Prod.fst) :
    rows.lookup i = none := by
  apply List.lookup_eq_none_iff.mpr
  intro p h
  exact bne_iff_ne.mpr fun eq => missing (eq.symm ▸ List.mem_map_of_mem h)

theorem unrelated {owned : List Nat} {rows : Rows V} {i : Nat}
    (other : i ∉ owned) (outside : i ∉ rows.map Prod.fst) :
    edit owned rows i = .keep := by simp [edit, absent outside, other]

theorem removed {owned : List Nat} {rows : Rows V} {i : Nat}
    (ours : i ∈ owned) (outside : i ∉ rows.map Prod.fst) :
    edit owned rows i = .retire := by simp [edit, absent outside, ours]

variable {s : Store V} {owned : List Nat} {rows : Rows V}

theorem fresh (ok : Valid s owned rows) : Fresh s (edit owned rows) := by
  intro i v h
  unfold edit at h
  cases e : rows.lookup i with
  | none => simp [e] at h; split at h <;> contradiction
  | some x =>
    obtain ⟨l,r,parts,_⟩ := List.lookup_eq_some_iff.mp e
    have mem : (i,x) ∈ rows := by simp [parts]
    have hx := ok.2 _ mem
    by_cases included : i ∈ owned
    · simp [included,e] at h
    · simpa [included] using hx

theorem expansion (ok : Valid s owned rows) (n : Nat) :
    view s s.clock (edit owned (rows.take n)) (rows.map Prod.fst) = rows.take n := by
  let read (p : Nat × V) :=
    (edit owned (rows.take n) p.1).read p.1 (atTime s s.clock p.1)
  have visiblePart : (rows.take n).filterMap read = rows.take n := by
    refine (List.filterMap_congr (g := some) ?_).trans List.filterMap_some
    intro p h
    have found := by_position ((List.take_prefix n rows).map Prod.fst |>.nodup ok.1) h
    have usable := ok.2 _ (List.mem_of_mem_take h)
    by_cases old : p.1 ∈ owned
    · simp [read, edit, found, old, Edit.read, ite_eq_left old ▸ usable]
    · simp [read, edit, found, old, Edit.read]
  have pending : (rows.drop n).filterMap read = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro p h
    have away : p.1 ∉ (rows.take n).map Prod.fst := by
      intro earlier
      have later : p.1 ∈ (rows.drop n).map Prod.fst := List.mem_map_of_mem h
      rw [List.map_take] at earlier
      rw [List.map_drop] at later
      exact List.disjoint_left.mp (List.disjoint_take_drop ok.1 le_rfl) earlier later
    by_cases old : p.1 ∈ owned
    · simp [read, removed old away, Edit.read]
    · have info := ok.2 p ((List.drop_sublist n rows).subset h)
      rw [ite_eq_right old] at info
      simp [read, unrelated old away, Edit.read, atTime, info.2]
  rw [view, List.filterMap_map]
  change rows.filterMap read = _
  calc
    _ = (rows.take n ++ rows.drop n).filterMap read := by rw [List.take_append_drop]
    _ = rows.take n := by rw [List.filterMap_append, visiblePart, pending, List.append_nil]

theorem two_editions (ok : Valid s owned rows) (settled : Settled s)
    (time : Nat) (past : time ≤ s.clock) (ids : List Nat) :
    let published := publish s (edit owned rows)
    ids.filterMap (atTime published time) = ids.filterMap (atTime s time) ∧
    (rows.map Prod.fst).filterMap (atTime published (s.clock + 1)) = rows := by
  constructor
  · exact List.filterMap_congr fun i _ => keeps_past s _ (fresh ok) time i past
  · rw [published_order s _ settled]
    simpa using expansion ok rows.length

end Mettapedia.Machines.Cursor.SourceReplacement
