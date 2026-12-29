module

public import Mettapedia.Data.List.OrderedOccurrenceCursor
public import Mettapedia.Machines.StableNumberCompaction

/-!
# Reading occurrences after a change of order

A compacted index can provide the rank of a fact in one order while
a context stores facts in another order. Retain the identity of the
requested occurrence. Compare that identity at the suggested position
and locate it in the current layout on a miss. The check is valid even
for an out-of-range suggestion. Distinct occurrences may have equal
payloads.

A bare rank works everywhere exactly when the two orders agree. It
can still work locally, for instance on an unchanged prefix.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RankedLookup

open Mettapedia.Data.List.OrderedOccurrenceCursor
open StableNumberCompaction

variable {α : Type}

def keys (rows : OrderedSpace α) := rows.map Occurrence.identity

def seek (rows : OrderedSpace α) (key : Nat) := (keys rows).idxOf key

def find (rows : OrderedSpace α) (key : Nat) : Option (Occurrence α) :=
  rows[seek rows key]?

def guarded (rows : OrderedSpace α) (key hint : Nat) : Option (Occurrence α) :=
  match rows[hint]? with
  | none => find rows key
  | some entry =>
    if entry.identity == key then some entry else find rows key

variable {xs ys : OrderedSpace α} {row : Occurrence α}

theorem seek_position (distinct : (keys xs).Nodup) {i : Nat} (h : i < xs.length) :
    seek xs xs[i].identity = i := by
  have bound : i < (keys xs).length := by simpa [keys]
  simpa only [seek,keys,List.getElem_map] using distinct.idxOf_getElem i bound

theorem find_present (distinct : (keys xs).Nodup) (mem : row ∈ xs) :
    find xs row.identity = some row := by
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp mem
  rw [find,seek_position distinct h,List.getElem?_eq_getElem h]

theorem find_absent {key : Nat} (miss : key ∉ keys xs) :
    find xs key = none := by
  rw [find,seek,List.idxOf_eq_length_iff.mpr miss]
  simp [keys]

theorem guarded_exact (distinct : (keys xs).Nodup) (key hint : Nat) :
    guarded xs key hint = find xs key := by
  unfold guarded
  cases h : xs[hint]? with
  | none => rfl
  | some r =>
    change (if r.identity == key then some r else find xs key) = _
    split
    · next equal =>
      rw [← beq_iff_eq.mp equal]
      exact (find_present distinct (List.mem_of_getElem? h)).symm
    · rfl

theorem changed_order (distinct : (keys xs).Nodup) (order : xs.Perm ys)
    (key hint : Nat) :
    guarded ys key hint = find xs key := by
  have moved : (keys xs).Perm (keys ys) := order.map _
  have unique := moved.nodup_iff.mp distinct
  rw [guarded_exact unique]
  by_cases mem : key ∈ keys xs
  · obtain ⟨r,live,rfl⟩ := List.mem_map.mp mem
    rw [find_present distinct live, find_present unique (order.mem_iff.mp live)]
  · rw [find_absent mem,find_absent (mt moved.mem_iff.mpr mem)]

/-- The order of the questions is independent of the order of the
store. Exact list equality includes missing keys and repeated reads. -/
theorem requests (distinct : (keys xs).Nodup) (order : xs.Perm ys)
    (jobs : List (Nat × Nat)) :
    jobs.map (fun p => guarded ys p.1 p.2) = jobs.map (fun p => find xs p.1) :=
  List.map_congr_left fun _ _ => changed_order distinct order _ _

/-- A rank can be used without a comparison at every position iff
the physical order of these occurrences is the indexing order. -/
theorem rank_exact_iff (distinct : (keys xs).Nodup) (size : ys.length = xs.length) :
    (∀ entry ∈ xs, ys[seek xs entry.identity]? = some entry) ↔ ys = xs := by
  constructor
  · intro usable
    apply List.ext_get size
    intro i _ h
    have same := usable xs[i] (List.getElem_mem h)
    rw [seek_position distinct h,List.getElem?_eq_getElem (by omega)] at same
    exact Option.some.inj same
  · rintro rfl r h
    exact find_present distinct h

theorem prefix_lookup (distinct : (keys xs).Nodup)
    {left right : OrderedSpace α} (shape : xs = left ++ right)
    (more : OrderedSpace α) (mem : row ∈ left) :
    (left ++ more)[seek xs row.identity]? = some row := by
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp mem
  subst xs
  have idx := seek_position distinct (i := i) (by simp; omega)
  rw [List.getElem_append_left h] at idx
  rw [idx,List.getElem?_append_left h,List.getElem?_eq_getElem h]

/-- A rank from a bit set is still a valid suggestion after the live
context has been reordered. Stable compaction alone allows reading that
rank without inspection. A later permutation requires the guard. -/
theorem packed_lookup (distinct : (keys xs).Nodup) {mask : List Bool}
    (size : mask.length = xs.length) (layout : (pack mask xs).Perm ys)
    {i : Nat} (live : mask[i]? = some true) (atRow : xs[i]? = some row) :
    guarded ys row.identity (rank mask i) = some row := by
  have kept : (keys (pack mask xs)).Nodup :=
    distinct.sublist ((pack_sublist mask xs).map Occurrence.identity)
  have entry := (relocated_lookup mask xs size i live).trans atRow
  exact (changed_order kept layout _ _).trans (find_present kept (List.mem_of_getElem? entry))

/-- The mask can be indexed in the order chosen by the allocator,
while rendering uses a separate order chosen by the consumer. -/
theorem rank_limit {mask : List Bool}
    (size : mask.length = xs.length) (count : ys.length = (pack mask xs).length) :
    (∀ i, mask[i]? = some true → ys[rank mask i]? = xs[i]?) ↔ ys = pack mask xs := by
  constructor
  · intro read
    apply List.ext_get count
    intro k h1 h2
    have bound := h2
    rw [pack_length mask xs size] at bound
    obtain ⟨i, live, eq⟩ := rank_surjective mask k bound
    have align := (read i live).trans (relocated_lookup mask xs size i live).symm
    rw [eq,List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2] at align
    exact Option.some.inj align
  · rintro rfl i live
    exact relocated_lookup _ _ size i live

namespace Examples

def rows : OrderedSpace Nat := [⟨7, 11⟩, ⟨8, 77⟩, ⟨9, 22⟩, ⟨11, 11⟩]
def layout : OrderedSpace Nat := [⟨9, 22⟩, ⟨11, 11⟩, ⟨7, 11⟩]
def mask := [true,false,true,true]

theorem reordered :
    layout[rank mask 0]? = some ⟨9,22⟩ ∧
    layout[rank mask 0]? ≠ rows[0]? ∧
    guarded layout 7 (rank mask 0) = rows[0]? ∧
    guarded layout 8 (rank mask 1) = none ∧
    guarded layout 11 450 = some ⟨11,11⟩ := by
  decide

theorem matching_payload :
    (layout[rank mask 3]?).map Occurrence.value = (rows[3]?).map Occurrence.value ∧
    layout[rank mask 3]? ≠ rows[3]? ∧
    guarded layout 11 (rank mask 3) = rows[3]? := by
  decide

/-- An identity must identify a single live occurrence. -/
theorem reused_number :
    let repeated : OrderedSpace Nat := [⟨7,11⟩, ⟨7,22⟩]
    guarded repeated 7 0 ≠ guarded repeated 7 1 := by
  decide

end Examples

end Mettapedia.Machines.RankedLookup
