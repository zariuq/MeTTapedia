module

public import Mettapedia.Machines.RankedLookup

/-!
# A dense prefix of an ordered environment

A substitution can be a list of images with shadowing. A complete
dense layout allows direct indexing, but an initial interval already
suffices. Look in the first interval with its inverse numbering, then
scan only the residual list. The suffix may repeat keys from either
part of the environment. The first occurrence still decides.

The same law applies to increasing binder slots, a spine in reverse
order and a prefix of any partially invertible numbering.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RankedLookup

open Mettapedia.Data.List.OrderedOccurrenceCursor

variable {α : Type} {left right : OrderedSpace α} {rank : Nat → Nat}

theorem find_append (key : Nat) :
    find (left ++ right) key =
      if key ∈ keys left then find left key else find right key := by
  have size : (keys left).length = left.length := List.length_map _
  have joined : keys (left ++ right) = keys left ++ keys right := List.map_append
  unfold find seek
  rw [joined,List.idxOf_append]
  split
  · next mem =>
    exact List.getElem?_append_left (size ▸ List.idxOf_lt_length_of_mem mem)
  · rw [size,List.getElem?_append_right (by omega),Nat.add_sub_cancel]

/-- Every in-range address in the prefix has exactly its own key.
Ranks outside the prefix require no information about the suffix. -/
def Indexed (left : OrderedSpace α) (rank : Nat → Nat) : Prop :=
  ∀ i (inRange : i < left.length) key, rank key = i ↔ left[i].identity = key

theorem Indexed.distinct (indexed : Indexed left rank) : (keys left).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj equal
  simp only [keys,List.length_map,List.getElem_map] at hi hj equal
  exact ((indexed i hi _).mpr equal).symm.trans ((indexed j hj _).mpr rfl)

theorem Indexed.mem (indexed : Indexed left rank) (key : Nat) :
    key ∈ keys left ↔ rank key < left.length := by
  constructor
  · intro found
    obtain ⟨entry,atRow,rfl⟩ := List.mem_map.mp found
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp atRow
    rwa [(indexed i hi _).mpr rfl]
  · intro hr
    exact List.mem_map.mpr ⟨_,List.getElem_mem hr,(indexed _ hr _).mp rfl⟩

/-- A rank is used only when it is below the first unverified position. -/
def readPrefix (rows : OrderedSpace α) (n : Nat) (rank : Nat → Nat) (key : Nat) :=
  if rank key < n then rows[rank key]? else find (rows.drop n) key

theorem Indexed.read (indexed : Indexed left rank) (tail : OrderedSpace α) (key : Nat) :
    readPrefix (left ++ tail) left.length rank key = find (left ++ tail) key := by
  simp only [readPrefix,find_append,indexed.mem]
  split
  · next h =>
    have same := (indexed _ h key).mp rfl
    have first := find_present indexed.distinct (List.getElem_mem h)
    rw [same] at first
    rw [List.getElem?_append_left h,List.getElem?_eq_getElem h,first]
  · simp

/-- Inspect rows only up to the first failed numbering prediction. -/
def matching (rows : OrderedSpace α) (predict : Nat → Nat) :=
  (List.range rows.length).findIdx fun i => (rows[i]?).map Occurrence.identity != some (predict i)

theorem matching_le (rows : OrderedSpace α) (predict : Nat → Nat) :
    matching rows predict ≤ rows.length := by
  simpa only [matching,List.length_range] using
    (List.findIdx_le_length (xs := List.range rows.length)
      (p := fun i => (rows[i]?).map Occurrence.identity != some (predict i)))

/-- The scan is maximal. The first excluded row, if present, really
violates the prediction, even when a later row happens to agree. -/
theorem first_mismatch (rows : OrderedSpace α) (predict : Nat → Nat)
    (short : matching rows predict < rows.length) :
    rows[matching rows predict].identity ≠ predict (matching rows predict) := by
  let p := fun i => (rows[i]?).map Occurrence.identity != some (predict i)
  have size : (List.range rows.length).findIdx p < (List.range rows.length).length := by
    rw [List.length_range]
    exact short
  have mismatch := List.findIdx_getElem (w := size)
  rw [List.getElem_range] at mismatch
  change p (matching rows predict) = true at mismatch
  simpa [p,List.getElem?_eq_getElem short] using mismatch

theorem matching_iff (rows : OrderedSpace α) (predict : Nat → Nat) (n : Nat) :
    n ≤ matching rows predict ↔ n ≤ rows.length ∧
      ∀ i (inRange : i < rows.length), i < n → rows[i].identity = predict i := by
  constructor
  · intro bound
    refine ⟨bound.trans (matching_le _ _),?_⟩
    intro i h hi
    have before : i < matching rows predict := hi.trans_le bound
    unfold matching at before
    have hit := List.not_of_lt_findIdx before
    simpa [List.getElem?_eq_getElem h] using hit
  · rintro ⟨size,agree⟩
    by_contra large
    have short : matching rows predict < n := by omega
    exact first_mismatch _ _ (short.trans_le size) (agree _ _ short)

theorem indexed_through (rows : OrderedSpace α) (predict : Nat → Nat) (n : Nat)
    (bound : n ≤ matching rows predict)
    (inverse : ∀ i, i < n → ∀ k, rank k = i ↔ predict i = k) :
    Indexed (rows.take n) rank := by
  intro i hi key
  rw [List.length_take] at hi
  have fits : i < rows.length := by omega
  have hit := ((matching_iff rows predict n).mp bound).2 i fits (by omega)
  rw [List.getElem_take,hit,inverse i (by omega)]

theorem read_through (rows : OrderedSpace α) (predict : Nat → Nat) (n : Nat)
    (bound : n ≤ matching rows predict)
    (inverse : ∀ i, i < n → ∀ k, rank k = i ↔ predict i = k) (key : Nat) :
    readPrefix rows n rank key = find rows key := by
  have size : n ≤ rows.length := bound.trans (matching_le _ _)
  have read := (indexed_through rows predict n bound inverse).read (rows.drop n) key
  simpa only [List.take_append_drop,List.length_take,Nat.min_eq_left size] using read

theorem forward (rows : OrderedSpace α) (n : Nat) (checked : n ≤ matching rows id)
    (key : Nat) : readPrefix rows n id key = find rows key :=
  read_through rows id n checked (fun _ _ _ => eq_comm) key

/-- Length is the sentinel for keys outside the spine. Natural
subtraction alone would alias them all with its first position. -/
def fromEnd (width i : Nat) := if i < width then width - 1 - i else width

theorem backward (rows : OrderedSpace α) (n : Nat)
    (checked : n ≤ matching rows (fromEnd rows.length)) (key : Nat) :
    readPrefix rows n (fromEnd rows.length) key = find rows key := by
  apply read_through rows (fromEnd rows.length) n checked _ key
  intro i hi k
  have width := checked.trans (matching_le _ _)
  unfold fromEnd
  split_ifs <;> omega

namespace Examples

def spine : OrderedSpace Nat := [⟨3,10⟩,⟨2,20⟩,⟨3,30⟩,⟨5,40⟩]

theorem shadowed :
    matching spine (fromEnd 4) = 2 ∧
    readPrefix spine 2 (fromEnd 4) 3 = some ⟨3,10⟩ ∧
    readPrefix spine 2 (fromEnd 4) 5 = some ⟨5,40⟩ ∧
    readPrefix spine 2 (fromEnd 4) 1 = none ∧
    readPrefix spine 2 (fun k => 3 - k) 5 ≠ find spine 5 := by decide

theorem unchecked_match :
    let rows : OrderedSpace Nat := [⟨1,17⟩,⟨1,44⟩]
    rows[1]?.map Occurrence.identity = some 1 ∧
    readPrefix rows 2 id 1 ≠ find rows 1 ∧
    readPrefix rows (matching rows id) id 1 = some ⟨1,17⟩ := by decide

end Examples

end Mettapedia.Machines.RankedLookup
