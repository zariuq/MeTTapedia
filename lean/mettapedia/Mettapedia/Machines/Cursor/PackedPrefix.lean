module

public import Mettapedia.Machines.StableNumberCompaction
public import Mettapedia.Machines.Cursor.RecordPositions

/-!
# Compacting a completed prefix, with a dense suffix

A producer can identify which results are needed beyond the current
block. A reference is checked against the entire numbering, including
retired entries. Only the payloads are packed. Retained entries in
earlier blocks never move again. Results in the open block are addressed
by their original position less the number already retired.

The mask is immutable once consumed. Prediction only licenses an
optimization if it covers future demand. Even with a wrong prediction,
a lookup at a retired coordinate fails without aliasing a new value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.PackedPrefix

open StableNumberCompaction

variable {α : Type}

def skipped (bits : List Bool) := bits.length - bits.count true

def position (bits : List Bool) (i : Nat) : Option Nat :=
  if i < bits.length then
    if bits[i]? = some true then some (rank bits i) else none
  else some (i - skipped bits)

def get (bits : List Bool) (column : List α) (i : Nat) : Option α :=
  (position bits i).bind fun k => column[k]?

def kept (bits : List Bool) (i : Nat) : Prop := bits[i]? ≠ some false

instance (bits : List Bool) (i : Nat) : Decidable (kept bits i) := by
  unfold kept
  infer_instance

variable {bits more : List Bool} {old block : List α}

/-- In-place packing can write a kept value of the next block to
its final position. This never overwrites an unexamined value. -/
theorem safe_destination (bits more : List Bool) (i : Nat) :
    rank (bits ++ more) (bits.length + i) ≤ bits.length + i - skipped bits := by
  have small := rank_le more i
  have n : bits.count true ≤ bits.length := List.count_le_length
  have full : bits.take (bits.length + i) = bits :=
    List.take_of_length_le (Nat.le_add_right _ _)
  simp only [skipped, rank, List.take_append, full, Nat.add_sub_cancel_left,
    List.count_append] at small ⊢
  omega

theorem suffix (bits : List Bool) (j : Nat) :
    position bits (bits.length + j) = some (bits.count true + j) := by
  have n : bits.count true ≤ bits.length := List.count_le_length
  simp only [position,skipped,ite_eq_right (by omega : ¬bits.length + j < bits.length)]
  congr 1
  omega

theorem get_exact (size : bits.length = old.length) (new : List α) (i : Nat) :
    get bits (pack bits old ++ new) i =
      if kept bits i then (old ++ new)[i]? else none := by
  have n := pack_length bits old size
  by_cases earlier : i < bits.length
  · have inOld : i < old.length := by omega
    rw [get, position, ite_eq_left earlier, List.getElem?_append_left inOld]
    cases bit : bits[i] with
    | false =>
      simp [kept, List.getElem?_eq_getElem earlier, bit]
    | true =>
      have live : bits[i]? = some true := by simp [earlier,bit]
      have inside : rank bits i < (pack bits old).length := by
        have h := rank_strict bits i bits.length live earlier
        simpa [rank,n] using h
      rw [ite_eq_left live, Option.bind_some, List.getElem?_append_left inside,
        relocated_lookup bits old size i live]
      simp [kept,live]
  · have outside := Nat.le_of_not_gt earlier
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le outside
    rw [get,suffix,Option.bind_some,List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega)]
    simp [kept,n,size]

/-- Close any number of rows together or close each block in turn.
The dense suffix is never reordered. -/
theorem close (size : bits.length = old.length) (more : List Bool) (block rest : List α) :
    pack (bits ++ more) (old ++ block) ++ rest =
      pack bits old ++ (pack more block ++ rest) := by
  rw [pack_append _ _ _ _ size, List.append_assoc]

theorem retained (size : bits.length = old.length) (fit : more.length = block.length)
    (tail : List α) (i : Nat) (used : kept (bits ++ more) i) :
    get (bits ++ more) (pack bits old ++ pack more block ++ tail) i =
      get bits (pack bits old ++ block ++ tail) i := by
  have previous : kept bits i := by
    intro lost
    apply used
    have low := (List.getElem?_eq_some_iff.mp lost).choose
    rw [List.getElem?_append_left low,lost]
  rw [← pack_append _ _ _ _ size,
      get_exact (by simp [size,fit] : (bits ++ more).length = (old ++ block).length),
      ite_eq_left used,List.append_assoc,List.append_assoc,get_exact size,ite_eq_left previous]

/-- After an earlier collection, the registered roots are an initial
segment of the new column. The difference is exactly the newly surviving
payloads in order, even if a new value is equal to an old one. -/
theorem new_roots (size : bits.length = old.length) (more : List Bool) (block : List α) :
    (pack (bits ++ more) (old ++ block)).drop (bits.count true) = pack more block := by
  rw [pack_append _ _ _ _ size, ← pack_length bits old size,List.drop_left]

open RecordPositions

theorem key_read {table : Index} {keys : List Nat} (numbered : Valid table keys)
    (size : bits.length = old.length) (new : List α) {i key : Nat} (here : keys[i]? = some key) :
    read table (get bits (pack bits old ++ new)) key =
      if kept bits i then (old ++ new)[i]? else none := by
  rw [RecordPositions.read,(find_exact numbered).mpr here,Option.bind_some,get_exact size]

theorem dropped {table : Index} {keys : List Nat} (numbered : Valid table keys)
    {i key : Nat} (here : keys[i]? = some key) (dead : bits[i]? = some false) (values : List α) :
    read table (get bits values) key = none ∧ insert table key = none := by
  apply released numbered here
  have low := (List.getElem?_eq_some_iff.mp dead).choose
  rw [get,position,ite_eq_left low,dead,ite_eq_right (by decide),Option.bind_none]

def directory (base : Nat) : List (List Bool) → List Nat
  | [] => []
  | word :: words => base :: directory (base + word.count true) words

theorem directory_at (base : Nat) (prior : List (List Bool)) (word : List Bool)
    (after : List (List Bool)) :
    (directory base (prior ++ word :: after))[prior.length]? =
      some (base + prior.flatten.count true) := by
  induction prior generalizing base with
  | nil => simp [directory]
  | cons w ws ih =>
    simp [directory,ih,Nat.add_assoc]

/-- The directory supplies the rank before a word. One local
population count gives the index within the surviving values. Neither
future words nor bits beyond the cut determine this address. -/
theorem word_position (prior : List (List Bool)) (word : List Bool)
    (after : List (List Bool)) {bit : Nat} (live : word[bit]? = some true) :
    let index := prior.flatten.length + bit
    position (prior ++ word :: after).flatten index =
      ((directory 0 (prior ++ word :: after))[prior.length]?).map (· + rank word bit) := by
  dsimp only
  rw [directory_at]
  have low := (List.getElem?_eq_some_iff.mp live).choose
  have within : prior.flatten.length + bit < (prior ++ word :: after).flatten.length := by
    simp; omega
  rw [position,ite_eq_left within,List.flatten_append,List.flatten_cons,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left low,live,ite_eq_left rfl]
  rw [rank,List.take_append,List.take_of_length_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.take_append_of_le_length (Nat.le_of_lt low),
      List.count_append, Option.map_some, Nat.zero_add]
  rfl

theorem block_boundary :
    let mask := [false,true,false,true]
    let values := [11,33,40,41]
    get mask values 0 = none ∧ get mask values 1 = some 11 ∧
    get mask values 2 = none ∧ get mask values 3 = some 33 ∧
    get mask values 4 = some 40 ∧ get mask values 5 = some 41 ∧
    get mask values 6 = none := by
  decide

/-- Looking up a retired position by rank alone can return the very
first value of the next block. -/
theorem presence_required :
    let mask := [true,false]
    let values := [5,99]
    values[rank mask 1]? = some 99 ∧ get mask values 1 = none ∧ get mask values 2 = some 99 := by
  decide

end Mettapedia.Machines.Cursor.PackedPrefix
