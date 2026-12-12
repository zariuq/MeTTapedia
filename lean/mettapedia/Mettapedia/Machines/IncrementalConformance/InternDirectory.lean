module

public import Mathlib.Data.List.Rotate
public import Mettapedia.Machines.IncrementalConformance.InternProbe

/-!
# Cyclic placement of interned entries

The probe traverses one rotation of the physical cells. Installing in its
vacancy preserves every occupied path. Rebuilding from the ordered entry
inventory preserves lookup even when the new capacity changes every home.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.IncrementalConformance.InternDirectory

open InternProbe (Cells probe firstEmpty)

variable {Key Value : Type*}

def scan (cells : Cells Key Value) (home : Nat) : Cells Key Value := cells.rotate home

def slot (cells : Cells Key Value) (home offset : Nat) : Nat :=
  (offset + home) % cells.length

theorem scan_cell (cells : Cells Key Value) (home offset : Nat) (within : offset < cells.length) :
    (scan cells home)[offset]? = cells[slot cells home offset]? := by
  exact List.getElem?_rotate within

def entries (cells : Cells Key Value) : List (Key × Value) := cells.filterMap id

theorem mem_entries (cells : Cells Key Value) (entry : Key × Value) :
    entry ∈ entries cells ↔ some entry ∈ cells := by
  simp [entries, List.mem_filterMap]

private theorem entries_count (cells : Cells Key Value) :
    (entries cells).length = cells.countP Option.isSome := by
  induction cells with
  | nil => rfl
  | cons cell cells ih => cases cell <;> simp [entries] at ih ⊢ <;> simp [ih]

private theorem firstEmpty_exists (cells : Cells Key Value) (existsEmpty : none ∈ cells) :
    ∃ offset, firstEmpty cells = some offset := by
  induction cells with
  | nil => simp at existsEmpty
  | cons cell rest ih =>
      cases cell with
      | none => exact ⟨0, rfl⟩
      | some entry =>
          obtain ⟨offset, found⟩ := ih (by simpa using existsEmpty)
          exact ⟨offset + 1, by simp [firstEmpty, found, Nat.succ_eq_add_one]⟩

theorem firstEmpty_spec {cells : Cells Key Value} {offset : Nat}
    (found : firstEmpty cells = some offset) :
    cells[offset]? = some none ∧
      ∀ before < offset, ∃ entry, cells[before]? = some (some entry) := by
  induction cells generalizing offset with
  | nil => simp [firstEmpty] at found
  | cons cell rest ih =>
      cases cell with
      | none =>
          simp only [firstEmpty, Option.some.injEq] at found
          subst offset
          simp
      | some entry =>
          cases tail : firstEmpty rest with
          | none => simp [firstEmpty, tail] at found
          | some next =>
              simp only [firstEmpty, tail, Option.map_some, Option.some.injEq] at found
              subst offset
              obtain ⟨vacancy, earlier⟩ := ih tail
              refine ⟨vacancy, ?_⟩
              intro before visits
              cases before with
              | zero => exact ⟨entry, rfl⟩
              | succ before => exact earlier before (by omega)

private theorem entries_set_empty {cells : Cells Key Value} {index : Nat}
    (empty : cells[index]? = some none) (entry : Key × Value) :
    (entries (cells.set index (some entry))).Perm (entry :: entries cells) := by
  induction cells generalizing index with
  | nil => simp at empty
  | cons cell rest ih =>
      cases index with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at empty
          subst cell
          exact List.Perm.refl _
      | succ index =>
          have tail := ih (by simpa using empty)
          cases cell with
          | none => exact tail
          | some first => exact (tail.cons first).trans (List.Perm.swap entry first _)

def Reachable (hash : Key → Nat) (cells : Cells Key Value) (entry : Key × Value) : Prop :=
  ∃ offset : Nat,
    (scan cells (hash entry.1))[offset]? = some (some entry) ∧
    ∀ before < offset, ∃ other, (scan cells (hash entry.1))[before]? = some (some other)

structure Indexed (hash : Key → Nat) (cells : Cells Key Value) (inventory : List (Key × Value)) :
    Prop where
  entries : (InternDirectory.entries cells).Perm inventory
  reachable : ∀ entry ∈ inventory, Reachable hash cells entry

theorem Indexed.perm {hash : Key → Nat} {cells : Cells Key Value} {inventory next : List (Key × Value)}
    (indexed : Indexed hash cells inventory) (same : inventory.Perm next) : Indexed hash cells next :=
  ⟨indexed.entries.trans same, fun entry present => indexed.reachable entry (same.mem_iff.mpr present)⟩

theorem empty_indexed (hash : Key → Nat) (capacity : Nat) :
    Indexed (Value := Value) hash (List.replicate capacity none) [] :=
  ⟨by simp [entries], by simp⟩

def setAt (cells : Cells Key Value) (home offset : Nat) (entry : Key × Value) : Cells Key Value :=
  cells.set (slot cells home offset) (some entry)

def place (hash : Key → Nat) (cells : Cells Key Value) (entry : Key × Value) :
    Option (Cells Key Value) :=
  let home := hash entry.1
  (firstEmpty (scan cells home)).map fun offset => setAt cells home offset entry

@[simp] theorem length_setAt (cells : Cells Key Value) (home offset : Nat) (entry : Key × Value) :
    (setAt cells home offset entry).length = cells.length := by
  simp [setAt]

private theorem slot_setAt (cells : Cells Key Value) (home offset otherHome index : Nat)
    (entry : Key × Value) :
    slot (setAt cells home offset entry) otherHome index = slot cells otherHome index := by
  simp [slot]

private theorem scanned_length (cells : Cells Key Value) (home : Nat) :
    (scan cells home).length = cells.length := List.length_rotate cells home

private theorem scan_bound {cells : Cells Key Value} {home index : Nat} {cell : Option (Key × Value)}
    (present : (scan cells home)[index]? = some cell) : index < cells.length := by
  simpa only [scanned_length] using (List.getElem?_eq_some_iff.mp present).1

private theorem scan_at_new {cells : Cells Key Value} {home offset : Nat}
    (vacancy : (scan cells home)[offset]? = some none) (entry : Key × Value) :
    (scan (setAt cells home offset entry) home)[offset]? = some (some entry) := by
  have within := scan_bound vacancy
  have slotWithin : slot cells home offset < cells.length := Nat.mod_lt _ (by omega)
  rw [scan_cell _ _ _ (by simpa using within), slot_setAt, setAt]
  exact List.getElem?_set_self slotWithin

private theorem scan_preserved {cells : Cells Key Value} {home offset otherHome index : Nat}
    (vacancy : (scan cells home)[offset]? = some none) (entry old : Key × Value)
    (present : (scan cells otherHome)[index]? = some (some old)) :
    (scan (setAt cells home offset entry) otherHome)[index]? = some (some old) := by
  have within := scan_bound present
  rw [scan_cell _ _ _ (by simpa using within), slot_setAt, setAt]
  have emptyAt := (scan_cell cells home offset (scan_bound vacancy)).symm.trans vacancy
  have oldAt := (scan_cell cells otherHome index within).symm.trans present
  have different : slot cells otherHome index ≠ slot cells home offset := by
    intro same
    rw [same, emptyAt] at oldAt
    simp at oldAt
  rwa [List.getElem?_set_ne (Ne.symm different)]

theorem setAt_indexed {hash : Key → Nat} {cells : Cells Key Value} {inventory : List (Key × Value)}
    (indexed : Indexed hash cells inventory) (entry : Key × Value) {offset : Nat}
    (vacancy : firstEmpty (scan cells (hash entry.1)) = some offset) :
    Indexed hash (setAt cells (hash entry.1) offset entry) (entry :: inventory) := by
  obtain ⟨emptyAt, earlier⟩ := firstEmpty_spec vacancy
  have emptySlot := (scan_cell cells (hash entry.1) offset (scan_bound emptyAt)).symm.trans emptyAt
  constructor
  · exact (entries_set_empty emptySlot entry).trans (indexed.entries.cons entry)
  · intro other member
    rcases List.mem_cons.mp member with same | old
    · subst other
      refine ⟨offset, scan_at_new emptyAt entry, ?_⟩
      intro before less
      obtain ⟨found, occupied⟩ := earlier before less
      exact ⟨found, scan_preserved emptyAt entry found occupied⟩
    · obtain ⟨before, atOld, preceding⟩ := indexed.reachable other old
      refine ⟨before, scan_preserved emptyAt entry other atOld, ?_⟩
      intro index less
      obtain ⟨found, occupied⟩ := preceding index less
      exact ⟨found, scan_preserved emptyAt entry found occupied⟩

theorem vacancy_of_room {cells : Cells Key Value} (room : (entries cells).length < cells.length)
    (home : Nat) : ∃ offset, firstEmpty (scan cells home) = some offset := by
  rw [entries_count] at room
  exact firstEmpty_exists _ ((List.rotate_perm cells home).mem_iff.mpr
    (InternProbe.vacancy_of_count_lt cells room))

def rebuildFrom (hash : Key → Nat) (cells : Cells Key Value) :
    List (Key × Value) → Option (Cells Key Value)
  | [] => some cells
  | entry :: rest => (place hash cells entry).bind fun placed => rebuildFrom hash placed rest

def rebuild (hash : Key → Nat) (capacity : Nat) (inventory : List (Key × Value)) :
    Option (Cells Key Value) := rebuildFrom hash (List.replicate capacity none) inventory

theorem rebuildFrom_indexed {hash : Key → Nat} {cells : Cells Key Value}
    {inventory : List (Key × Value)} (indexed : Indexed hash cells inventory)
    (pending : List (Key × Value)) (room : inventory.length + pending.length ≤ cells.length) :
    ∃ after, rebuildFrom hash cells pending = some after ∧ after.length = cells.length ∧
      Indexed hash after (pending.reverse ++ inventory) := by
  induction pending generalizing cells inventory with
  | nil => exact ⟨cells, rfl, rfl, by simpa using indexed⟩
  | cons entry rest ih =>
      have count := indexed.entries.length_eq
      have addOne : (entries cells).length < cells.length := by simp at room; omega
      obtain ⟨offset, chosen⟩ := vacancy_of_room addOne (hash entry.1)
      let grown := setAt cells (hash entry.1) offset entry
      have preserved : grown.length = cells.length := length_setAt ..
      have extra : Indexed hash grown (entry :: inventory) := setAt_indexed indexed entry chosen
      have remains : (entry :: inventory).length + rest.length ≤ grown.length := by
        rw [preserved]
        simp only [List.length_cons] at room ⊢
        omega
      obtain ⟨after, built, afterLength, full⟩ := ih extra remains
      refine ⟨after, ?_, afterLength.trans preserved, ?_⟩
      · simpa only [rebuildFrom, place, chosen, Option.map_some, Option.bind_some] using built
      · simpa [List.reverse_cons, List.append_assoc] using full

theorem rebuild_indexed (hash : Key → Nat) (capacity : Nat) (inventory : List (Key × Value))
    (room : inventory.length ≤ capacity) :
    ∃ after, rebuild hash capacity inventory = some after ∧ after.length = capacity ∧
      Indexed hash after inventory := by
  obtain ⟨after, built, size, full⟩ :=
    rebuildFrom_indexed (empty_indexed hash capacity) inventory (by simpa using room)
  exact ⟨after, built, by simpa using size, full.perm (by simp)⟩

variable [DecidableEq Key]

theorem probe_iff {hash : Key → Nat} {cells : Cells Key Value} {inventory : List (Key × Value)}
    (indexed : Indexed hash cells inventory) (unique : (inventory.map Prod.fst).Nodup)
    (key : Key) (value : Value) :
    (probe key (scan cells (hash key))).1 = some value ↔ (key,value) ∈ inventory := by
  have membership (v : Value) : some (key,v) ∈ scan cells (hash key) ↔ (key,v) ∈ inventory :=
    (List.rotate_perm cells (hash key)).mem_iff.trans
      ((mem_entries cells (key,v)).symm.trans indexed.entries.mem_iff)
  constructor
  · intro found
    exact (membership value).mp (InternProbe.found_mem key _ value found)
  · intro member
    obtain ⟨offset, here, occupied⟩ := indexed.reachable (key,value) member
    obtain ⟨within, there⟩ := List.getElem?_eq_some_iff.mp here
    apply InternProbe.finds_reachable_member _ _ _ ⟨offset, within⟩ there
    · intro before less
      obtain ⟨other, earlier⟩ := occupied before.val less
      rw [List.getElem?_eq_getElem before.isLt, Option.some.injEq] at earlier
      simp [earlier]
    · intro candidate occurs
      have same := List.inj_on_of_nodup_map unique ((membership candidate).mp occurs)
        member (show (key,candidate).1 = (key,value).1 from rfl)
      exact congrArg Prod.snd same

end Mettapedia.Machines.IncrementalConformance.InternDirectory
