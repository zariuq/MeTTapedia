module

public import Mettapedia.Machines.TIsa.StoreInstructions.PackedIndex
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeMarkTable

/-!
# A directory window into one native posting array

An empty, in-range bucket and a bad directory entry
are different cases. A validated window refers directly
to its postings. Its reads can be kept across unrelated
native writes without producing a second list in memory.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePostingWindow

open _root_.X86Registers
open X86PlacedMemory (Reads footprint)
open NativeArenaGeometry (Region)
open MemoryBinding (Native)

structure Window (index : PackedIndex.Layout) (key : ℕ) where
  offsetWord : Word
  countWord : Word
  located : index.directory[key]? = some (offsetWord, countWord)
  within : offsetWord.toNat + countWord.toNat ≤ index.postings.size

variable {index : PackedIndex.Layout} {key : ℕ}

def Window.offset (window : Window index key) : ℕ := window.offsetWord.toNat
def Window.count (window : Window index key) : ℕ := window.countWord.toNat
def Window.entries (window : Window index key) : Array Word :=
  index.postings.extract window.offset (window.offset + window.count)

theorem Window.length (window : Window index key) : window.entries.size = window.count := by
  simp only [Window.entries, Window.offset, Window.count, Array.size_extract_of_le window.within, Nat.add_sub_cancel_left]

theorem Window.key_read (window : Window index key) :
    PackedIndex.get? index key = some (window.entries.toList.map BitVec.toNat) := by
  simp only [PackedIndex.get?, window.located, bind, Option.bind_some, if_pos window.within,
    Window.offset, Window.count, Window.entries]

theorem of_directory {slots : List ℕ} (found : PackedIndex.get? index key = some slots) :
    ∃ window : Window index key, slots = window.entries.toList.map BitVec.toNat := by
  cases located : index.directory[key]? with
  | none => simp [PackedIndex.get?, located] at found
  | some entry =>
    rcases entry with ⟨offset, count⟩
    by_cases within : offset.toNat + count.toNat ≤ index.postings.size
    · let window : Window index key := ⟨offset, count, located, within⟩
      exact ⟨window, Option.some.inj (found.symm.trans window.key_read)⟩
    · simp [PackedIndex.get?, located, within] at found

theorem Window.absolute (window : Window index key) {i : ℕ} (inside : i < window.count) :
    window.offset + i < index.postings.size :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) window.within

theorem Window.at (window : Window index key) {i : ℕ} (inside : i < window.count) :
    window.entries[i]'(window.length.symm ▸ inside) = index.postings[window.offset + i]'(window.absolute inside) := by
  simp only [Window.entries, Array.getElem_extract]

structure Resident {capacity : ℕ} (region : Region capacity) (index : PackedIndex.Layout) (state : Native) : Prop where
  words : NativeMarkTable.PrefixReady id region index.postings state

theorem Resident.at_index {capacity : ℕ} {region : Region capacity} {state : Native}
    (resident : Resident region index state) (window : Window index key) {i : ℕ} (inside : i < window.count) :
    Reads state ((region.wordCell ⟨window.offset + i, (window.absolute inside).trans_le resident.words.fits⟩).cell 0).address
      (window.entries[i]'(window.length.symm ▸ inside)) := by
  rw [window.at inside]
  exact resident.words.read ⟨window.offset + i, window.absolute inside⟩

theorem Resident.kept {capacity : ℕ} {region : Region capacity} {before after : Native}
    {regs : Finset Register} {bytes : Finset ℕ} (resident : Resident region index before)
    (frame : X86StateFrame.Frame regs bytes before after)
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) bytes) :
    Resident region index after :=
  ⟨resident.words.kept frame outside⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePostingWindow
