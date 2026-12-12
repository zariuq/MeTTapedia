module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingCursor
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeStores

/-!
# Open a posting cursor from the installed index directory

The opening reads the selected directory pair, forms the
address of the first posting, and initializes only the
private cursor header. In particular no posting is fetched
by OPEN, and an empty bucket has a valid empty cursor.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePostingOpen

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Reads Controls CodeApart)
open X86PlacedScalar (Code)
open NativeArenaGeometry (Region)
open NativePostingWindow (Window Resident)
open NativePostingCursor (Header Ready frameEncoding postingBase positionReg)
open NativeLoads (Load)
open NativeStores (Write)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {index : PackedIndex.Layout} {key tableCap dirCap : ℕ}

abbrev Pair := WordRegion.Region 2

def pairAt (area : Region dirCap) (ordinal : ℕ) (fits : 2 * ordinal + 2 ≤ dirCap) : Pair :=
  area.slice (2 * ordinal) 2 (by decide) fits (by decide)

structure Directory (area : Region dirCap) (index : PackedIndex.Layout) (state : Native) : Prop where
  fits : 2 * index.directory.size ≤ dirCap
  offset : ∀ i : Fin index.directory.size, Reads state ((pairAt area i.val (by have := i.isLt; omega)).cell 0).address index.directory[i].1
  count : ∀ i : Fin index.directory.size, Reads state ((pairAt area i.val (by have := i.isLt; omega)).cell 1).address index.directory[i].2

theorem Directory.entry {area : Region dirCap} {state : Native} (directory : Directory area index state)
    (window : Window index key) :
    ∃ inside : 2 * key + 2 ≤ dirCap,
      Reads state ((pairAt area key inside).cell 0).address window.offsetWord ∧
      Reads state ((pairAt area key inside).cell 1).address window.countWord := by
  obtain ⟨inside, fields⟩ := Array.getElem?_eq_some_iff.mp window.located
  have bound := directory.fits
  refine ⟨by omega, ?_, ?_⟩
  · have offset := directory.offset ⟨key, inside⟩
    simpa only [Fin.getElem_fin, fields] using offset
  · have count := directory.count ⟨key, inside⟩
    simpa only [Fin.getElem_fin, fields] using count

def headerLoads : List ℕ := X86DataLoad.code true 1 7 0 ++ X86DataLoad.code true 8 7 8
def locate : List ℕ := X86IndexedAddress.addressCode 2 positionReg 3 postingBase
def initHeader : List ℕ := frameEncoding.bytes 12 0 ++ (frameEncoding.bytes 8 8 ++ frameEncoding.bytes 2 16)
def emit : List ℕ := headerLoads ++ (locate ++ initHeader)
theorem emit_size : emit.length = 39 := rfl

structure Placed (image : NativeImage.View) (start : ℕ) : Prop where
  extent : start + 39 ≤ image.size
  loads : Code image start headerLoads
  locate : Code image (start + 14) locate
  header : Code image (start + 18) initHeader

theorem placed_of_emitted (image : NativeImage.View) (start : ℕ) (extent : start + 39 ≤ image.size)
    (code : Code image start emit) : Placed image start := by
  obtain ⟨loads, rest⟩ := NativeWords.code_append (show Code image start (headerLoads ++ _) from code)
  obtain ⟨locate, header⟩ := NativeWords.code_append rest
  exact ⟨extent, loads, locate, header⟩

private def directoryBase : NativeLoads.Base := ⟨7, by decide, by decide⟩

private def reads (pair : Pair) (window : Window index key) : List (Load directoryBase pair.pointer) :=
  [⟨1, by decide, 0, pair.cell 0, window.offsetWord⟩, ⟨8, by decide, 8, pair.cell 1, window.countWord⟩]

def writes (header : Header) (region : Region tableCap) (window : Window index key) : List (Write header.pointer) :=
  [⟨12, 0, header.cell 0, 0⟩, ⟨8, 8, header.cell 1, window.countWord⟩,
    ⟨2, 16, header.cell 2, region.atWord window.offset⟩]

abbrev clobbers : Finset Register := {.rcx, .r8, .rdx, .rip}
theorem clobbers_data : clobbers ⊆ dataRegisters := by decide
noncomputable abbrev handlers := X86IndexedAddress.handlers

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native}
    (window : Window index key) (region : Region tableCap) (pair : Pair) (header : Header)
    (point : At image before base start) (controls : Controls before) (code : Placed image start)
    (directory : lookup before 7 = some pair.pointer) (cursor : lookup before 6 = some header.pointer)
    (basePointer : lookup before 2 = some region.pointer) (zero : lookup before 12 = some 0)
    (offsetRead : Reads before (pair.cell 0).address window.offsetWord) (countRead : Reads before (pair.cell 1).address window.countWord)
    (resident : Resident region index before)
    (safe : CodeApart image base (NativeStores.written (writes header region window)))
    (outside : ∀ i : Fin tableCap, Disjoint (X86PlacedMemory.footprint ((region.wordCell i).cell 0).address)
      (NativeStores.written (writes header region window))) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 6).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (NativeStores.written (writes header region window)) before after ∧
      Ready header region window 0 after ∧ Nonempty (At image after base (start + 39)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  have extent := code.extent
  have readable (op : Load directoryBase pair.pointer) (member : op ∈ reads pair window) :
      Reads before op.cell.address op.value := by
    simp only [reads, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact offsetRead
    · exact countRead
  obtain ⟨selected, loaded, readFrame, values, ⟨next⟩⟩ :=
    NativeLoads.fetched other extra vector point controls (reads pair window) (show start + 14 ≤ image.size by omega)
      code.loads directory readable (by simp [reads])
  change (X86FuelPrefix.fetches 2).run before = .ok () selected at loaded
  have regs : NativeLoads.clobbers (reads pair window) ⊆ ({.rcx, .r8, .rip} : Finset Register) := by
    simp only [reads, NativeLoads.clobbers, NativeWords.touched, Load.wiring, Finset.union_subset_iff, Finset.empty_subset, and_true]
    decide
  have first := readFrame.mono regs (Finset.Subset.refl _)
  have offset : lookup selected 1 = some window.offsetWord := values _ List.mem_cons_self
  have count : lookup selected 8 = some window.countWord := values _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨computed, located, arithmetic, address, ⟨atHeader⟩⟩ :=
    X86IndexedAddress.forms_address other extra vector (show At image selected base (start + 14) from next)
      (by omega) 2 positionReg 3 postingBase code.locate region.pointer window.offsetWord
      ((first.lookup 2 (by decide)).trans basePointer) offset
  have now : lookup computed 2 = some (region.atWord window.offset) := by
    change lookup computed 2 = some (region.pointer + window.offsetWord * 8) at address
    simpa only [NativeArenaGeometry.Region.atWord, Window.offset, NativeArenaGeometry.word_scale8] using address
  have through : X86StateFrame.Frame clobbers ∅ before computed :=
    (first.trans (X86StateFrame.registerOnly arithmetic)).mono (by decide) (by simp)
  have words (op : Write header.pointer) (member : op ∈ writes header region window) :
      lookup computed op.source = some op.value := by
    simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (through.lookup 12 (by decide)).trans zero
    · exact (arithmetic.lookup 8 (by decide)).trans count
    · exact now
  have area : NativeStores.Separate (writes header region window) := by
    refine List.pairwise_cons.mpr ⟨?_, .cons ?_ (.cons (by simp) .nil)⟩
    · intro op used
      simp only [List.mem_cons, List.not_mem_nil, or_false] at used
      rcases used with rfl | rfl
      · exact header.separate_words (by decide)
      · exact header.separate_words (by decide)
    · intro op used
      simp only [List.mem_cons, List.not_mem_nil, or_false] at used
      subst op
      exact header.separate_words (by decide)
  have headerExtent : start + 18 + (NativeStores.emitted frameEncoding (writes header region window)).length ≤ image.size := extent
  have storedCode : Code image (start + 18) (NativeStores.emitted frameEncoding (writes header region window)) := code.header
  have checked := NativeStores.checked_of_emitted frameEncoding image (start + 18)
    (writes header region window) headerExtent storedCode
  obtain ⟨after, saved, stored, ready, endpoint⟩ :=
    NativeStores.fetched (handlers other extra) vector frameEncoding (writes header region window)
      (show At image computed base (start + 18) from atHeader) (controls.transport through clobbers_data)
      checked
      ((through.lookup 6 (by decide)).trans cursor) words area safe
  change (X86FuelPrefix.fetches 3).run computed = .ok () after at saved
  have allowed : clobbers ∪ ({.rip} : Finset Register) ⊆ clobbers := by decide
  have all := (through.trans stored).mono allowed (Finset.Subset.refl _)
  rw [Finset.empty_union] at all
  have prefixRun := @X86FuelPrefix.fetches_then (handlers other extra) vector 2 1 before selected computed loaded located
  have output : Ready header region window 0 after :=
    ⟨Nat.zero_le _,
      ready ⟨12, 0, header.cell 0, 0⟩ List.mem_cons_self,
      ready ⟨8, 8, header.cell 1, window.countWord⟩ (List.mem_cons_of_mem _ List.mem_cons_self),
      ready ⟨2, 16, header.cell 2, region.atWord window.offset⟩ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      resident.kept all outside⟩
  exact ⟨after, @X86FuelPrefix.fetches_then (handlers other extra) vector 3 3 before computed after prefixRun saved, all, output, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePostingOpen
