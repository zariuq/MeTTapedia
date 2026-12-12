module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingWindow
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeLoads
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeDecisions
public import Mettapedia.Machines.TIsa.X86PlacedArithmetic

/-!
# Fetched streaming access to an index window

The cursor keeps its position in private memory so that
a consumer can use and clobber the ordinary argument
registers. Each step bounds-checks the position before
fetching an ordinal and advances the private cursor
before making that ordinal available in R10.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePostingCursor

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Encoding Reads CodeApart footprint)
open X86PlacedScalar (Code CompareBranch registerCode)
open NativeArenaGeometry (Region)
open NativeLoads (Load)
open NativePostingWindow (Window Resident)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

abbrev Header := WordRegion.Region 3

def positionBytes (header : Header) : Finset ℕ := footprint (header.cell 0).address

def loadHeader : List ℕ :=
  X86DataLoad.code true 1 6 0 ++ (X86DataLoad.code true 8 6 8 ++ X86DataLoad.code true 2 6 16)
def postingBase : X86IndexedAddress.Base := ⟨2, by decide⟩
def positionReg : X86PreparedLea.Index := ⟨1, by decide⟩
def increment : List ℕ := registerCode (X86Arithmetic.opcode .add) 13 1
def frameEncoding : Encoding := .direct 6 (by decide) (by decide)
def save : List ℕ := frameEncoding.bytes 1 0
def offer : List ℕ := registerCode 0x89 0 10

def emit (start finished : ℕ) : List ℕ :=
  loadHeader ++ (NativeDecisions.compareBytes .lessUnsigned 1 8 (start + 21) finished ++
    (NativeIndexedWord.loadCode postingBase positionReg ++ (increment ++ (save ++ offer))))

theorem emit_size (start finished : ℕ) : (emit start finished).length = 54 := rfl

structure Placed (image : NativeImage.View) (start finished : ℕ) : Prop where
  extent : start + 54 ≤ image.size
  header : Code image start loadHeader
  bound : CompareBranch image (start + 21) finished .lessUnsigned 1 8
  read : Code image (start + 30) (NativeIndexedWord.loadCode postingBase positionReg)
  increment : Code image (start + 41) increment
  save : Code image (start + 44) save
  offer : Code image (start + 51) offer

theorem placed_of_emitted (image : NativeImage.View) (start finished : ℕ)
    (extent : start + 54 ≤ image.size) (target : finished ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (emit start finished)) : Placed image start finished := by
  obtain ⟨header, rest⟩ := NativeWords.code_append (show Code image start (loadHeader ++ _) from code)
  change Code image (start + 21) _ at rest
  obtain ⟨bound, rest⟩ := NativeWords.code_append rest
  rw [NativeDecisions.compare_size] at rest
  obtain ⟨read, rest⟩ := NativeWords.code_append rest
  obtain ⟨increment, rest⟩ := NativeWords.code_append rest
  obtain ⟨saved, offered⟩ := NativeWords.code_append rest
  exact ⟨extent, header, NativeDecisions.compare_placed image _ _ _ _ _ (by omega) target short bound,
    read, increment, saved, offered⟩

variable {index : PackedIndex.Layout} {key capacity : ℕ}
variable {region : Region capacity} {window : Window index key} {header : Header}

structure Ready (header : Header) (region : Region capacity) (window : Window index key) (pos : ℕ) (before : Native) : Prop where
  bounded : pos ≤ window.count
  position : Reads before (header.cell 0).address (BitVec.ofNat 64 pos)
  count : Reads before (header.cell 1).address window.countWord
  address : Reads before (header.cell 2).address (region.atWord window.offset)
  postings : Resident region index before

theorem Ready.kept {pos : ℕ} {before after : Native} {regs : Finset Register} {bytes : Finset ℕ}
    (ready : Ready header region window pos before) (frame : X86StateFrame.Frame regs bytes before after)
    (fields : ∀ i : Fin 3, Disjoint (footprint (header.cell i).address) bytes)
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) bytes) :
    Ready header region window pos after :=
  ⟨ready.bounded, ready.position.preserved frame (fields 0), ready.count.preserved frame (fields 1),
    ready.address.preserved frame (fields 2), ready.postings.kept frame outside⟩

private def baseReg : NativeLoads.Base := ⟨6, by decide, by decide⟩

private def loads (header : Header) (region : Region capacity) (window : Window index key) (pos : ℕ) :
    List (Load baseReg header.pointer) :=
  [⟨1, by decide, 0, header.cell 0, BitVec.ofNat 64 pos⟩, ⟨8, by decide, 8, header.cell 1, window.countWord⟩,
    ⟨2, by decide, 16, header.cell 2, region.atWord window.offset⟩]

abbrev headerRegs : Finset Register := {.rcx, .r8, .rdx, .rip}
abbrev clobbers : Finset Register := {.rcx, .r8, .rdx, .rax, .r10, .rflags, .rip}
theorem clobbers_data : clobbers ⊆ dataRegisters := by decide
noncomputable abbrev handlers := X86IndexedAddress.handlers

def cost (window : Window index key) (pos : ℕ) : ℕ := if pos < window.count then 10 else 5
def writes (header : Header) (window : Window index key) (pos : ℕ) : Finset ℕ :=
  if pos < window.count then positionBytes header else ∅

def Reached (header : Header) (region : Region capacity) (window : Window index key) (pos : ℕ)
    (image : NativeImage.View) (base : BitVec 48) (start finished : ℕ) (after : Native) : Prop :=
  if h : pos < window.count then
    lookup after 10 = some (window.entries[pos]'(window.length.symm ▸ h)) ∧
      Ready header region window (pos + 1) after ∧ Nonempty (At image after base (start + 54))
  else pos = window.count ∧ Ready header region window pos after ∧ Nonempty (At image after base finished)

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start finished pos : ℕ} {before : Native}
    (header : Header) (region : Region capacity) (window : Window index key)
    (point : At image before base start) (controls : Controls before) (code : Placed image start finished)
    (cursor : lookup before 6 = some header.pointer) (one : lookup before 13 = some 1)
    (ready : Ready header region window pos before) (safe : CodeApart image base (positionBytes header))
    (outside : ∀ i : Fin capacity, Disjoint (footprint ((region.wordCell i).cell 0).address) (positionBytes header)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches (cost window pos)).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (writes header window pos) before after ∧
      Reached header region window pos image base start finished after := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  have room := code.extent
  have readable (op : Load baseReg header.pointer) (used : op ∈ loads header region window pos) :
      Reads before op.cell.address op.value := by
    simp only [loads, List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl | rfl
    · exact ready.position
    · exact ready.count
    · exact ready.address
  obtain ⟨loaded, ranHeader, fetchedHeader, fields, ⟨atCheck⟩⟩ :=
    NativeLoads.fetched other extra vector point controls (loads header region window pos)
      (show start + 21 ≤ image.size by omega) code.header cursor readable (by simp [loads])
  change At image loaded base (start + 21) at atCheck
  change (X86FuelPrefix.fetches 3).run before = .ok () loaded at ranHeader
  have regs : NativeLoads.clobbers (loads header region window pos) ⊆ headerRegs := by
    simp only [loads, NativeLoads.clobbers, NativeWords.touched, Load.wiring, Finset.union_subset_iff, Finset.empty_subset, and_true]
    decide
  have headerFrame := fetchedHeader.mono regs (Finset.Subset.refl _)
  have posRead : lookup loaded 1 = some (BitVec.ofNat 64 pos) := fields _ List.mem_cons_self
  have countRead : lookup loaded 8 = some window.countWord := fields _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ptrRead : lookup loaded 2 = some (region.atWord window.offset) :=
    fields _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨checked, checkedRun, cmpFrame, ⟨continuation⟩⟩ :=
    X86PlacedScalar.compare_branch (X86PlacedFrameAddress.nativeBase other) extra vector atCheck .lessUnsigned 1 8
      code.bound _ _ posRead countRead
  have earlier := headerFrame.trans (X86StateFrame.registerOnly cmpFrame)
  have prelude : X86StateFrame.Frame clobbers ∅ before checked := earlier.mono (by decide) (by simp)
  have ranPrelude := X86FuelPrefix.fetches_then 3 2 before loaded checked ranHeader checkedRun
  have posFits : pos < 2 ^ 64 := ready.bounded.trans_lt window.countWord.isLt
  have noWrap : (BitVec.ofNat 64 pos).toNat = pos := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt posFits]
  have compared : Comparison.evaluate .lessUnsigned (BitVec.ofNat 64 pos) window.countWord = decide (pos < window.count) := by
    exact congrArg (fun i : ℕ => decide (i < window.countWord.toNat)) noWrap
  rw [compared] at continuation
  by_cases inside : pos < window.count
  · simp [cost, writes, Reached, inside] at continuation ⊢
    let word := window.entries[pos]'(window.length.symm ▸ inside)
    have bound : window.offset + (BitVec.ofNat 64 pos).toNat < capacity := by
      rw [noWrap]
      exact (window.absolute inside).trans_le ready.postings.words.fits
    have atWord : Reads checked ((region.wordCell ⟨window.offset + (BitVec.ofNat 64 pos).toNat, bound⟩).cell 0).address word := by
      have coordinate : (⟨window.offset + (BitVec.ofNat 64 pos).toNat, bound⟩ : Fin capacity) =
          ⟨window.offset + pos, (window.absolute inside).trans_le ready.postings.words.fits⟩ :=
        Fin.ext (congrArg (window.offset + ·) noWrap)
      rw [coordinate]
      exact (ready.postings.at_index window inside).preserved prelude (by simp)
    obtain ⟨readout, readRan, readFrame, found, ⟨atAdvance⟩⟩ :=
      NativeIndexedWord.fetched_load other extra vector continuation (controls.transport prelude clobbers_data)
        (by omega) postingBase positionReg region window.offset (BitVec.ofNat 64 pos) word bound
        ((cmpFrame.lookup 2 (by decide)).trans ptrRead) ((cmpFrame.lookup 1 (by decide)).trans posRead) atWord code.read
    have throughRead := prelude.trans readFrame
    have readCost := X86FuelPrefix.fetches_then 5 2 before checked readout ranPrelude readRan
    obtain ⟨bumped, incrementRan, incremented, nextWord, ⟨atStore⟩⟩ :=
      X86PlacedArithmetic.executes (handlers other extra) vector atAdvance (by omega) .add 13 1 (BitVec.ofNat 64 pos) 1
        ((throughRead.lookup 13 (by decide)).trans one)
        ((readFrame.lookup 1 (by decide)).trans ((cmpFrame.lookup 1 (by decide)).trans posRead)) code.increment
    have arith : X86Arithmetic.linkedHandlers (handlers other extra) = handlers other extra := rfl
    rw [arith] at incrementRan
    have exactNext : lookup bumped 1 = some (BitVec.ofNat 64 (pos + 1)) := by
      change lookup bumped 1 = some (BitVec.ofNat 64 pos + BitVec.ofNat 64 1) at nextWord
      rwa [BitVec.ofNat_add_ofNat] at nextWord
    have throughIncrement := throughRead.trans (X86StateFrame.registerOnly incremented)
    obtain ⟨saved, wrote, storeFrame, nextPos, ⟨atOffer⟩⟩ :=
      X86PlacedMemory.stores (handlers other extra) vector atStore (controls.transport throughIncrement (by decide))
        frameEncoding 1 0 header.pointer (BitVec.ofNat 64 (pos + 1)) (header.cell 0)
        ((throughIncrement.lookup 6 (by decide)).trans cursor) exactNext (show start + 51 ≤ image.size by omega) code.save safe
    change At image saved base (start + 51) at atOffer
    obtain ⟨after, delivered, deliveredFrame, result, endpoint⟩ :=
      X86PlacedRegisterMove.executes (handlers other extra) vector atOffer (by omega) 0 10 word
        ((storeFrame.lookup 0 (by decide)).trans ((incremented.lookup 0 (by decide)).trans found)) code.offer
    have moved := X86StateFrame.registerOnly deliveredFrame
    have frame : X86StateFrame.Frame clobbers (positionBytes header) before after :=
      ((throughIncrement.trans storeFrame).trans moved).mono (by decide) (by simp [positionBytes])
    have arrived : Ready header region window (pos + 1) after :=
      ⟨inside, nextPos.preserved moved (by simp),
        ready.count.preserved frame (header.separate_words (by decide)),
        ready.address.preserved frame (header.separate_words (by decide)), ready.postings.kept frame outside⟩
    have take := X86FuelPrefix.fetches_then 7 1 before readout bumped readCost incrementRan
    have advance := X86FuelPrefix.fetches_then 8 1 before bumped saved take wrote
    exact ⟨after, X86FuelPrefix.fetches_then 9 1 before saved after advance delivered, frame, result, arrived, endpoint⟩
  · simp [cost, writes, Reached, inside] at continuation ⊢
    exact ⟨checked, ranPrelude, prelude, Nat.le_antisymm ready.bounded (Nat.le_of_not_gt inside),
      ready.kept prelude (by intro; simp) (by intro; simp), ⟨continuation⟩⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePostingCursor
