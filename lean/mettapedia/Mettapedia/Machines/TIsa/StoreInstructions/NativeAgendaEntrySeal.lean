module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeEquationAgenda
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeAgendaPublish
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeResolveTest

/-!
# Enter resolution without copying the premise equations

Both chain handles are read from their cells. An empty
prefix reuses the published extent. A nonempty prefix
publishes the last appended handle as the new extent.
The equation records never move at this boundary.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeAgendaEntrySeal

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (CodeApart Controls Reads footprint)
open X86PlacedScalar (Code registerCode)
open NativeRoleGate (WordAt)
open NativeLoads (Load)
open PackedEquations (Arena)
open NativeAgendaRecords (Ready)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

inductive Mode where | unchanged | appended
  deriving DecidableEq, Repr

def Mode.size : Mode → ℕ | .unchanged => 25 | .appended => 38
def Mode.steps : Mode → ℕ | .unchanged => 4 | .appended => 7

def loads (localOffset baseOffset : BitVec 32) : List ℕ :=
  X86DataLoad.code true 11 6 localOffset ++ X86DataLoad.code true 7 6 baseOffset

def lengthCode : List ℕ := registerCode 0x89 11 14

def emit (mode : Mode) (localOffset baseOffset : BitVec 32) (start next : ℕ) : List ℕ :=
  loads localOffset baseOffset ++
    match mode with
    | .unchanged => NativeResolveTest.returnCode 14 2 (start + 14) next
    | .appended => lengthCode ++ NativeAgendaPublish.emit (start + 17) next

theorem emit_size (mode : Mode) (localOffset baseOffset : BitVec 32) (start next : ℕ) :
    (emit mode localOffset baseOffset start next).length = mode.size := by cases mode <;> rfl

structure Placed (image : NativeImage.View) (start next : ℕ) (localOffset baseOffset : BitVec 32) (mode : Mode) : Prop where
  inputFits : start + 14 ≤ image.size
  input : Code image start (loads localOffset baseOffset)
  exit :
    match mode with
    | .unchanged => NativeResolveTest.ReturnPlaced image 14 2 (start + 14) next
    | .appended => Code image (start + 14) lengthCode ∧ NativeAgendaPublish.Placed image (start + 17) next

theorem placed_of_emitted (image : NativeImage.View) (mode : Mode) (localOffset baseOffset : BitVec 32) (start next : ℕ)
    (extent : start + mode.size ≤ image.size) (target : next ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (emit mode localOffset baseOffset start next)) : Placed image start next localOffset baseOffset mode := by
  obtain ⟨input, rest⟩ := NativeWords.code_append (show Code image start (loads localOffset baseOffset ++ _) from code)
  have tail : Code image (start + 14) _ := rest
  cases mode with
  | unchanged =>
    change start + 25 ≤ image.size at extent
    exact ⟨by omega, input, NativeResolveTest.return_placed image 14 2 (start + 14) next (by omega) target short tail⟩
  | appended =>
    change start + 38 ≤ image.size at extent
    obtain ⟨length, entered⟩ := NativeWords.code_append (show Code image (start + 14)
      (lengthCode ++ NativeAgendaPublish.emit (start + 17) next) from tail)
    exact ⟨by omega, input, length, NativeAgendaPublish.placed_of_emitted image _ _ (by omega) target short entered⟩

abbrev clobbers : Finset Register := {.rdx, .rdi, .r11, .r14, .rip}
theorem clobbers_data : clobbers ⊆ dataRegisters := by decide
noncomputable abbrev handlers := X86IndexedAddress.handlers

def bytes {capacity : ℕ} (layout : NativeAgendaRecords.Layout capacity) : Mode → Finset ℕ
  | .unchanged => ∅
  | .appended => footprint (layout.header.cell 0).address

inductive Pending {capacity : ℕ} (layout : NativeAgendaRecords.Layout capacity) (arena : Arena) (root : Word) (before : Native) : Mode → Prop
  | unchanged : Ready layout arena before → Pending layout arena root before .unchanged
  | appended : NativeAgendaRecords.Records layout arena before →
      root = BitVec.ofNat 64 arena.size → Pending layout arena root before .appended

private def slotBase : NativeLoads.Base := ⟨6, by decide, by decide⟩

private def cells {slot : Word} (current shared : WordAt slot) (root baseRoot : Word) : List (Load slotBase slot) :=
  [⟨11, by decide, current.offset, current.cell, root⟩, ⟨7, by decide, shared.offset, shared.cell, baseRoot⟩]

theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start next : ℕ} {before : Native} {capacity : ℕ}
    {layout : NativeAgendaRecords.Layout capacity} {arena : Arena} {slot : Word} (current shared : WordAt slot)
    (root baseRoot : Word) (mode : Mode) (code : Placed image start next current.offset shared.offset mode)
    (point : At image before base start) (controls : Controls before)
    (sourcePointer : lookup before 6 = some slot) (destination : lookup before 5 = some layout.words.pointer)
    (currentRead : Reads before current.cell.address root) (sharedRead : Reads before shared.cell.address baseRoot)
    (pending : Pending layout arena root before mode)
    (codeApart : CodeApart image base (bytes layout mode)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches mode.steps).run before = .ok () after ∧
      X86StateFrame.Frame clobbers (bytes layout mode) before after ∧
      Ready layout arena after ∧ lookup after 11 = some root ∧ lookup after 7 = some baseRoot ∧ lookup after 14 = some 2 ∧
      Nonempty (At image after base next) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  have available (read : Load slotBase slot) (member : read ∈ cells current shared root baseRoot) :
      Reads before read.cell.address read.value := by
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact currentRead
    · exact sharedRead
  obtain ⟨loaded, read, readFrame, fields, ⟨atExit⟩⟩ :=
    NativeLoads.fetched other extra vector point controls (cells current shared root baseRoot) code.inputFits
      code.input sourcePointer available (by simp [cells])
  change At image loaded base (start + 14) at atExit
  change (X86FuelPrefix.fetches 2).run before = .ok () loaded at read
  have currentHere : lookup loaded 11 = some root :=
    fields ⟨11, by decide, current.offset, current.cell, root⟩ List.mem_cons_self
  have sharedHere : lookup loaded 7 = some baseRoot :=
    fields ⟨7, by decide, shared.offset, shared.cell, baseRoot⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
  cases pending with
  | unchanged ready =>
    obtain ⟨after, hopped, frame, two, endpoint⟩ := NativeResolveTest.fetched_return other extra vector atExit 14 2 code.exit
    have whole : X86StateFrame.Frame clobbers ∅ before after :=
      (readFrame.trans frame).mono (by simp only [cells, NativeLoads.clobbers, NativeWords.touched, Load.wiring, NativeResolveTest.returnClobbers,
        Finset.union_subset_iff, Finset.empty_subset, and_true]; decide) (by simp)
    exact ⟨after, X86FuelPrefix.fetches_then 2 2 before loaded after read hopped, whole, ready.preserved whole,
      (frame.lookup 11 (by decide)).trans currentHere, (frame.lookup 7 (by decide)).trans sharedHere, two, endpoint⟩
  | appended records length =>
    obtain ⟨lengthBytes, publication⟩ := code.exit
    have regs : NativeLoads.clobbers (cells current shared root baseRoot) ⊆ clobbers := by
      simp only [cells, NativeLoads.clobbers, NativeWords.touched, Load.wiring, Finset.union_subset_iff, Finset.empty_subset, and_true]
      decide
    obtain ⟨staged, moved, copyFrame, installed, ⟨atPublish⟩⟩ := X86PlacedRegisterMove.executes
      (handlers other extra) vector atExit (by have := publication.extent; omega) 11 14 root currentHere lengthBytes
    have through := readFrame.trans (X86StateFrame.registerOnly copyFrame)
    have noWrites : X86StateFrame.Frame clobbers ∅ before staged :=
      through.mono (Finset.union_subset regs (by decide)) (by simp)
    have retained : NativeAgendaRecords.Records layout arena staged :=
      ⟨records.fits, fun i j => (records.node i j).preserved noWrites (by simp)⟩
    obtain ⟨after, published, frame, ready, two, endpoint⟩ := NativeAgendaPublish.fetched other extra vector atPublish
      (controls.transport noWrites clobbers_data) publication retained ((noWrites.lookup 5 (by decide)).trans destination)
      (length ▸ installed) codeApart
    have all : X86StateFrame.Frame clobbers (bytes layout .appended) before after :=
      (noWrites.trans frame).mono (Finset.union_subset (Finset.Subset.refl _) (by decide)) (by simp [bytes])
    exact ⟨after, X86FuelPrefix.fetches_then 3 4 before staged after (X86FuelPrefix.fetches_then 2 1 before loaded staged read moved)
      published, all, ready, (frame.lookup 11 (by decide)).trans ((copyFrame.lookup 11 (by decide)).trans currentHere),
      (frame.lookup 7 (by decide)).trans ((copyFrame.lookup 7 (by decide)).trans sharedHere), two, endpoint⟩

namespace Examples

theorem an_empty_prefix_writes_no_extent {capacity : ℕ} (layout : NativeAgendaRecords.Layout capacity) :
    bytes layout .unchanged = ∅ := rfl

theorem appended_uses_a_distinct_native_path :
    Mode.steps .appended = Mode.steps .unchanged + 3 ∧ Mode.size .unchanged < Mode.size .appended := by decide +kernel

end Examples

end Mettapedia.Machines.TIsa.StoreInstructions.NativeAgendaEntrySeal
