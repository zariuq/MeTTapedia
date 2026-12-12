module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeFundedPublication
public import Mettapedia.Machines.TIsa.StoreInstructions.NativeObserverScratch

@[expose] public section

/-!
# Load the prior snapshot, successor, and allowance at the handoff

The observation tape need not preserve publication registers.
They are loaded after it, from words outside its scratch
descriptor. The actual observation bit is untouched.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativePublicationInputs

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls Cell Reads Encoding footprint)
open X86PlacedScalar (Code Jump jumpDelta)
open NativeArenaGeometry (Region)
open NativeBindingRootMemory (Covered)
open NativeWords (Wiring)
open NativeLoads (Load)
open MemoryBinding (Native)
local instance : MemoryPrimitives := X86Memory.ordinary

abbrev Bank := WordRegion.Region 24

def Bank.region (bank : Bank) : Region 24 := ⟨bank.pointer, bank.aligned, bank.area⟩
def Bank.scratch (bank : Bank) : NativeObserverScratch.Layout := bank.region.slice 0 19 (by decide) (by decide) (by decide)

theorem Bank.scratch_pointer (bank : Bank) : bank.scratch.pointer = bank.pointer := BitVec.add_zero _

theorem Bank.scratch_slot (bank : Bank) (i : Fin 19) :
    (bank.scratch.cell i).address = (bank.cell ⟨i.val, i.isLt.trans (by decide)⟩).address := by
  rw [Bank.scratch, Region.slice_address, Nat.zero_add]
  rfl

theorem Bank.slot_covered (bank : Bank) (i : Fin 24) : Covered bank.region (footprint (bank.cell i).address) := by
  have same : ((bank.region.slice 0 24 (by decide) (by decide) (by decide)).cell i).address = (bank.cell i).address := by
    rw [Region.slice_address, Nat.zero_add]
    rfl
  rw [← same]
  exact Covered.cell _ 0 24 (by decide) (by decide) (by decide) i

def wiring : Wiring := ⟨3, by decide, by decide, .direct 2 (by decide) (by decide), 9, by decide, by decide⟩
def rootEncoding : Encoding := .direct 7 (by decide) (by decide)
def rootToken : Fin 16 := 8

def root (pointer : Word) (displacement : BitVec 32) (cell : Cell pointer displacement) : NativeArrayUpdate.Root wiring :=
  ⟨rootEncoding, pointer, displacement, cell, rootToken, by decide, by decide⟩

theorem fitted (pointer : Word) (displacement : BitVec 32) (cell : Cell pointer displacement) :
    NativeFundedPublication.WiringFits wiring (root pointer displacement cell) :=
  ⟨by decide, by decide, by change Register.rdi ∉ NativeFiringGate.clobbers; decide,
    by change Register.r8 ∉ NativeFiringGate.clobbers; decide, by decide⟩

structure Values where
  oldArray : Word
  newArray : Word
  rootBase : Word
  published : Word
  unspent : Word

structure Resident (bank : Bank) (words : Values) (before : Native) : Prop where
  oldArray : Reads before (bank.cell 19).address words.oldArray
  newArray : Reads before (bank.cell 20).address words.newArray
  rootBase : Reads before (bank.cell 21).address words.rootBase
  published : Reads before (bank.cell 22).address words.published
  unspent : Reads before (bank.cell 23).address words.unspent

theorem Bank.prefix_away (bank : Bank) {bytes : Finset ℕ} (written : Covered bank.scratch.region bytes)
    (i : Fin 24) (outside : 19 ≤ i.val) : Disjoint (footprint (bank.cell i).address) bytes := by
  apply Finset.disjoint_left.mpr
  intro byte named touched
  obtain ⟨slot, member⟩ := written byte touched
  have same : ((bank.scratch.region.wordCell slot).cell 0).address = (bank.scratch.cell slot).address := by
    rw [Region.wordCell, Region.slice_address, Fin.val_zero, Nat.add_zero]
    rfl
  rw [same, bank.scratch_slot] at member
  have different : i ≠ (⟨slot.val, slot.isLt.trans (by decide)⟩ : Fin 24) := by
    intro same
    have impossible : i.val = slot.val := congrArg Fin.val same
    have bounded := slot.isLt
    omega
  exact Finset.disjoint_left.mp (bank.separate_words different) named member

theorem Resident.kept {bank : Bank} {words : Values} {before after : Native} {regs : Finset Register}
    {bytes : Finset ℕ} (saved : Resident bank words before) (frame : X86StateFrame.Frame regs bytes before after)
    (outside : ∀ i : Fin 24, 19 ≤ i.val → Disjoint (footprint (bank.cell i).address) bytes) : Resident bank words after :=
  ⟨saved.oldArray.preserved frame (outside 19 (by decide)), saved.newArray.preserved frame (outside 20 (by decide)),
    saved.rootBase.preserved frame (outside 21 (by decide)), saved.published.preserved frame (outside 22 (by decide)),
    saved.unspent.preserved frame (outside 23 (by decide))⟩

private def source : NativeLoads.Base := ⟨6, by decide, by decide⟩

private def loads (bank : Bank) (words : Values) : List (Load source bank.pointer) :=
  [⟨3, by decide, 152, bank.cell 19, words.oldArray⟩,
   ⟨2, by decide, 160, bank.cell 20, words.newArray⟩,
   ⟨7, by decide, 168, bank.cell 21, words.rootBase⟩,
   ⟨8, by decide, 176, bank.cell 22, words.published⟩,
   ⟨14, by decide, 184, bank.cell 23, words.unspent⟩]

def emit : List ℕ :=
  NativeGuardOperands.stackCode ++
    (X86DataLoad.code true 3 6 152 ++ (X86DataLoad.code true 2 6 160 ++ (X86DataLoad.code true 7 6 168 ++
      (X86DataLoad.code true 8 6 176 ++ X86DataLoad.code true 14 6 184))))

theorem emit_size : emit.length = 38 := rfl

abbrev clobbers : Finset Register := {.rdx, .rbx, .rsi, .rdi, .r8, .r14, .rip}
theorem clobbers_data : clobbers ⊆ dataRegisters := by decide
noncomputable abbrev handlers := X86IndexedAddress.handlers

structure Loaded (words : Values) (state : Native) : Prop where
  oldArray : lookup state 3 = some words.oldArray
  newArray : lookup state 2 = some words.newArray
  rootBase : lookup state 7 = some words.rootBase
  published : lookup state 8 = some words.published
  fuel : lookup state 14 = some words.unspent

/-- Only six instructions between the retained observation
bit and the funding block. No data is copied into scratch
and no publication address is reconstructed from a trial. -/
theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start : ℕ} {before : Native} (bank : Bank)
    (point : At image before base start) (controls : Controls before) (stack : lookup before 4 = some bank.pointer)
    (words : Values) (saved : Resident bank words before) (extent : start + 38 ≤ image.size) (code : Code image start emit) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 6).run before = .ok () after ∧ X86StateFrame.Frame clobbers ∅ before after ∧
      Loaded words after ∧ Nonempty (At image after base (start + 38)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨stackCode, readCode⟩ := NativeWords.code_append (show Code image start (NativeGuardOperands.stackCode ++ _) from code)
  obtain ⟨a, opened, moved, address, ⟨atLoad⟩⟩ := X86PlacedRegisterMove.executes (handlers other extra) vector
    point (by omega) 4 6 bank.pointer stack stackCode
  have stackFrame := X86StateFrame.registerOnly moved
  have inputs (move : Load source bank.pointer) (member : move ∈ loads bank words) : Reads a move.cell.address move.value := by
    simp only [loads, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact saved.oldArray.preserved stackFrame (by simp)
    · exact saved.newArray.preserved stackFrame (by simp)
    · exact saved.rootBase.preserved stackFrame (by simp)
    · exact saved.published.preserved stackFrame (by simp)
    · exact saved.unspent.preserved stackFrame (by simp)
  obtain ⟨after, read, framed, fields, endpoint⟩ := NativeLoads.fetched other extra vector (show At image a base (start + 3) from atLoad)
    (controls.transport stackFrame (by decide)) (loads bank words)
    (show start + 3 + 35 ≤ image.size from extent) readCode address inputs (by simp [loads])
  have regs : NativeLoads.clobbers (loads bank words) ⊆ clobbers := by
    simp only [loads, NativeLoads.clobbers, NativeWords.touched, Load.wiring, Finset.union_subset_iff, Finset.empty_subset, and_true]
    decide
  have leading : ({Register.rsi, Register.rip} : Finset Register) ⊆ clobbers := by decide
  have all : X86StateFrame.Frame clobbers ∅ before after :=
    (stackFrame.trans framed).mono (Finset.union_subset leading regs) (by simp)
  have exact (i : Fin 5) := fields ((loads bank words)[i.val]'(i.isLt)) (List.getElem_mem _)
  exact ⟨after, X86FuelPrefix.fetches_then 1 5 before a after opened read, all,
    ⟨exact 0, exact 1, exact 2, exact 3, exact 4⟩, endpoint⟩

def decline (start next : ℕ) : List ℕ :=
  NativeGuardOperands.stackCode ++
    (X86DataLoad.code true 14 6 184 ++ X86UnconditionalJump.Block.code (jumpDelta (start + 10) next))

theorem decline_size (start next : ℕ) : (decline start next).length = 15 := rfl

/-- An observation can borrow R14 for scratch. The
    refusal continuation restores the allowance before
    returning to the search, without touching the store. -/
theorem fetched_decline (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start next : ℕ} {before : Native} (bank : Bank)
    (point : At image before base start) (controls : Controls before) (stack : lookup before 4 = some bank.pointer)
    (balance : Word) (saved : Reads before (bank.cell 23).address balance)
    (extent : start + 15 ≤ image.size) (target : next ≤ image.size) (short : image.size < 2 ^ 31)
    (code : Code image start (decline start next)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 3).run before = .ok () after ∧ X86StateFrame.Frame clobbers ∅ before after ∧
      lookup after 14 = some balance ∧ Nonempty (At image after base next) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  obtain ⟨stackCode, later⟩ := NativeWords.code_append (show Code image start (NativeGuardOperands.stackCode ++ _) from code)
  obtain ⟨load, branch⟩ := NativeWords.code_append later
  have jump : Jump image (start + 10) next := by
    refine ⟨extent, target, ?_, branch⟩
    unfold jumpDelta
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    omega
  obtain ⟨a, opened, moved, address, ⟨atLoad⟩⟩ := X86PlacedRegisterMove.executes (handlers other extra) vector
    point (by omega) 4 6 bank.pointer stack stackCode
  have first := X86StateFrame.registerOnly moved
  let wire : Wiring := ⟨6, by decide, by decide, source.encoding, 14, by decide, by decide⟩
  obtain ⟨middle, loaded, loadFrame, value, ⟨atJump⟩⟩ :=
    (NativeWords.Source.copy 184 (bank.cell 23)).fetch (handlers other extra) vector wire balance
      (show At image a base (start + 3) from atLoad) (controls.transport first (by decide)) address
      (saved.preserved first (by simp)) (show start + 3 + 7 ≤ image.size from by omega) load
  obtain ⟨after, hopped, hopFrame, endpoint⟩ :=
    X86PlacedScalar.jump (X86PlacedFrameAddress.nativeBase other) extra vector
      (show At image middle base (start + 10) from atJump) jump
  have second := X86StateFrame.registerOnly hopFrame
  have all : X86StateFrame.Frame clobbers ∅ before after :=
    ((first.trans loadFrame).trans second).mono (by decide) (by simp)
  have same : NativeWords.handlers (handlers other extra) = handlers other extra := rfl
  rw [same] at loaded
  exact ⟨after, X86FuelPrefix.fetches_then 2 1 before middle after
    (X86FuelPrefix.fetches_then 1 1 before a middle opened loaded) hopped, all,
    (second.lookup 14 (by decide)).trans value, endpoint⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativePublicationInputs

end
