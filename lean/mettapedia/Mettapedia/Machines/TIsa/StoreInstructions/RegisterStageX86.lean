module

public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterDispatchTIsa
public import Mettapedia.Machines.TIsa.X86PlacedRegisterMove

/-!
# A fetched stage of the register program

The block loads its operands, then branches on the actual dispatch tag.
An advancing stage copies the reply to the match register and falls
through. The other tags jump to the region's exit without changing the
match register.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.RegisterPlan.X86

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (Controls)
open X86PlacedScalar (Code CompareBranch registerCode)
open RegisterDispatch (Bank words registers tree)
open RegisterInstruction (Fields Tag)
open MemoryBinding (Native)

local instance : MemoryPrimitives := X86Memory.ordinary
noncomputable abbrev handlers := NativeLoads.handlers

def testEntry (start : Nat) : Nat := start + (10 + (28 + tree.width))
def stageWidth : Nat := 10 + (28 + tree.width) + 12
def moveReply : List Nat := registerCode 0x89 10 9
def bind (bank : Bank) : List Nat := X86PlacedWideImmediate.bytes 3 bank.pointer

def emitStage (bank : Bank) (fields : Fields) (start exit : Nat) : List Nat :=
  bind bank ++ (RegisterDispatch.X86.emit bank fields (start + 10) (testEntry start) ++
    (NativeDecisions.compareBytes .equal 11 14 (testEntry start) exit ++ moveReply))

theorem stage_size (bank : Bank) (fields : Fields) (start exit : Nat) :
    (emitStage bank fields start exit).length = stageWidth := by
  simp [emitStage, stageWidth, RegisterDispatch.X86.size, NativeDecisions.compare_size,
    show (bind bank).length = 10 from rfl, show moveReply.length = 3 from rfl, Nat.add_assoc]

structure StagePlaced (image : NativeImage.View) (bank : Bank) (fields : Fields) (start exit : Nat) : Prop where
  extent : start + stageWidth ≤ image.size
  bankCode : Code image start (bind bank)
  dispatch : RegisterDispatch.X86.Placed image bank fields (start + 10) (testEntry start)
  check : CompareBranch image (testEntry start) exit .equal 11 14
  update : Code image (testEntry start + 9) moveReply

theorem stage_placed (image : NativeImage.View) (bank : Bank) (fields : Fields) (start exit : Nat)
    (room : start + stageWidth ≤ image.size) (target : exit ≤ image.size) (short : image.size < 2^31)
    (resident : Code image start (emitStage bank fields start exit)) : StagePlaced image bank fields start exit := by
  obtain ⟨bankCode, rest⟩ := NativeWords.code_append (show Code image start (bind bank ++ _) from resident)
  rw [show (bind bank).length = 10 from rfl] at rest
  obtain ⟨dispatch, rest⟩ := NativeWords.code_append rest
  rw [RegisterDispatch.X86.size] at rest
  change Code image (testEntry start) _ at rest
  obtain ⟨testCode, moveCode⟩ := NativeWords.code_append rest
  rw [NativeDecisions.compare_size] at moveCode
  exact ⟨room, bankCode, RegisterDispatch.X86.placed_of_emitted image bank fields _ _
    (by rw [RegisterDispatch.X86.size]; unfold stageWidth at room; omega)
    (by unfold testEntry stageWidth at *; omega) short dispatch,
    NativeDecisions.compare_placed image .equal 11 14 _ _ (by unfold testEntry stageWidth at *; omega)
      target short testCode, moveCode⟩

abbrev writes : Finset Register := {.rbx, .rdi, .r8, .r10, .rdx, .r11, .r9, .rflags, .rip}
theorem writes_data : writes ⊆ dataRegisters := by decide

private theorem head_writes (bank : Bank) (fields : Fields) : RegisterDispatch.X86.clobbers bank fields ⊆ writes := by
  simp [RegisterDispatch.X86.clobbers, RegisterDispatch.X86.loads, RegisterDispatch.X86.load,
    NativeLoads.clobbers, NativeWords.touched, NativeLoads.Load.wiring, NativeDecisions.clobbers]
  all_goals decide

def stageCost (fields : Fields) (current : Word) : Nat :=
  1 + (4 + tree.cost (registers fields current)) + 2 + if fields.route current = .advance then 1 else 0

structure StageReached (bank : Bank) (fields : Fields) (current : Word) (image : NativeImage.View)
    (base : BitVec 48) (start exit : Nat) (before after : Native) : Prop where
  frame : X86StateFrame.Frame writes ∅ before after
  tag : lookup after 11 = some ((fields.route current).word.zeroExtend 64)
  reply : lookup after 10 = some fields.update
  nextMatch : lookup after 9 = some (if fields.route current = .advance then fields.update else current)
  endpoint : Nonempty (At image after base (if fields.route current = .advance then start + stageWidth else exit))

theorem stage_fetched (bank : Bank) (fields : Fields) (current : Word)
    (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {base : BitVec 48} {start exit : Nat} {before : Native}
    (point : At image before base start) (controls : Controls before)
    (placed : StagePlaced image bank fields start exit)
    (resident : WordFrameTransfer.X86.Ready bank (words fields) before)
    (zero : lookup before 0 = some 0) (one : lookup before 1 = some 1)
    (three : lookup before 14 = some 3) (currentInput : lookup before 9 = some current) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches (stageCost fields current)).run before = .ok () after ∧
      StageReached bank fields current image base start exit before after := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  have room := placed.extent
  unfold stageWidth at room
  obtain ⟨addressed, ranAddress, addressRegs, pointer, ⟨loadedAt⟩⟩ :=
    X86PlacedWideImmediate.materializes (handlers other extra) vector point (by omega) 3 bank.pointer placed.bankCode
  have installed : X86FrameStore.linkedHandlers (handlers other extra) = handlers other extra := rfl
  rw [installed] at ranAddress
  have binding : X86StateFrame.Frame writes ∅ before addressed :=
    (X86StateFrame.registerOnly addressRegs).mono (by decide) (by simp)
  obtain ⟨routed, ranRoute, dispatchFrame, readTag, update, still, ⟨atCheck⟩⟩ :=
    RegisterDispatch.X86.fetched bank fields current other extra vector loadedAt
      (controls.transport binding writes_data) (by omega) placed.dispatch pointer
      (fun i => (resident i).preserved binding (by simp))
      ((binding.lookup 0 (by decide)).trans zero) ((binding.lookup 1 (by decide)).trans one)
      ((addressRegs.lookup 9 (by decide)).trans currentInput)
  have routedFrame : X86StateFrame.Frame writes ∅ before routed :=
    (binding.trans dispatchFrame).mono (Finset.union_subset (Finset.Subset.refl _) (head_writes _ _)) (by simp)
  let value := (fields.route current).word.zeroExtend 64
  obtain ⟨checked, ranCheck, checkRegs, atNext⟩ :=
    X86PlacedScalar.compare_branch (X86PlacedFrameAddress.nativeBase other) extra vector atCheck
      .equal 11 14 placed.check value 3 readTag ((routedFrame.lookup 14 (by decide)).trans three)
  have checkedFrame : X86StateFrame.Frame writes ∅ before checked :=
    (routedFrame.trans (X86StateFrame.registerOnly checkRegs)).mono (by decide) (by simp)
  have ran := X86FuelPrefix.fetches_then (1 + (4 + tree.cost (registers fields current))) 2 before routed checked
    (X86FuelPrefix.fetches_then 1 _ before addressed routed ranAddress ranRoute) ranCheck
  have check : Comparison.evaluate .equal value 3 = decide (fields.route current = .advance) := by
    apply Bool.eq_iff_iff.mpr
    rw [Comparison.evaluate, beq_iff_eq, decide_eq_true_eq]
    have tagTest (tag : Tag) : tag.word.zeroExtend 64 = 3 ↔ tag = .advance := by cases tag <;> decide +kernel
    exact tagTest _
  have tag := (checkRegs.lookup 11 (by decide)).trans readTag
  have reply := (checkRegs.lookup 10 (by decide)).trans update
  by_cases advance : fields.route current = .advance
  · have target : Nonempty (At image checked base (testEntry start + 9)) := by
      simpa only [check, decide_eq_true_eq, if_pos advance] using atNext
    obtain ⟨target⟩ := target
    obtain ⟨after, moved, written, newMatch, endpoint⟩ :=
      X86PlacedRegisterMove.executes (handlers other extra) vector target
        (by unfold testEntry; omega) 10 9 fields.update reply placed.update
    refine ⟨after, ?_, ⟨(checkedFrame.trans (X86StateFrame.registerOnly written)).mono (by decide) (by simp),
      (written.lookup 11 (by decide)).trans tag, (written.lookup 10 (by decide)).trans reply, ?_, ?_⟩⟩
    · simpa only [stageCost, if_pos advance] using X86FuelPrefix.fetches_then _ 1 before checked after ran moved
    · simpa only [if_pos advance] using newMatch
    · simpa [if_pos advance, testEntry, stageWidth, Nat.add_assoc] using endpoint
  · refine ⟨checked, ?_, ⟨checkedFrame, tag, reply, ?_, ?_⟩⟩
    · simpa only [stageCost, if_neg advance, Nat.add_zero] using ran
    · simpa only [if_neg advance] using (checkRegs.lookup 9 (by decide)).trans still
    · simpa only [check, decide_eq_true_eq, if_neg advance] using atNext

end Mettapedia.Machines.TIsa.StoreInstructions.RegisterPlan.X86
