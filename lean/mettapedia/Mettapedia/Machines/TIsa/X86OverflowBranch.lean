module

public import Mettapedia.Machines.TIsa.X86SignedOverflow
public import Mettapedia.Machines.TIsa.X86PlacedArithmetic
public import Mettapedia.Machines.TIsa.X86NativeJcc

/-!
# A sum or difference followed by JO at placed instruction boundaries

`JO rel32` is the near conditional jump `0F 80`, whose condition is the
overflow bit of RFLAGS. The fetched jump reaches its target exactly when that
bit is set and otherwise falls through to the next instruction. A placed
register ADD or SUB writes the wrapped result and sets the bit to signed
overflow of its operands, so ADD (or SUB) followed by JO writes the result and
reaches the jump target exactly on `saddOverflow` (or `ssubOverflow`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Machines.TIsa.X86OverflowBranch

open _root_.X86Registers X86RegisterRefinement X86Execution
open X86PlacedInstruction (At)
open X86PlacedScalar (Code registerCode window handlers)
open X86Arithmetic (DefinedOperation opcode result linkedHandlers)
open X86TwoByteDispatch (escapePacket)
open X86SignedOverflow (overflows)
local instance : MemoryPrimitives := X86Memory.ordinary

/-- The bytes of `JO rel32`: `0F 80` and the little-endian displacement. -/
def code (displacement : BitVec 32) : List Nat :=
  [0x0f, 0x80] ++ (List.range 4).map fun byte => (displacement.extractLsb' (8 * byte) 8).toNat

theorem code_length (displacement : BitVec 32) : (code displacement).length = 6 := by
  simp [code]

/-- A fetched JO at `start` with its displacement, the flags it reads and its target. -/
structure Inputs (state : State) extends X86PlainFetch.Facts state where
  start : BitVec 48
  target : BitVec 48
  flags : BitVec 32
  displacement : BitVec 32
  upper : start.toInt + 6 < (2^47 : Int)
  jump : target.toInt = start.toInt + 6 + displacement.toInt
  rip : state.regs.get? .rip = some (start.signExtend 64)
  flagsKnown : state.regs.get? .rflags = some flags
  quiet : state.regs.get? .log_register_writes = some false
  bytes : codeLoaded state start.toInt (code displacement)

/-- The fetched JO moves RIP to its target exactly when the overflow bit is set. -/
theorem fetched (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) (state : State) (input : Inputs state) :
    letI : OtherOpcodeHandlers := X86EscapeFetch.linked other extra
    letI : VectorOpcodeHandlers := vector
    (Functions.x86_fetch_decode_execute ()).run state =
      .ok () (X86Move.putPointer state
        (if (1#1) == Functions._get_rflagsbits_of input.flags then input.target
          else address input.start.toInt 6)) := by
  let : OtherOpcodeHandlers := X86EscapeFetch.linked other extra
  let : VectorOpcodeHandlers := vector
  let second := address input.start.toInt 1
  let tail := address input.start.toInt 2
  let finish := address input.start.toInt 6
  have position (offset : Nat) (within : offset ≤ 6) :
      (address input.start.toInt offset).toInt = input.start.toInt + offset :=
    address_toInt _ (BitVec.le_toInt input.start) input.upper offset within
  have step1 : input.start.toInt + 1 = second.toInt := (position 1 (by decide)).symm
  have step2 : second.toInt + 1 = tail.toInt := by
    change (address input.start.toInt 1).toInt + 1 = (address input.start.toInt 2).toInt
    rw [position 1 (by decide), position 2 (by decide)]
    omega
  have advance : tail.toInt + 4 = finish.toInt := by
    change (address input.start.toInt 2).toInt + 4 = (address input.start.toInt 6).toInt
    rw [position 2 (by decide), position 6 (by decide)]
    omega
  have jump : input.target.toInt = finish.toInt + input.displacement.toInt := by
    change input.target.toInt = (address input.start.toInt 6).toInt + input.displacement.toInt
    rw [position 6 (by decide)]
    exact input.jump
  have startPoint : address input.start.toInt 0 = input.start := by simp [address]
  have firstByte : state.mem.get? (input.start.signExtend 52).toNat = some (0x0f#8) := by
    simpa only [startPoint] using input.bytes 0 0x0f (by simp [code])
  have secondByte : state.mem.get? (second.signExtend 52).toNat = some (0x80#8) := by
    simpa only [second] using input.bytes 1 0x80 (by simp [code])
  have displacementBytes : ∀ index < 4,
      state.mem.get? ((address tail.toInt index).signExtend 52).toNat =
        some (input.displacement.extractLsb' (8 * index) 8) := by
    intro index within
    have located : address tail.toInt index = address input.start.toInt (2 + index) := by
      change address (address input.start.toInt 2).toInt index = _
      rw [position 2 (by decide)]
      simp [address, Int.add_assoc]
    rw [located]
    have byte : (code input.displacement)[2 + index]? =
        some (input.displacement.extractLsb' (8 * index) 8).toNat := by
      interval_cases index <;> rfl
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using input.bytes _ _ byte
  rw [X86EscapeFetch.fetch_to_escape state input.start second input.control input.attributes step1
    input.status input.fault input.msrs input.segments input.longMode input.codeMode input.application
    input.rip firstByte]
  change (@Functions.two_byte_opcode_decode_and_execute X86Memory.ordinary other extra
    .Mode_64bit input.start second escapePacket (0#8) (0x0f#8)).run state = _
  rw [@X86TwoByteDispatch.decode_to_branch_opcode other extra (0x80#8) state input.start second
    tail (0#8) input.attributes (input.start.signExtend 64) step2 input.segments input.application
    input.rip rfl rfl rfl secondByte]
  exact X86NearBranch.handler_with_condition (0x80#8)
    ((1#1) == Functions._get_rflagsbits_of input.flags) state input.start tail finish input.target
    escapePacket 0 input.attributes (input.start.signExtend 64) input.displacement (by omega)
    advance jump (by rfl) input.segments input.application input.rip
    (X86SignedOverflow.overflow_condition state input.flags input.flagsKnown) input.quiet
    displacementBytes

/-- JO at a placed boundary: the next boundary is the target exactly when the
overflow bit of the flags at the jump is set. -/
theorem placed (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) {image : NativeImage.View} {state : State} {base : BitVec 48}
    {offset target : Nat} (point : At image state base offset)
    (inside : offset + 6 ≤ image.size) (targetInside : target ≤ image.size)
    (displacement : BitVec 32) (relative : (target : Int) = offset + 6 + displacement.toInt)
    (bytes : Code image offset (code displacement)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 1).run state = .ok () after ∧
      RegisterFrame {.rip} state after ∧
      Nonempty (At image after base
        (if (1#1) == Functions._get_rflagsbits_of point.flags then target else offset + 6)) := by
  let : OtherOpcodeHandlers := handlers other extra
  let : VectorOpcodeHandlers := vector
  let input : Inputs state :=
    { point.mode with
      start := address base.toInt offset
      target := address base.toInt target
      flags := point.flags
      displacement := displacement
      upper := by
        rw [point.location _ (by omega)]
        have := point.upper
        omega
      jump := by
        rw [point.location target targetInside, point.location offset (by omega)]
        omega
      rip := point.rip
      flagsKnown := point.knownFlags
      quiet := point.quiet
      bytes := point.bytes _ (by omega) _ bytes }
  have ran := fetched (handlers other extra) extra vector state input
  have installed : X86EscapeFetch.linked (handlers other extra) extra = handlers other extra := rfl
  rw [installed] at ran
  let next := if (1#1) == Functions._get_rflagsbits_of point.flags then target else offset + 6
  have arrives : (if (1#1) == Functions._get_rflagsbits_of input.flags then input.target
      else address input.start.toInt 6) = address base.toInt next := by
    change (if (1#1) == Functions._get_rflagsbits_of point.flags then address base.toInt target
      else address (address base.toInt offset).toInt 6) = _
    rw [point.relative_address offset 6 (by omega)]
    unfold next
    split <;> rfl
  rw [arrives] at ran
  have frame := pointer_frame state (address base.toInt next)
  exact ⟨_, X86FuelPrefix.fetches_one _ _ ran, frame, ⟨point.advance frame (by decide)
    (X86FuelPrefix.pointer_rip _ _) point.flags
    ((frame.registers .rflags (by decide)).trans point.knownFlags)⟩⟩

/-- A placed register ADD or SUB: the result is written and the next boundary
carries flags whose overflow bit is signed overflow of the operands. -/
theorem placed_arithmetic (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    {image : NativeImage.View} {state : State} {base : BitVec 48} {offset : Nat}
    (point : At image state base offset) (inside : offset + 3 ≤ image.size)
    (op : DefinedOperation) (source destination : Fin 16) (left right : Word)
    (sourceRead : lookup state source = some right)
    (destinationRead : lookup state destination = some left)
    (bytes : Code image offset (registerCode (opcode op) source destination)) :
    letI : OtherOpcodeHandlers := linkedHandlers other
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 1).run state = .ok () after ∧
      RegisterFrame (X86PlacedArithmetic.writes destination) state after ∧
      lookup after destination = some (result op left right) ∧
      ∃ next : At image after base (offset + 3),
        Functions._get_rflagsbits_of next.flags = Functions.bool_to_bits (overflows op left right) := by
  let : OtherOpcodeHandlers := linkedHandlers other
  let : VectorOpcodeHandlers := vector
  let fetch := window point inside (opcode op) source destination bytes
  obtain ⟨output, ran, outputBit⟩ := X86SignedOverflow.fetched_register64_defined other vector op state
    source destination fetch left right point.flags sourceRead destinationRead point.knownFlags
    point.quiet
  let flags := X86Flags.mergeFlags point.flags output
  let value := result op left right
  let next := address base.toInt (offset + 3)
  change (Functions.x86_fetch_decode_execute ()).run state =
    .ok () (X86Move.putPointer (X86Flags.putFlags (put state destination value) flags) next) at ran
  let after := X86Move.putPointer (X86Flags.putFlags (put state destination value) flags) next
  let tail := (flags_frame (put state destination value) flags).trans (pointer_frame _ next)
  have frame : RegisterFrame (X86PlacedArithmetic.writes destination) state after := by
    apply ((put_frame state destination value).trans tail).mono
    intro register member
    simp only [X86PlacedArithmetic.writes, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at member ⊢
    tauto
  have outside : key destination ∉ ({Register.rflags} ∪ {Register.rip} : Finset Register) :=
    (by decide : ∀ reg : Fin 16, key reg ∉ ({Register.rflags} ∪ {Register.rip} : Finset Register))
      destination
  have data : X86PlacedArithmetic.writes destination ⊆ dataRegisters := by
    intro register member
    simp only [X86PlacedArithmetic.writes, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · exact data_key destination
    · decide
    · decide
  have newFlags : after.regs.get? .rflags = some flags := by
    unfold after
    rw [(pointer_frame _ _).registers .rflags (by decide)]
    simp [X86Flags.putFlags]
  refine ⟨after, X86FuelPrefix.fetches_one _ _ ran, frame,
    (tail.lookup _ outside).trans (lookup_put_same _ _ _),
    point.advance frame data (X86FuelPrefix.pointer_rip _ _) flags newFlags, ?_⟩
  change Functions._get_rflagsbits_of (X86Flags.mergeFlags point.flags output) = _
  rw [X86SignedOverflow.merged_overflow, outputBit]

/-- ADD (or SUB) and then JO at consecutive placed boundaries: the result is
written, and the jump reaches its target exactly on signed overflow of the
operands, falling through to the boundary after the jump otherwise. -/
theorem arithmetic_then_jump (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) {image : NativeImage.View} {state : State} {base : BitVec 48}
    {offset target : Nat} (point : At image state base offset)
    (op : DefinedOperation) (source destination : Fin 16) (left right : Word)
    (sourceRead : lookup state source = some right)
    (destinationRead : lookup state destination = some left)
    (arithmetic : Code image offset (registerCode (opcode op) source destination))
    (inside : offset + 9 ≤ image.size) (targetInside : target ≤ image.size)
    (displacement : BitVec 32) (relative : (target : Int) = offset + 9 + displacement.toInt)
    (jump : Code image (offset + 3) (code displacement)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 2).run state = .ok () after ∧
      RegisterFrame (X86PlacedArithmetic.writes destination) state after ∧
      lookup after destination = some (result op left right) ∧
      Nonempty (At image after base (if overflows op left right then target else offset + 9)) := by
  let h := handlers other extra
  obtain ⟨middle, first, firstFrame, written, next, bit⟩ :=
    placed_arithmetic h vector point (by omega) op source destination left right sourceRead
      destinationRead arithmetic
  obtain ⟨after, second, secondFrame, ⟨arrived⟩⟩ :=
    placed other extra vector next (by omega) targetInside displacement (by push_cast; omega) jump
  rw [bit, X86SignedOverflow.set_bit_sense, show offset + 3 + 6 = offset + 9 by omega] at arrived
  refine ⟨after, @X86FuelPrefix.fetches_then h vector 1 1 state middle after first second,
    (firstFrame.trans secondFrame).mono ?_,
    (secondFrame.lookup destination
      ((by decide : ∀ reg : Fin 16, key reg ∉ ({Register.rip} : Finset Register)) destination)).trans
        written, ⟨arrived⟩⟩
  intro register member
  simp only [X86PlacedArithmetic.writes, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at member ⊢
  tauto

end Mettapedia.Machines.TIsa.X86OverflowBranch
