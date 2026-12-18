module

public import Mettapedia.Machines.TIsa.X86BranchCondition
public import Mettapedia.Machines.TIsa.SignedOverflow

/-!
# The x86 overflow flag of a 64-bit sum or difference

The pinned Sail ADD and SUB primitives compute the overflow flag from the
65-bit signed result. For 64-bit operands that bit is `saddOverflow` or
`ssubOverflow` of the operands. The flag writer keeps it, the fetched
register instruction installs it in RFLAGS beside the written result, and the
JO condition (`0F 80`) reads it. Hence ADD or SUB followed by the JO
condition decides exactly signed overflow of the written result. The RIP
update of the near branch is the obligation of the generic rel32 handler.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace Mettapedia.Machines.TIsa.X86SignedOverflow

open _root_.X86Registers X86RegisterRefinement X86RegisterEncoding X86Execution
open Sail.ConcurrencyInterfaceV1
open X86Arithmetic (DefinedOperation operationNumber opcode result)

/-- Signed overflow of a defined operation on 64-bit operands. -/
def overflows : DefinedOperation → Word → Word → Bool
  | .add, left, right => left.saddOverflow right
  | .sub, left, right => left.ssubOverflow right

/-- The same predicate is the emitted software guard. -/
theorem overflows_eq_guard (operation : DefinedOperation) (left right : Word) :
    overflows operation left right =
      match operation with
      | .add => PreparedWordGuards.addOverflows left right
      | .sub => PreparedWordGuards.subOverflows left right := by
  cases operation
  · exact (SignedOverflow.addOverflows_eq left right).symm
  · exact (SignedOverflow.subOverflows_eq left right).symm

private theorem overflow_bit (state : State) (value : Int)
    (low : -(2 ^ 64 : Int) ≤ value) (high : value < 2 ^ 64) :
    (Functions.of_spec64 (Functions.bits_of_int value 65)).run state =
      .ok (Functions.bool_to_bits (decide ¬PreparedWordGuards.Fits (2 ^ 63) value)) state := by
  have exactValue : (Functions.bits_of_int value 65).toInt = value := by
    rw [X86Alu.bits_of_int_eq]
    exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  unfold Functions.of_spec64 Functions.signed_byte_p_int
  rw [exactValue]
  simp only [run_bind, run_assert, run_pure, show ((64 : Int) ≥b 0) = true from rfl, ite_true]
  have predicate :
      (!(decide (-(2 ^ 63 : Int) ≤ value) && decide (value < (2 ^ 63 : Int)))) =
        decide (¬PreparedWordGuards.Fits (2 ^ 63) value) := by
    rw [← Bool.decide_and, ← decide_not]
    rfl
  change EStateM.Result.ok (Functions.bool_to_bits
    (!(decide (-(2 ^ 63 : Int) ≤ value) && decide (value < (2 ^ 63 : Int))))) state = _
  exact congrArg (fun bit => EStateM.Result.ok (Functions.bool_to_bits bit) state) predicate

private theorem add_overflow_bit (state : State) (left right : Word) :
    (Functions.of_spec64 (Functions.bits_of_int (left.toInt + right.toInt) 65)).run state =
      .ok (Functions.bool_to_bits (left.saddOverflow right)) state := by
  obtain ⟨leftLow, leftHigh⟩ := PreparedWordGuards.word_fits left
  obtain ⟨rightLow, rightHigh⟩ := PreparedWordGuards.word_fits right
  have same : decide (¬PreparedWordGuards.Fits (2 ^ 63) (left.toInt + right.toInt)) =
      left.saddOverflow right := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact (SignedOverflow.saddOverflow_iff_not_fits left right).symm
  rw [overflow_bit state _ (by omega) (by omega), same]

private theorem sub_overflow_bit (state : State) (left right : Word) :
    (Functions.of_spec64 (Functions.bits_of_int (left.toInt - right.toInt) 65)).run state =
      .ok (Functions.bool_to_bits (left.ssubOverflow right)) state := by
  obtain ⟨leftLow, leftHigh⟩ := PreparedWordGuards.word_fits left
  obtain ⟨rightLow, rightHigh⟩ := PreparedWordGuards.word_fits right
  have same : decide (¬PreparedWordGuards.Fits (2 ^ 63) (left.toInt - right.toInt)) =
      left.ssubOverflow right := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact (SignedOverflow.ssubOverflow_iff_not_fits left right).symm
  rw [overflow_bit state _ (by omega) (by omega), same]

/-- The overflow field of RFLAGS reads back what was written into it. -/
theorem overflow_of_update (flags : BitVec 32) (bit : BitVec 1) :
    Functions._get_rflagsbits_of (Functions._update_rflagsbits_of flags bit) = bit := by
  apply BitVec.eq_of_getLsbD_eq
  intro index within
  have : index = 0 := by omega
  subst index
  simp [Functions._get_rflagsbits_of, Functions._update_rflagsbits_of,
    Sail.BitVec.extractLsb, BitVec.extractLsb, Sail.BitVec.updateSubrange,
    Sail.BitVec.updateSubrange']

/-- The defined flag writer keeps the computed overflow bit. -/
theorem merged_overflow (original user : BitVec 32) :
    Functions._get_rflagsbits_of (X86Flags.mergeFlags original user) =
      Functions._get_rflagsbits_of user :=
  overflow_of_update _ _

theorem add_overflow_flag (state : State) (left right : Word) (flags : BitVec 32) :
    ((fun value : Word × BitVec 32 × BitVec 32 => Functions._get_rflagsbits_of value.2.1) <$>
      Functions.gpr_add_spec_8 left right flags).run state =
        .ok (Functions.bool_to_bits (left.saddOverflow right)) state := by
  unfold Functions.gpr_add_spec_8 Functions.cf_spec64 Functions.pf_spec64
  unfold Functions.unsigned_byte_p_int Functions.logbitp_int
  simp only [map_eq_pure_bind, run_bind, run_pure, run_assert, add_overflow_bit,
    show ((0 : Int) ≥b 0) = true from rfl, show ((64 : Int) ≥b 0) = true from rfl, ite_true]
  exact congrArg (fun bit => EStateM.Result.ok bit state) (overflow_of_update _ _)

theorem sub_overflow_flag (state : State) (left right : Word) (flags : BitVec 32) :
    ((fun value : Word × BitVec 32 × BitVec 32 => Functions._get_rflagsbits_of value.2.1) <$>
      Functions.gpr_sub_spec_8 left right flags).run state =
        .ok (Functions.bool_to_bits (left.ssubOverflow right)) state := by
  unfold Functions.gpr_sub_spec_8 Functions.pf_spec64 Functions.logbitp_int
  simp only [map_eq_pure_bind, run_bind, run_pure, run_assert, sub_overflow_bit,
    show ((0 : Int) ≥b 0) = true from rfl, ite_true]
  exact congrArg (fun bit => EStateM.Result.ok bit state) (overflow_of_update _ _)

/-- The primitive the register instruction calls writes `overflows` into the overflow bit. -/
theorem overflow_flag (state : State) (operation : DefinedOperation) (left right : Word)
    (flags : BitVec 32) :
    ((fun value : Word × BitVec 32 × BitVec 32 => Functions._get_rflagsbits_of value.2.1) <$>
      Functions.gpr_arith_logic_spec 8 (operationNumber operation) left right flags).run state =
        .ok (Functions.bool_to_bits (overflows operation left right)) state := by
  cases operation
  · exact add_overflow_flag state left right flags
  · exact sub_overflow_flag state left right flags

local instance : MemoryPrimitives := X86Memory.ordinary

/-- The register instruction with its computed flags: the result and the
flags of the primitive are the ones installed. -/
theorem register64_of (operation : DefinedOperation)
    (state : State) (source destination : Fin 16) (left right : Word)
    (start next : BitVec 48) (prefixes : BitVec 52) (flags output : BitVec 32)
    (segment : Functions._get_prefixes_seg prefixes = (0#8))
    (addressSize : Functions._get_prefixes_adr prefixes = (0#8))
    (sourceKnown : lookup state source = some right)
    (destinationKnown : lookup state destination = some left)
    (flagsKnown : state.regs.get? .rflags = some flags)
    (quiet : state.regs.get? .log_register_writes = some false)
    (length : Functions.check_instruction_length start next (0#3) = none)
    (calculated : (Functions.gpr_arith_logic_spec 8 (operationNumber operation) left right flags).run
      state = .ok (result operation left right, output, 0#32) state) :
    (Functions.x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_g (operationNumber operation)
      .Mode_64bit start next prefixes (rex true source destination) (opcode operation)
      (modRM source destination) (0#8)).run state =
        .ok () (X86Move.putPointer
          (X86Flags.putFlags (put state destination (result operation left right))
            (X86Flags.mergeFlags flags output)) next) := by
  have byteOperand : ((0#1) == Sail.BitVec.truncate ((0x01#8) &&& opcode operation) 1) = false := by
    cases operation <;> decide
  have compare : ((operationNumber operation == 8) || (operationNumber operation == 7)) = false := by
    cases operation <;> decide
  have eightBits : Functions.bits_of_int 8 4 = (8#4) := rfl
  have zeroDelta : Sail.BitVec.zeroExtend (Functions.bits_of_int 0 3) 48 = (0#48) := rfl
  unfold Functions.x86_add_adc_sub_sbb_or_and_xor_cmp_test_e_g
  dsimp only
  rw [byteOperand, X86Move.operand_size64, run_bind, run_pure]
  dsimp only
  rw [eightBits, source_register, run_bind,
    X86Move.read_register64 state source _ right sourceKnown]
  dsimp only
  rw [register_mode, X86MovePrefix.segment64 prefixes _ _ segment addressSize, run_bind, run_pure]
  dsimp only
  rw [show Int.toNat (8 : Int) = 8 from rfl,
    run_bind, X86Arithmetic.operand_register64 state source destination left prefixes next
      destinationKnown]
  dsimp only
  rw [zeroDelta, run_bind, X86Move.add_pointer_zero]
  dsimp only
  rw [length]
  rw [ite_eq_right (by decide : ¬Functions.is_some (none : Option Int) = true)]
  rw [run_bind, readRegister_exact, flagsKnown]
  dsimp only
  rw [X86Move.widen_truncate, run_bind, calculated]
  dsimp only
  rw [compare]
  rw [ite_eq_right (by decide : ¬false = true)]
  rw [run_bind, X86MovePrefix.write_operand_register64 state source destination
    (result operation left right) prefixes quiet]
  dsimp only
  rw [run_bind, X86Flags.write_defined_flags _ flags output
    (by simpa only [put_flags] using flagsKnown)
    (by simpa only [diagnostic_put] using quiet)]
  change (Functions.write_iptr .Mode_64bit next).run _ = _
  apply X86Move.write_pointer64
  rw [X86Flags.putFlags_other _ _ .log_register_writes (by decide), diagnostic_put]
  exact quiet


/-- One fetched `ADD r/m64, r64` or `SUB r/m64, r64` with the flags its
primitive computes: the state after it, and the overflow bit of those flags. -/
theorem fetched_register64_defined (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    (operation : DefinedOperation) (state : State) (source destination : Fin 16)
    (window : X86LegacyFetch.Window state (opcode operation) true source destination)
    (left right : Word) (flags : BitVec 32)
    (sourceKnown : lookup state source = some right)
    (destinationKnown : lookup state destination = some left)
    (flagsKnown : state.regs.get? .rflags = some flags)
    (quiet : state.regs.get? .log_register_writes = some false) :
    letI : OtherOpcodeHandlers := X86Arithmetic.linkedHandlers other
    letI : VectorOpcodeHandlers := vector
    ∃ output, (Functions.x86_fetch_decode_execute ()).run state =
        .ok () (X86Move.putPointer
          (X86Flags.putFlags (put state destination (result operation left right))
            (X86Flags.mergeFlags flags output)) window.next) ∧
      Functions._get_rflagsbits_of output = Functions.bool_to_bits (overflows operation left right) := by
  let : OtherOpcodeHandlers := X86Arithmetic.linkedHandlers other
  let : VectorOpcodeHandlers := vector
  obtain ⟨output, calculated⟩ := X86Arithmetic.calculate_defined operation state left right flags
  have bit := overflow_flag state operation left right flags
  simp only [map_eq_pure_bind, run_bind, calculated, run_pure] at bit
  refine ⟨output, ?_, (EStateM.Result.ok.inj bit).1⟩
  rw [X86LegacyFetch.Window.dispatches (opcode operation) (X86Arithmetic.opcode_regular operation)
    true state source destination window]
  rw [X86Arithmetic.dispatch_linked other operation]
  apply register64_of operation state source destination left right window.address window.next
    (X86LegacyFetch.packet (opcode operation)) flags output
    (X86Arithmetic.packet_segment operation) (X86LegacyFetch.packet_address _) sourceKnown
    destinationKnown flagsKnown quiet
  · exact X86InstructionFetch.length_from_geometry _ _
      (by have := window.step2; have := window.step3; omega)
  · exact calculated

/-- One fetched `ADD r/m64, r64` or `SUB r/m64, r64`: the destination holds the
wrapped result and the overflow bit of RFLAGS holds `overflows`. -/
theorem fetched_overflow_flag (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    (operation : DefinedOperation) (state : State) (source destination : Fin 16)
    (window : X86LegacyFetch.Window state (opcode operation) true source destination)
    (left right : Word) (flags : BitVec 32)
    (sourceKnown : lookup state source = some right)
    (destinationKnown : lookup state destination = some left)
    (flagsKnown : state.regs.get? .rflags = some flags)
    (quiet : state.regs.get? .log_register_writes = some false) :
    letI : OtherOpcodeHandlers := X86Arithmetic.linkedHandlers other
    letI : VectorOpcodeHandlers := vector
    ∃ after nextFlags, (Functions.x86_fetch_decode_execute ()).run state = .ok () after ∧
      lookup after destination = some (result operation left right) ∧
      after.regs.get? .rflags = some nextFlags ∧
      Functions._get_rflagsbits_of nextFlags = Functions.bool_to_bits (overflows operation left right) ∧
      RegisterFrame {key destination, .rflags, .rip} state after := by
  let : OtherOpcodeHandlers := X86Arithmetic.linkedHandlers other
  let : VectorOpcodeHandlers := vector
  obtain ⟨output, run, outputBit⟩ := fetched_register64_defined other vector operation state source
    destination window left right flags sourceKnown destinationKnown flagsKnown quiet
  let after := X86Move.putPointer
    (X86Flags.putFlags (put state destination (result operation left right))
      (X86Flags.mergeFlags flags output)) window.next
  have frame : RegisterFrame {key destination, .rflags, .rip} state after :=
    (((put_frame state destination (result operation left right)).trans
      (flags_frame _ (X86Flags.mergeFlags flags output))).trans (pointer_frame _ _)).mono
        (by simp)
  have nextKnown : after.regs.get? .rflags = some (X86Flags.mergeFlags flags output) := by
    change (X86Move.putPointer (X86Flags.putFlags _ (X86Flags.mergeFlags flags output)) _).regs.get?
      .rflags = _
    rw [(pointer_frame _ _).registers .rflags (by decide)]
    simp [X86Flags.putFlags]
  refine ⟨after, X86Flags.mergeFlags flags output, run, ?_, nextKnown, ?_, frame⟩
  · dsimp only [after]
    rw [X86Move.lookup_putPointer, X86Flags.putFlags_gpr, lookup_put_same]
  · rw [merged_overflow, outputBit]

/-- `0F 80` (JO) tests the overflow bit of RFLAGS. -/
theorem overflow_condition (state : State) (flags : BitVec 32)
    (present : state.regs.get? .rflags = some flags) :
    (Functions.jcc_cmovcc_setcc_spec (0x80#8)).run state =
      .ok ((1#1) == Functions._get_rflagsbits_of flags) state := by
  have expression : Functions.jcc_cmovcc_setcc_spec (0x80#8) =
      (do let flags ← readReg .rflags; pure ((1#1) == Functions._get_rflagsbits_of flags) :
        SailM Bool) := rfl
  rw [expression, run_bind, readRegister_exact, present]
  rfl

theorem set_bit_sense (value : Bool) : ((1#1) == Functions.bool_to_bits value) = value := by
  cases value <;> rfl

/-- ADD or SUB followed by the JO condition decides exactly signed overflow of
the written result. -/
theorem then_overflow_condition (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    (operation : DefinedOperation) (state : State) (source destination : Fin 16)
    (window : X86LegacyFetch.Window state (opcode operation) true source destination)
    (left right : Word) (flags : BitVec 32)
    (sourceKnown : lookup state source = some right)
    (destinationKnown : lookup state destination = some left)
    (flagsKnown : state.regs.get? .rflags = some flags)
    (quiet : state.regs.get? .log_register_writes = some false) :
    letI : OtherOpcodeHandlers := X86Arithmetic.linkedHandlers other
    letI : VectorOpcodeHandlers := vector
    ∃ after, (do Functions.x86_fetch_decode_execute (); Functions.jcc_cmovcc_setcc_spec (0x80#8)).run
        state = .ok (overflows operation left right) after ∧
      lookup after destination = some (result operation left right) ∧
      RegisterFrame {key destination, .rflags, .rip} state after := by
  let : OtherOpcodeHandlers := X86Arithmetic.linkedHandlers other
  let : VectorOpcodeHandlers := vector
  obtain ⟨after, nextFlags, executed, written, nextKnown, bit, frame⟩ :=
    fetched_overflow_flag other vector operation state source destination window left right flags
      sourceKnown destinationKnown flagsKnown quiet
  refine ⟨after, ?_, written, frame⟩
  simp only [run_bind, executed]
  rw [overflow_condition after nextFlags nextKnown, bit, set_bit_sense]

/-- The sum case: `ADD; JO` takes the overflow edge exactly on `saddOverflow`. -/
theorem add_then_overflow (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    (state : State) (source destination : Fin 16)
    (window : X86LegacyFetch.Window state (opcode .add) true source destination)
    (left right : Word) (flags : BitVec 32)
    (sourceKnown : lookup state source = some right)
    (destinationKnown : lookup state destination = some left)
    (flagsKnown : state.regs.get? .rflags = some flags)
    (quiet : state.regs.get? .log_register_writes = some false) :
    letI : OtherOpcodeHandlers := X86Arithmetic.linkedHandlers other
    letI : VectorOpcodeHandlers := vector
    ∃ after, (do Functions.x86_fetch_decode_execute (); Functions.jcc_cmovcc_setcc_spec (0x80#8)).run
        state = .ok (left.saddOverflow right) after ∧
      lookup after destination = some (left + right) :=
  let ⟨after, decided, written, _⟩ := then_overflow_condition other vector .add state source
    destination window left right flags sourceKnown destinationKnown flagsKnown quiet
  ⟨after, decided, written⟩

/-- The difference case: `SUB; JO` takes the overflow edge exactly on `ssubOverflow`. -/
theorem sub_then_overflow (other : OtherOpcodeHandlers) (vector : VectorOpcodeHandlers)
    (state : State) (source destination : Fin 16)
    (window : X86LegacyFetch.Window state (opcode .sub) true source destination)
    (left right : Word) (flags : BitVec 32)
    (sourceKnown : lookup state source = some right)
    (destinationKnown : lookup state destination = some left)
    (flagsKnown : state.regs.get? .rflags = some flags)
    (quiet : state.regs.get? .log_register_writes = some false) :
    letI : OtherOpcodeHandlers := X86Arithmetic.linkedHandlers other
    letI : VectorOpcodeHandlers := vector
    ∃ after, (do Functions.x86_fetch_decode_execute (); Functions.jcc_cmovcc_setcc_spec (0x80#8)).run
        state = .ok (left.ssubOverflow right) after ∧
      lookup after destination = some (left - right) :=
  let ⟨after, decided, written, _⟩ := then_overflow_condition other vector .sub state source
    destination window left right flags sourceKnown destinationKnown flagsKnown quiet
  ⟨after, decided, written⟩

namespace Controls

def empty : State := ⟨∅, (), ∅, (), 0, #[]⟩

/-- RFLAGS with only the overflow bit (bit 11) set, and with every other bit set. -/
def overflowOnly : BitVec 32 := 0x800#32
def allButOverflow : BitVec 32 := 0xfffff7ff#32

def withFlags (flags : BitVec 32) : State := { empty with regs := empty.regs.insert .rflags flags }

theorem jo_reads_overflow_bit :
    (Functions.jcc_cmovcc_setcc_spec (0x80#8)).run (withFlags overflowOnly) =
        .ok true (withFlags overflowOnly) ∧
      (Functions.jcc_cmovcc_setcc_spec (0x80#8)).run (withFlags allButOverflow) =
        .ok false (withFlags allButOverflow) := by
  constructor
  · rw [overflow_condition _ overflowOnly (by simp [withFlags])]
    rfl
  · rw [overflow_condition _ allButOverflow (by simp [withFlags])]
    rfl

/-- A wrong condition byte refuses the overflow answer: on flags with only the
overflow bit set, JB (`0F 82`, carry) is not taken while JO is. -/
theorem below_condition_is_not_overflow :
    (Functions.jcc_cmovcc_setcc_spec (0x82#8)).run (withFlags overflowOnly) =
      .ok false (withFlags overflowOnly) := by
  change (Functions.jcc_cmovcc_setcc_spec (X86BranchCondition.opcode .below)).run _ = _
  rw [X86BranchCondition.executes .below _ overflowOnly (by simp [withFlags])]
  rfl

theorem maximum_sum_sets_overflow :
    ((fun value : Word × BitVec 32 × BitVec 32 => Functions._get_rflagsbits_of value.2.1) <$>
      Functions.gpr_add_spec_8 (0x7fffffffffffffff#64) 1 0).run empty = .ok (1#1) empty := by
  rw [add_overflow_flag, show (0x7fffffffffffffff#64 : Word).saddOverflow 1 = true by decide]
  rfl

/-- `-1 + 1` wraps as an unsigned sum; its overflow bit is clear. -/
theorem unsigned_wrap_clears_overflow :
    ((fun value : Word × BitVec 32 × BitVec 32 => Functions._get_rflagsbits_of value.2.1) <$>
      Functions.gpr_add_spec_8 (0xffffffffffffffff#64) 1 0).run empty = .ok (0#1) empty := by
  rw [add_overflow_flag, show (0xffffffffffffffff#64 : Word).saddOverflow 1 = false by decide]
  rfl

theorem minimum_difference_sets_overflow :
    ((fun value : Word × BitVec 32 × BitVec 32 => Functions._get_rflagsbits_of value.2.1) <$>
      Functions.gpr_sub_spec_8 (0x8000000000000000#64) 1 0).run empty = .ok (1#1) empty := by
  rw [sub_overflow_flag, show (0x8000000000000000#64 : Word).ssubOverflow 1 = true by decide]
  rfl

end Controls

end Mettapedia.Machines.TIsa.X86SignedOverflow
