module

public import Mettapedia.Machines.TIsa.X86OverflowBranch
public import Mettapedia.Machines.TIsa.RV64CheckedArithmetic
public import Mettapedia.Machines.TIsa.SignedOverflowGuard

/-!
# One meaning, many realizations: checked signed arithmetic

A checked signed sum or difference has one meaning, the t-ISA instruction
`checked op d a b`: it writes the wrapped result, or ends the run with the
`overflow` status exactly when the integer result leaves `[-2^63, 2^63)`
(`SignedOverflowGuard.checked_flow`). Its realizations differ by target:

* the base core, without the checked instruction: six statements whose run
  agrees with the checked instruction at the host boundary
  (`SignedOverflowGuard.guardedSum_matches_checked`);
* x86-64: `ADD` or `SUB`, then `JO`, two instructions of the Sail-derived model;
* RV64I: `add; slti; slt; bne` or `sub; slti; slt; bne`, four instructions,
  because RV64I has no flags register.

A realization of a checked operation on a target machine
(`BranchRealization`) runs a fixed number of the target's instructions from
every state where its block is placed with the operands in its source
registers; for every pair of operands it writes the wrapped result and
continues at the exceptional edge exactly on overflow, and at the end of the
block otherwise. The count is fixed (the realization is bounded) and the
statement covers every pair of operands (it is total). The result readout is
functional and the two edges are distinct, so neither can be satisfied
vacuously by the readout.

The admission criterion of the core: an operation belongs to the core only if
every target has a total, bounded realization of it. Both modeled targets have
one for both checked operations (`checked_core_admissible`), and the base core
realizes their meaning at the host boundary (`checked_derived`). They are
therefore core operations, definable from the base core and kept as
instructions so that each target can choose its own realization.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Machines.TIsa.CheckedRealizations

open _root_.X86Registers X86RegisterRefinement X86Execution
open X86PlacedInstruction (At)
open X86PlacedScalar (Code registerCode handlers)
open X86Arithmetic (DefinedOperation opcode result)
open SourceSyntax (Checked Reg Stmt)
local instance : MemoryPrimitives := X86Memory.ordinary

/-! ## Realizations on a target machine -/

/-- A target machine: its states and the run of a number of its instructions;
`none` when the machine stops before completing them. -/
structure Target where
  Machine : Type
  steps : ℕ → Machine → Option Machine

/-- A total, bounded realization of a checked operation on a target. -/
structure BranchRealization (target : Target) (operation : Checked) where
  /-- The number of target instructions the block runs. -/
  count : ℕ
  /-- The block is placed at the control point, with the left and right operands in its sources. -/
  Ready : target.Machine → Word → Word → Prop
  /-- The result register holds a word. -/
  Result : target.Machine → Word → Prop
  /-- Control is at the exceptional edge (`true`) or at the end of the block (`false`). -/
  At : Bool → target.Machine → Prop
  result_unique : ∀ machine first second, Result machine first → Result machine second → first = second
  edges_apart : ∀ machine, At true machine → At false machine → False
  realizes : ∀ machine left right, Ready machine left right →
    ∃ after, target.steps count machine = some after ∧
      Result after (operation.evaluate left right) ∧ At (operation.overflows left right) after

/-! ## RV64I -/

/-- RV64I with a fixed program of decoded instructions. -/
def rv64 (program : RV64Checked.Program) : Target := ⟨RV64Checked.Hart, RV64Checked.run program⟩

/-- The RV64I realization of a checked operation placed at `start`. Its taken
edge is the branch's own address plus the offset; the offset `4` would make
both edges the next instruction, so it is excluded. -/
def rv64Realization (operation : Checked) (program : RV64Checked.Program) (start : Word)
    (r a b t u : RV64Checked.XReg) (offset : BitVec 13) (apart : RV64Checked.Apart r a b t u)
    (placed : RV64Checked.Placed program start (RV64Checked.block operation r a b t u offset))
    (distinct : offset.signExtend 64 ≠ 4) :
    BranchRealization (rv64 program) operation where
  count := 4
  Ready hart left right :=
    hart.pc = start ∧ RV64Checked.Aligned start ∧ RV64Checked.Encodable offset ∧
      hart.read a = left ∧ hart.read b = right
  Result hart value := hart.read r = value
  At edge hart := hart.pc = if edge then start + 12 + offset.signExtend 64 else start + 16
  result_unique := by
    intro hart first second one two
    exact one.symm.trans two
  edges_apart := by
    intro hart taken next
    simp only [ite_true, Bool.false_eq_true, ite_false] at taken next
    apply distinct
    have same := taken.symm.trans next
    have shifted : start + 12 + offset.signExtend 64 = start + 12 + 4 := by
      rw [same, BitVec.add_assoc]
      rfl
    exact (BitVec.add_right_inj _).mp shifted
  realizes := by
    rintro hart left right ⟨atStart, _, _, leftRead, rightRead⟩
    subst atStart
    obtain ⟨after, ran, written, control⟩ :=
      RV64Checked.checked_block operation program hart r a b t u offset apart placed
    refine ⟨after, ran, ?_, ?_⟩
    · rw [written, leftRead, rightRead]
    · rw [control, leftRead, rightRead]

/-- **A realization under a fact.** When the second operand is known to be
nonnegative, two RV64I instructions realize the checked sum: the fact is part
of readiness, so the realization covers exactly the operand pairs it allows. -/
def rv64NonnegativeRealization (program : RV64Checked.Program) (start : Word)
    (r a b : RV64Checked.XReg) (offset : BitVec 13) (real : r ≠ 0) (apart : r ≠ a)
    (placed : RV64Checked.Placed program start (RV64Checked.nonnegativeBlock r a b offset))
    (distinct : offset.signExtend 64 ≠ 4) :
    BranchRealization (rv64 program) .sadd where
  count := 2
  Ready hart left right :=
    hart.pc = start ∧ RV64Checked.Aligned start ∧ RV64Checked.Encodable offset ∧
      hart.read a = left ∧ hart.read b = right ∧ right.slt 0#64 = false
  Result hart value := hart.read r = value
  At edge hart := hart.pc = if edge then start + 4 + offset.signExtend 64 else start + 8
  result_unique := by
    intro hart first second one two
    exact one.symm.trans two
  edges_apart := by
    intro hart taken next
    simp only [ite_true, Bool.false_eq_true, ite_false] at taken next
    apply distinct
    have same := taken.symm.trans next
    have shifted : start + 4 + offset.signExtend 64 = start + 4 + 4 := by
      rw [same, BitVec.add_assoc]
      rfl
    exact (BitVec.add_right_inj _).mp shifted
  realizes := by
    rintro hart left right ⟨atStart, _, _, leftRead, rightRead, nonnegative⟩
    subst atStart
    rw [← rightRead] at nonnegative
    obtain ⟨after, ran, written, control⟩ :=
      RV64Checked.nonnegative_block program hart r a b offset real apart placed nonnegative
    refine ⟨after, ran, ?_, ?_⟩
    · rw [written, leftRead, rightRead]
      rfl
    · rw [control, leftRead, rightRead]
      rfl

/-! ## x86-64 -/

/-- The x86 checked operation of a t-ISA checked operation. -/
def toX86 : Checked → DefinedOperation
  | .sadd => .add
  | .ssub => .sub

theorem toX86_overflows (operation : Checked) (left right : Word) :
    X86SignedOverflow.overflows (toX86 operation) left right = operation.overflows left right := by
  cases operation <;> rfl

theorem toX86_result (operation : Checked) (left right : Word) :
    result (toX86 operation) left right = operation.evaluate left right := by
  cases operation <;> rfl

/-- The Sail-derived x86-64 model with its unmodeled opcode handlers supplied. -/
noncomputable def x86 (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) : Target where
  Machine := State
  steps count state :=
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    match (X86FuelPrefix.fetches count).run state with
    | .ok () after => some after
    | .error _ _ => none

private theorem at_unique {image : NativeImage.View} {state : State} {base : BitVec 48}
    {first second : Nat} (one : At image state base first) (two : At image state base second)
    (firstInside : first ≤ image.size) (secondInside : second ≤ image.size) : first = second := by
  have same := one.rip.symm.trans two.rip
  have words := congrArg BitVec.toInt (Option.some.inj same)
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide),
    one.location first firstInside, one.location second secondInside] at words
  omega

/-- The x86-64 realization: a placed register `ADD` or `SUB` at `offset`, then
`JO` to `target`. The destination register holds the left operand (x86
arithmetic is two-address) and the source register the right one. -/
noncomputable def x86Realization (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) (operation : Checked) (image : NativeImage.View)
    (base : BitVec 48) (offset target : Nat) (source destination : Fin 16)
    (displacement : BitVec 32) (inside : offset + 9 ≤ image.size) (targetInside : target ≤ image.size)
    (relative : (target : Int) = offset + 9 + displacement.toInt) (distinct : target ≠ offset + 9) :
    BranchRealization (x86 other extra vector) operation where
  count := 2
  Ready state left right :=
    Nonempty (At image state base offset) ∧ lookup state source = some right ∧
      lookup state destination = some left ∧
      Code image offset (registerCode (opcode (toX86 operation)) source destination) ∧
      Code image (offset + 3) (X86OverflowBranch.code displacement)
  Result state value := lookup state destination = some value
  At edge state := Nonempty (At image state base (if edge then target else offset + 9))
  result_unique := by
    intro state first second one two
    exact Option.some.inj (one.symm.trans two)
  edges_apart := by
    rintro state ⟨taken⟩ ⟨next⟩
    simp only [ite_true, Bool.false_eq_true, ite_false] at taken next
    exact distinct (at_unique taken next targetInside inside)
  realizes := by
    rintro state left right ⟨⟨point⟩, sourceRead, destinationRead, arithmetic, jump⟩
    obtain ⟨after, ran, _, written, arrived⟩ :=
      X86OverflowBranch.arithmetic_then_jump other extra vector point (toX86 operation) source
        destination left right sourceRead destinationRead arithmetic inside targetInside displacement
        relative jump
    refine ⟨after, ?_, ?_, ?_⟩
    · change (letI : OtherOpcodeHandlers := handlers other extra
        letI : VectorOpcodeHandlers := vector
        match (X86FuelPrefix.fetches 2).run state with
        | .ok () after => some after
        | .error _ _ => none) = some after
      simp only [ran]
    · rw [written, toX86_result]
    · rw [← toX86_overflows]
      exact arrived

/-! ## The admission criterion -/

/-- The core admission criterion for a checked operation over the modeled
targets: every placement on x86-64 and on RV64I has a total, bounded
realization. -/
def CoreAdmissible (operation : Checked) : Prop :=
  (∀ (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
      (image : NativeImage.View) (base : BitVec 48) (offset target : Nat) (source destination : Fin 16)
      (displacement : BitVec 32), offset + 9 ≤ image.size → target ≤ image.size →
      (target : Int) = offset + 9 + displacement.toInt → target ≠ offset + 9 →
      ∃ realization : BranchRealization (x86 other extra vector) operation, realization.count = 2 ∧
        ∀ state left right, realization.Ready state left right ↔
          Nonempty (At image state base offset) ∧ lookup state source = some right ∧
            lookup state destination = some left ∧
            Code image offset (registerCode (opcode (toX86 operation)) source destination) ∧
            Code image (offset + 3) (X86OverflowBranch.code displacement)) ∧
  (∀ (program : RV64Checked.Program) (start : Word) (r a b t u : RV64Checked.XReg)
      (offset : BitVec 13), RV64Checked.Apart r a b t u →
      RV64Checked.Placed program start (RV64Checked.block operation r a b t u offset) →
      offset.signExtend 64 ≠ 4 →
      ∃ realization : BranchRealization (rv64 program) operation, realization.count = 4 ∧
        ∀ hart left right, realization.Ready hart left right ↔
          hart.pc = start ∧ RV64Checked.Aligned start ∧ RV64Checked.Encodable offset ∧
            hart.read a = left ∧ hart.read b = right)

/-- **Both checked operations meet the core admission criterion**: two x86-64
instructions and four RV64I instructions realize each of them, for every pair
of operands. -/
theorem checked_core_admissible (operation : Checked) : CoreAdmissible operation := by
  refine ⟨?_, ?_⟩
  · intro other extra vector image base offset target source destination displacement inside
      targetInside relative distinct
    exact ⟨x86Realization other extra vector operation image base offset target source destination
      displacement inside targetInside relative distinct, rfl, fun _ _ _ => Iff.rfl⟩
  · intro program start r a b t u offset apart placed distinct
    exact ⟨rv64Realization operation program start r a b t u offset apart placed distinct, rfl,
      fun _ _ _ => Iff.rfl⟩

/-- **The base core derives the checked operations at the host boundary**: the
six-statement guards and the checked instructions agree for every continuation
that reads none of the guard's temporaries. -/
theorem checked_derived (state : WordExecution.State) {d a b t u f : Reg} (code : Word)
    (decline rest : Stmt)
    (declined : ∀ state, SignedOverflowGuard.declines code (WordExecution.execute state decline) = true)
    (live : Finset Reg)
    (dead : t ∉ WordLiveness.liveBefore rest live ∧ u ∉ WordLiveness.liveBefore rest live ∧
      f ∉ WordLiveness.liveBefore rest live) :
    (SignedOverflowGuard.SumRegisters d a b t u f →
      SignedOverflowGuard.HostAgrees code live
        (WordExecution.execute state (.seq (SignedOverflowGuard.guardedSum d a b t u f decline) rest))
        (WordExecution.execute state (.seq (.instruction (.checked .sadd d a b)) rest))) ∧
    (SignedOverflowGuard.DifferenceRegisters d a b t u f →
      SignedOverflowGuard.HostAgrees code live
        (WordExecution.execute state
          (.seq (SignedOverflowGuard.guardedDifference d a b t u f decline) rest))
        (WordExecution.execute state (.seq (.instruction (.checked .ssub d a b)) rest))) :=
  ⟨fun apart => SignedOverflowGuard.guardedSum_matches_checked state apart code decline rest declined
      live dead,
    fun apart => SignedOverflowGuard.guardedDifference_matches_checked state apart code decline rest
      declined live dead⟩

/-- **One meaning, three realizations.** For a checked operation and operands
`left`, `right`: the t-ISA instruction ends with `overflow` exactly when
`operation.overflows left right` and otherwise writes
`operation.evaluate left right`; every placed RV64I block and every placed
x86-64 block writes the same word and takes its exceptional edge on exactly the
same condition. -/
theorem one_meaning (operation : Checked) (state : WordExecution.State) (d a b : Reg) :
    WordExecution.execute state (.instruction (.checked operation d a b)) =
      (if operation.overflows (state.registers a) (state.registers b)
        then WordExecution.fail .overflow state
        else .continuing (state.write d (operation.evaluate (state.registers a) (state.registers b)))) ∧
    (∀ (program : RV64Checked.Program) (hart : RV64Checked.Hart) (r x y p q : RV64Checked.XReg)
        (offset : BitVec 13), RV64Checked.Apart r x y p q →
        RV64Checked.Placed program hart.pc (RV64Checked.block operation r x y p q offset) →
        hart.read x = state.registers a → hart.read y = state.registers b →
        ∃ after, RV64Checked.run program 4 hart = some after ∧
          after.read r = operation.evaluate (state.registers a) (state.registers b) ∧
          after.pc = if operation.overflows (state.registers a) (state.registers b)
            then hart.pc + 12 + offset.signExtend 64 else hart.pc + 16) ∧
    (∀ (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
        (image : NativeImage.View) (machine : State) (base : BitVec 48) (offset target : Nat)
        (source destination : Fin 16) (displacement : BitVec 32),
        At image machine base offset → lookup machine source = some (state.registers b) →
        lookup machine destination = some (state.registers a) →
        Code image offset (registerCode (opcode (toX86 operation)) source destination) →
        offset + 9 ≤ image.size → target ≤ image.size →
        (target : Int) = offset + 9 + displacement.toInt →
        Code image (offset + 3) (X86OverflowBranch.code displacement) →
        ∃ after, (x86 other extra vector).steps 2 machine = some after ∧
          lookup after destination = some (operation.evaluate (state.registers a) (state.registers b)) ∧
          Nonempty (At image after base (if operation.overflows (state.registers a) (state.registers b)
            then target else offset + 9))) := by
  refine ⟨SignedOverflowGuard.checked_flow state operation d a b, ?_, ?_⟩
  · intro program hart r x y p q offset apart placed leftRead rightRead
    obtain ⟨after, ran, written, control⟩ :=
      RV64Checked.checked_block operation program hart r x y p q offset apart placed
    exact ⟨after, ran, by rw [written, leftRead, rightRead], by rw [control, leftRead, rightRead]⟩
  · intro other extra vector image machine base offset target source destination displacement point
      sourceRead destinationRead arithmetic inside targetInside relative jump
    obtain ⟨after, ran, _, written, arrived⟩ :=
      X86OverflowBranch.arithmetic_then_jump other extra vector point (toX86 operation) source
        destination _ _ sourceRead destinationRead arithmetic inside targetInside displacement relative
        jump
    refine ⟨after, ?_, by rw [written, toX86_result], by rw [← toX86_overflows]; exact arrived⟩
    change (letI : OtherOpcodeHandlers := handlers other extra
      letI : VectorOpcodeHandlers := vector
      match (X86FuelPrefix.fetches 2).run machine with
      | .ok () after => some after
      | .error _ _ => none) = some after
    simp only [ran]

/-- **Every operand pair has a legal RV64I placement.** The blocks at `0x1000`
with sources `x10` and `x11` (distinct, neither `x0`), result `x5`, flags `x6`
and `x7`, and an encodable branch offset of 64 are ready for every pair of
operands, so the realizations' premises are satisfiable. -/
theorem rv64_ready_witness (operation : Checked) (left right : Word) :
    ∃ (program : RV64Checked.Program) (realization : BranchRealization (rv64 program) operation)
      (hart : RV64Checked.Hart), realization.count = 4 ∧ realization.Ready hart left right := by
  have reads : (RV64Checked.Controls.operands left right).read 10 = left ∧
      (RV64Checked.Controls.operands left right).read 11 = right := by
    simp [RV64Checked.Hart.read, RV64Checked.Controls.operands]
  cases operation with
  | sadd =>
    exact ⟨RV64Checked.Controls.sumProgram,
      rv64Realization .sadd _ 0x1000 5 10 11 6 7 64#13 RV64Checked.Controls.sum_registers
        RV64Checked.Controls.sum_placed (by decide),
      RV64Checked.Controls.operands left right, rfl, rfl, by decide, by decide, reads.1, reads.2⟩
  | ssub =>
    exact ⟨RV64Checked.Controls.differenceProgram,
      rv64Realization .ssub _ 0x1000 5 10 11 6 7 64#13 RV64Checked.Controls.sum_registers
        RV64Checked.Controls.difference_placed (by decide),
      RV64Checked.Controls.operands left right, rfl, rfl, by decide, by decide, reads.1, reads.2⟩

/-- **The x86 overflow edge publishes no wrapped result.** `ADD` or `SUB` writes
the wrapped result into its destination register before `JO`; at either edge
memory is unchanged, and only the destination register, the flags and the
instruction pointer differ. The run's published bytes, including the frame's
receipt word, are the input's, as on the t-ISA overflow exit, which returns its
input state (`SignedOverflowGuard.checked_overflow_exact`). -/
theorem x86_edge_keeps_memory (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) (operation : Checked) {image : NativeImage.View}
    {machine : State} {base : BitVec 48} {offset target : Nat} (point : At image machine base offset)
    (source destination : Fin 16) (left right : Word)
    (sourceRead : lookup machine source = some right)
    (destinationRead : lookup machine destination = some left)
    (arithmetic : Code image offset (registerCode (opcode (toX86 operation)) source destination))
    (inside : offset + 9 ≤ image.size) (targetInside : target ≤ image.size)
    (displacement : BitVec 32) (relative : (target : Int) = offset + 9 + displacement.toInt)
    (jump : Code image (offset + 3) (X86OverflowBranch.code displacement)) :
    ∃ after, (x86 other extra vector).steps 2 machine = some after ∧ after.mem = machine.mem ∧
      RegisterFrame (X86PlacedArithmetic.writes destination) machine after ∧
      Nonempty (At image after base (if operation.overflows left right then target else offset + 9)) := by
  obtain ⟨after, ran, frame, _, arrived⟩ :=
    X86OverflowBranch.arithmetic_then_jump other extra vector point (toX86 operation) source
      destination left right sourceRead destinationRead arithmetic inside targetInside displacement
      relative jump
  refine ⟨after, ?_, frame.memory, frame, by rw [← toX86_overflows]; exact arrived⟩
  change (letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    match (X86FuelPrefix.fetches 2).run machine with
    | .ok () after => some after
    | .error _ _ => none) = some after
  simp only [ran]

end Mettapedia.Machines.TIsa.CheckedRealizations
