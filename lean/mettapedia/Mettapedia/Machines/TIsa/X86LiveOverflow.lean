module

public import Mettapedia.Machines.TIsa.CheckedRealizations
public import Mettapedia.Machines.TIsa.X86PlacedRegisterMove

/-!
# Using an overflow bit across a register move

The interface between checked arithmetic and its consumer is the
computed word and the OF bit. The bit need not be materialized as
a Boolean register. A frame disjoint from RFLAGS preserves it.
The three-instruction instance copies the computed result to a second
register before the branch. Both values and the branch destination
are proved on the fetched instruction bytes.

Intel 64 and IA-32 Architectures Software Developer's Manual, volume 2,
entries ADD, SUB, MOV and Jcc.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Machines.TIsa.X86LiveOverflow

open _root_.X86Registers X86RegisterRefinement X86Execution
open X86PlacedInstruction (At)
open X86PlacedScalar (Code registerCode handlers)
open X86Arithmetic (opcode)
open CheckedRealizations (toX86 toX86_result toX86_overflows)
open SourceSyntax (Checked)
local instance : MemoryPrimitives := X86Memory.ordinary

variable {image : NativeImage.View} {base : BitVec 48} {start last : ℕ}
    {s t : State}

/-- A pending branch only needs one bit to survive the intervening
code. This sufficient condition follows from a register write set. -/
theorem kept {writes : Finset Register} (first : At image s base start)
    (second : At image t base last) (frame : RegisterFrame writes s t)
    (unchanged : Register.rflags ∉ writes) :
    Functions._get_rflagsbits_of second.flags = Functions._get_rflagsbits_of first.flags := by
  have same := (frame.registers _ unchanged).trans first.knownFlags
  exact congrArg _ (Option.some.inj (second.knownFlags.symm.trans same))

theorem consume (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) (point : At image s base start) (taken : Bool)
    (flag : Functions._get_rflagsbits_of point.flags = Functions.bool_to_bits taken)
    (inside : start + 6 ≤ image.size) {target : ℕ} (targetInside : target ≤ image.size)
    (disp : BitVec 32) (relative : (target : Int) = start + 6 + disp.toInt)
    (bytes : Code image start (X86OverflowBranch.code disp)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 1).run s = .ok () after ∧
      RegisterFrame {.rip} s after ∧
      Nonempty (At image after base (if taken then target else start + 6)) := by
  obtain ⟨after,ran,frame,⟨arrived⟩⟩ :=
    X86OverflowBranch.placed other extra vector point inside targetInside disp relative bytes
  rw [flag, X86SignedOverflow.set_bit_sense] at arrived
  exact ⟨after,ran,frame,⟨arrived⟩⟩

/-- Either checked operation, with any legal source and destination,
including a copy to the original source or a self-copy. -/
theorem arithmetic_move_branch (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) (point : At image s base start)
    (op : Checked) (src dst copy : Fin 16) (x y : Word)
    (left : lookup s dst = some x) (right : lookup s src = some y)
    (arith : Code image start (registerCode (opcode (toX86 op)) src dst))
    (move : Code image (start+3) (registerCode 0x89 dst copy))
    (inside : start + 12 ≤ image.size) {target : ℕ} (targetInside : target ≤ image.size)
    (disp : BitVec 32) (relative : (target : Int) = start + 12 + disp.toInt)
    (jump : Code image (start+6) (X86OverflowBranch.code disp)) :
    letI : OtherOpcodeHandlers := handlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (X86FuelPrefix.fetches 3).run s = .ok () after ∧
      RegisterFrame (X86PlacedArithmetic.writes dst ∪ {key copy,.rip}) s after ∧
      lookup after dst = some (op.evaluate x y) ∧
      lookup after copy = some (op.evaluate x y) ∧
      Nonempty (At image after base (if op.overflows x y then target else start + 12)) := by
  let h := handlers other extra
  obtain ⟨u,first,wrote,sum,middle,ofBit⟩ :=
    X86OverflowBranch.placed_arithmetic h vector point (by omega) (toX86 op) src dst x y right left arith
  rw [toX86_result] at sum
  rw [toX86_overflows] at ofBit
  obtain ⟨v,second,moved,stored,⟨endMove⟩⟩ :=
    X86PlacedRegisterMove.executes h vector middle (by omega) dst copy _ sum move
  have safe : Register.rflags ∉ ({key copy,.rip} : Finset Register) :=
    (by decide : ∀ r : Fin 16, Register.rflags ∉ ({key r,.rip} : Finset Register)) copy
  have bit := (kept middle endMove moved safe).trans ofBit
  obtain ⟨after,third,branched,arrived⟩ :=
    consume other extra vector endMove (op.overflows x y) bit inside targetInside disp relative jump
  have noIP (r : Fin 16) : key r ∉ ({Register.rip} : Finset Register) :=
    (by decide : ∀ r : Fin 16, key r ∉ ({Register.rip} : Finset Register)) r
  have original : lookup v dst = some (op.evaluate x y) := by
    by_cases same : dst = copy
    · exact same.symm ▸ stored
    · apply (moved.lookup dst _).trans sum
      intro clash
      rcases Finset.mem_insert.mp clash with eq | ip
      · exact same (key_injective eq)
      · exact noIP dst ip
  have prior := @X86FuelPrefix.fetches_then h vector 1 1 s u v first second
  refine ⟨after,@X86FuelPrefix.fetches_then h vector 2 1 s v after prior third,
    ((wrote.trans moved).trans branched).mono ?_,
    (branched.lookup dst (noIP dst)).trans original,
    (branched.lookup copy (noIP copy)).trans stored,arrived⟩
  intro r hr
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hr ⊢
  tauto

end Mettapedia.Machines.TIsa.X86LiveOverflow
