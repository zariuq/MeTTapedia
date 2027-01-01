module

public import Mettapedia.Machines.TIsa.Realization.Targets

/-!
# Checked arithmetic has placed generators on both targets

Represented operand pairs are determined by the source registers.
Each target supplies its own step semantics. The two-instruction RV64I
realization needs a nonnegative right operand. The full four-instruction
block has no such restriction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Realization

open CheckedRealizations (Target BranchRealization rv64 x86)
open SourceSyntax (Checked)

namespace CheckedPlacement

open _root_.X86Registers X86RegisterRefinement X86Execution
open X86PlacedInstruction (At)
open X86PlacedScalar (Code registerCode)
open X86Arithmetic (opcode)
open CheckedRealizations (toX86 x86Realization rv64Realization rv64NonnegativeRealization)

theorem intel (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers)
    (vector : VectorOpcodeHandlers) (op : Checked) (img : NativeImage.View)
    (base : BitVec 48) (pc dst : ℕ) (r l : Fin 16) (jump : BitVec 32)
    (space : pc+9 ≤ img.size) (ends : dst ≤ img.size)
    (disp : (dst : Int) = pc + 9 + jump.toInt) (apart : dst ≠ pc + 9)
    {s : State} (placed : At img s base pc) {x y : Word}
    (left : lookup s l = some x) (right : lookup s r = some y)
    (arithmetic : Code img pc (registerCode (opcode (toX86 op)) r l))
    (branch : Code img (pc+3) (X86OverflowBranch.code jump)) :
    Usable (x86Realization other extra vector op img base pc dst r l jump space ends disp apart) := by
  refine ⟨⟨s,x,y,⟨placed⟩,right,left,arithmetic,branch⟩,?_⟩
  rintro t a b c d ⟨_,rb,la,_⟩ ⟨_,rd,lc,_⟩
  exact ⟨Option.some.inj (la.symm.trans lc),Option.some.inj (rb.symm.trans rd)⟩

theorem riscv (op : Checked) (program : RV64Checked.Program) (pc : Word)
    (r a b t u : RV64Checked.XReg) (off : BitVec 13) (apart : RV64Checked.Apart r a b t u)
    (placed : RV64Checked.Placed program pc (RV64Checked.block op r a b t u off))
    (distinct : off.signExtend 64 ≠ 4)
    (align : RV64Checked.Aligned pc) (legal : RV64Checked.Encodable off) :
    Usable (rv64Realization op program pc r a b t u off apart placed distinct) := by
  refine ⟨⟨⟨fun _ => 0,pc⟩,0,0,rfl,align,legal,?_,?_⟩,?_⟩
  · simp [RV64Checked.Hart.read]
  · simp [RV64Checked.Hart.read]
  · rintro h x y v w ⟨_,_,_,x₁,y₁⟩ ⟨_,_,_,x₂,y₂⟩
    exact ⟨x₁.symm.trans x₂,y₁.symm.trans y₂⟩

theorem nonnegative (program : RV64Checked.Program) (pc : Word)
    (r a b : RV64Checked.XReg) (off : BitVec 13) (real : r ≠ 0) (apart : r ≠ a)
    (placed : RV64Checked.Placed program pc (RV64Checked.nonnegativeBlock r a b off))
    (distinct : off.signExtend 64 ≠ 4)
    (align : RV64Checked.Aligned pc) (legal : RV64Checked.Encodable off) :
    Usable (rv64NonnegativeRealization program pc r a b off real apart placed distinct) := by
  refine ⟨⟨⟨fun _ => 0,pc⟩,0,0,rfl,align,legal,?_,?_,rfl⟩,?_⟩
  · simp [RV64Checked.Hart.read]
  · simp [RV64Checked.Hart.read]
  · rintro h x y v w ⟨_,_,_,x₁,y₁,_⟩ ⟨_,_,_,x₂,y₂,_⟩
    exact ⟨x₁.symm.trans x₂,y₁.symm.trans y₂⟩

/-- An operation is realized by a path of the declared length with
the actual wrapped word and overflow decision of the operands. -/
theorem one {T : Target} [Runs T] {op : Checked} (plan : BranchRealization T op)
    (valid : Usable plan) (s : (start plan valid).site.Input) {a b : Word}
    (given : plan.Ready s.val a b) :
    let path := Quiver.Path.cons .nil (generator plan valid)
    let t := (machine path).arrive s
    T.steps plan.count s.val = some t.val ∧
      plan.Result t.val (op.evaluate a b) ∧ plan.At (op.overflows a b) t.val := by
  dsimp only
  constructor
  · rw [single]
    exact (generator plan valid).machine.executes s
  · exact related (Quiver.Path.cons .nil (generator plan valid)) s (a,b) given

end CheckedPlacement
end Mettapedia.Machines.TIsa.Realization
