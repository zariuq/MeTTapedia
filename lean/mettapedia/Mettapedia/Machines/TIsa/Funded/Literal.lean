module

public import Mettapedia.Machines.TIsa.Funded.RegisterEffect

/-!
# Literal arithmetic with one register read

The second value is carried in the rule. The resource operation reads
the left register, even if the destination occupies that same cell.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Regions

open SourceSyntax WordExecution Cells CellEffects Control StatementEdges WordStatementEdges

namespace Immediate

open BinaryOperand (Op)

variable (op : Op) (dst left : Reg) (k : Word)

def status : Op → ExitStatus
  | .plain .. => .invalidInput
  | .checked _ => .overflow

theorem failure {x : Word} {tag : ExitStatus} (err : op.apply x k = .error tag) :
    tag = status op := by
  cases op <;> simp only [Op.apply] at err <;> split at err <;> cases err <;> rfl

def effect : RegisterEffect where
  src := [left]
  dst := dst
  compute := fun xs => match xs with
    | [x] => (op.apply x k).toOption
    | _ => none
  failure := status op

theorem as_block :
    (effect op dst left k).block = Block.immediate op dst left k := by
  ext s
  simp only [RegisterEffect.block,effect,List.map_cons,List.map_nil,
    Block.immediate,BinaryOperand.run,BinaryOperand.value]
  cases ran : op.apply (s.registers left) k with
  | ok => rfl
  | error bad =>
    rw [failure op k ran]
    rfl

end Immediate

def Lowering.literal (halt : Word) (op : BinaryOperand.Op) (dst left : Reg) (k : Word) :
    Lowering halt (.atom (Block.immediate op dst left k)) :=
  (Immediate.as_block op dst left k) ▸ (Immediate.effect op dst left k).lower halt

end Mettapedia.Machines.TIsa.FundedLoop.Regions
