module

public import Mettapedia.Machines.TIsa.SignedArithmetic
public import Mettapedia.Machines.TIsa.Funded.NormalForm

/-!
# Signed multiplication and division as an instruction family

Two registers or a register and a literal use the same operation.
The immediate form has one fewer input port and requires no temporary.
The successful rule and the overflow rule are ordinary resource edges.
Placing the family in a program also gives it the existing control
theorem, including back edges and the pause boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.SignedArithmetic

open SourceSyntax WordExecution FundedLoop FundedLoop.Regions

/-- Division uses both full signed words. Narrowing is applied to
the result, after the operation, including at the exceptional divisors. -/
inductive ResultType where
  | u64 | u32z | i32s
  deriving DecidableEq, Repr

def ResultType.tag : ResultType → TypeTag
  | .u64 => .u64
  | .u32z => .u32z
  | .i32s => .i32s

inductive Op where
  | multiply
  | quotient (out : ResultType)
  | remainder (out : ResultType)
  deriving DecidableEq, Repr

def Op.result : Op → Word → Word → Option Word
  | .multiply, x, y => (product x y).toOption
  | .quotient out, x, y => some (ScalarInstructions.normalize out.tag (divide x y).1)
  | .remainder out, x, y => some (ScalarInstructions.normalize out.tag (divide x y).2)

structure Command where
  op : Op
  dst : Reg
  left : Reg
  right : Operand
  deriving DecidableEq, Repr

namespace Command

variable (cmd : Command)

def ports : List Reg := match cmd.right with
  | .register r => [cmd.left,r]
  | .immediate _ => [cmd.left]

def compute (args : List Word) : Option Word :=
  match cmd.right,args with
  | .register _,[x,y] => cmd.op.result x y
  | .immediate k,[x] => cmd.op.result x k
  | _,_ => none

def effect : RegisterEffect := ⟨cmd.ports,cmd.dst,cmd.compute,.overflow⟩

theorem operands (s : State) :
    cmd.compute (cmd.ports.map s.registers) =
      cmd.op.result (s.registers cmd.left) (BinaryOperand.value s cmd.right) := by
  cases h : cmd.right <;> simp [compute,ports,h,BinaryOperand.value]

theorem execution (s : State) :
    cmd.effect.block.run s =
      match cmd.op.result (s.registers cmd.left) (BinaryOperand.value s cmd.right) with
      | some z => .continuing (s.write cmd.dst z)
      | none => fail .overflow s := by
  simp only [effect,RegisterEffect.block,operands]
  cases cmd.op.result (s.registers cmd.left) (BinaryOperand.value s cmd.right) <;> rfl

/-- Selection of the failure edge is equivalent to failure of signed
representability, with no exception for the two division operations. -/
theorem overflow_iff (s : State) :
    cmd.effect.block.run s = fail .overflow s ↔
      cmd.op = .multiply ∧ ¬ ∃ z : Word,
        (s.registers cmd.left).toInt * (BinaryOperand.value s cmd.right).toInt = z.toInt := by
  rw [execution,← product_overflow]
  cases cmd.op with
  | quotient | remainder => simp [Op.result, fail, Structured.fail]
  | multiply =>
    let x := s.registers cmd.left
    let y := BinaryOperand.value s cmd.right
    by_cases tooLarge : x.smulOverflow y
    · simp [Op.result,product,show (s.registers cmd.left).smulOverflow
        (BinaryOperand.value s cmd.right) = true from tooLarge,Except.toOption]
    · simp [Op.result,product,show ¬ (s.registers cmd.left).smulOverflow
        (BinaryOperand.value s cmd.right) from tooLarge,Except.toOption,fail,Structured.fail]

end Command

def family (halt : Word) : Lowering.Family Command halt where
  operation cmd := cmd.effect.block
  realize cmd := cmd.effect.lower halt

/-- A signed operation in a region of arbitrary nested control has an
exact terminal multiset. Program counters zero and one are reserved. -/
theorem resource_run (program : Extended.Form Command)
    (room : 2 + (Lowering.lower (family 0) program).width ≤ 2 ^ 64)
    (s : State) (r : Bank) (status payload : Word) :
    let code := Lowering.lower (family 0) program
    ∃ z, Exact code.graph (WordStatementEdges.window (2 + code.width))
      (StatementEdges.config 2 (WordStatementEdges.cells s) r status payload)
      ((Extended.meaning (family 0).operation program).close.run s) z :=
  Lowering.lower_exact (family 0) program room s r status payload

end Mettapedia.Machines.TIsa.SignedArithmetic
