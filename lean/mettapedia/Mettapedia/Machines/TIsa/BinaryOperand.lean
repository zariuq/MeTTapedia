module

public import Mettapedia.Machines.TIsa.WordLiveness

/-!
# Binary arithmetic with register or immediate right operands

The value computation is independent of operand placement. The register
case is the existing word machine. A target that needs a literal register
can use a move and a register operation if it has a scratch register.
The scratch may be the destination, even when the operation can overflow.
A target with a direct immediate does not need that register at all.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.BinaryOperand

open SourceSyntax WordExecution WordLiveness

inductive Op where
  | plain (op : Binary) (ty : TypeTag)
  | checked (op : Checked)
  deriving DecidableEq, Repr

def Op.apply : Op → Word → Word → Except ExitStatus Word
  | .plain op ty, x, y =>
    if ScalarInstructions.boolInputs ty [x,y] then
      .ok (ScalarInstructions.normalize ty (op.evaluate x y))
    else .error .invalidInput
  | .checked op, x, y =>
    if op.overflows x y then .error .overflow else .ok (op.evaluate x y)

def value (s : State) : Operand → Word
  | .register r => s.registers r
  | .immediate k => k

def finish (s : State) (dst : Reg) : Except ExitStatus Word → Flow
  | .ok z => .continuing (s.write dst z)
  | .error status => fail status s

def run (op : Op) (dst left : Reg) (right : Operand) (s : State) : Flow :=
  finish s dst (op.apply (s.registers left) (value s right))

def code : Op → Reg → Reg → Reg → Instr
  | .plain op ty, dst, x, y => .binary op ty dst x y
  | .checked op, dst, x, y => .checked op dst x y

theorem register (op : Op) (dst x y : Reg) (s : State) :
    execute s (.instruction (code op dst x y)) = run op dst x (.register y) s := by
  rw [execute_instruction, run, value]
  cases op with
  | plain op ty =>
    simp only [code, instruction, scalarInstruction, Instruction.destination?, Instruction.reads,
      List.map_cons, List.map_nil, ScalarInstructions.evaluate,Op.apply]
    split_ifs <;> rfl
  | checked op =>
    simp only [code,instruction,Op.apply]
    split_ifs <;> rfl

/-- Only logical Boolean operations take Boolean inputs. In a register
fallback the literal must have the matching Boolean tag. Other operations
can take all 64 bits before narrowing the result. -/
def literalType : Op → TypeTag
  | .plain _ .boolean => .boolean
  | _ => .u64

def expand (op : Op) (dst left tmp : Reg) (k : Word) : Stmt :=
  .seq (.instruction (.immediate (literalType op) tmp k))
    (.instruction (code op dst left tmp))

theorem literal (op : Op) (tmp : Reg) (k : Word) (s : State) :
    execute s (.instruction (.immediate (literalType op) tmp k)) =
      .continuing (s.write tmp k) := by
  cases op with
  | plain op ty => cases ty <;> rfl
  | checked => rfl

theorem expansion (op : Op) (dst left tmp : Reg) (k : Word) (s : State)
    (apart : left ≠ tmp) :
    execute s (expand op dst left tmp k) =
      finish (s.write tmp k) dst (op.apply (s.registers left) k) := by
  rw [expand, execute_seq,literal]
  change execute (s.write tmp k) (.instruction _) = _
  rw [register,run,value]
  simp only [State.write,Function.update_of_ne apart,Function.update_self]

/-- Every context using only the live result registers, memory, status
and receipt can use either implementation. Failure performs no write
to the result on the direct machine. -/
theorem immediate (op : Op) (dst left tmp : Reg) (k : Word) (s : State)
    (live : Finset Reg) (apart : left ≠ tmp) (dead : tmp ∉ live.erase dst) :
    Observes live (execute s (expand op dst left tmp k)) (run op dst left (.immediate k) s) := by
  rw [expansion _ _ _ _ _ _ apart,run,value]
  cases op.apply (s.registers left) k with
  | error => exact .returned ⟨rfl,rfl,rfl,rfl,rfl⟩
  | ok z =>
    have same : Agree (live.erase dst) (s.write tmp k) s := by
      refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
      intro r hr
      have ne : r ≠ tmp := fun e => dead (e ▸ hr)
      exact Function.update_of_ne ne _ _
    exact .continuing (same.write z)

end Mettapedia.Machines.TIsa.BinaryOperand
