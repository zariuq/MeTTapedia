module

public import Mettapedia.Machines.TIsa.SignedDivision.Shift
public import Mettapedia.Machines.TIsa.SignedOperations

/-!
# Selection of total signed quotient and remainder

A dynamic divisor uses one unsigned range test before the partial
machine instruction. A constant uses a shift or a high multiply.
Signed division is total on source words. The cases where a hardware
division would fault are resolved without issuing one. Sign correction
and result normalization have separate purposes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.SignedDivision

open SignedArithmetic SourceSyntax WordExecution

/-- Adding one rotates minus one and zero into the bottom two positions. -/
theorem test (y : Word) : y + 1 ≤ 1 ↔ y = 0 ∨ y = -1 := by
  rw [BitVec.le_def,BitVec.toNat_add,BitVec.toNat_eq (x := y) (y := 0),
    BitVec.toNat_eq (x := y) (y := -1)]
  have lt := y.isLt
  change (y.toNat + 1) % 2^64 ≤ 1 ↔ y.toNat = 0 ∨ y.toNat = 2^64-1
  omega

def dynamic (x y : Word) : Option (Word × Word) :=
  let t := y+1
  if t ≤ 1 then some ((-t) ||| (-x), x*t) else machineDivision x y

theorem dynamic_exact (x y : Word) : dynamic x y = some (divide x y) := by
  simp only [dynamic,test]
  split
  · rename_i either
    rcases either with rfl|rfl
    · rw [zero]
      change some ((-1#64) ||| (-x), x * 1#64) = some (-1#64,x)
      rw [BitVec.neg_one_eq_allOnes,BitVec.allOnes_or,BitVec.mul_one]
    · rw [minus_one]
      simp
  · rename_i ordinaryCase
    have guarded := guarded_exact x y
    rw [SignedArithmetic.guarded,ite_eq_right (by tauto : y ≠ 0),
      ite_eq_right (by tauto : y ≠ -1)] at guarded
    exact guarded

theorem safe (x y : Word) (usual : ¬ y + 1 ≤ 1) :
    machineDivision x y = some (divide x y) := by
  simpa only [dynamic,ite_eq_right usual] using dynamic_exact x y

def constant (x y : Word) : Word × Word :=
  let m := y.toInt.natAbs
  if y = 0 then (-1,x)
  else if y = -1 then (-x,0)
  else if y = 1 then (x,0)
  else if m &&& (m-1) = 0 then shift x y m.log2 else multiply x y

theorem constant_exact (x y : Word) : constant x y = divide x y := by
  unfold constant
  dsimp only
  split
  · subst y
    exact (zero x).symm
  split
  · subst y
    exact (minus_one x).symm
  split
  · subst y
    simp [divide,BitVec.sdiv_one]
  rename_i nz nm np
  have large : 2 ≤ y.toInt.natAbs := by
    have z : y.toInt ≠ 0 := fun h => nz (BitVec.eq_of_toInt_eq h)
    have m : y.toInt ≠ -1 := fun h => nm (BitVec.eq_of_toInt_eq h)
    have p : y.toInt ≠ 1 := fun h => np (BitVec.eq_of_toInt_eq h)
    omega
  split
  · rename_i power
    exact shift_result x y _ large
      ((PreparedLiteralRemainder.power_test_exact _ (by omega)).mp power)
  · exact signed_result x y large

/-- Propagating a proved constant into the divisor slot leaves the
ordered pair unchanged. -/
theorem specialize (x y k : Word) (known : y = k) :
    dynamic x y = some (constant x k) := by rw [known,dynamic_exact,constant_exact]

def operands (s : State) (left : Reg) : Operand → Option (Word × Word)
  | .immediate k => some (constant (s.registers left) k)
  | .register r => dynamic (s.registers left) (s.registers r)

theorem operands_exact (s : State) (left : Reg) (right : Operand) :
    operands s left right = some (divide (s.registers left) (BinaryOperand.value s right)) := by
  cases right <;> simp [operands,BinaryOperand.value,constant_exact,dynamic_exact]

def selected (s : State) (c : Command) : Option Word :=
  match c.op with
  | .multiply => (product (s.registers c.left) (BinaryOperand.value s c.right)).toOption
  | .quotient out => (operands s c.left c.right).map (fun z => ScalarInstructions.normalize out.tag z.1)
  | .remainder out => (operands s c.left c.right).map (fun z => ScalarInstructions.normalize out.tag z.2)

/-- The selected word, with the original output tag, takes the same
success or failure edge as the resource operation in any register file. -/
theorem implements (s : State) (c : Command) :
    c.effect.block.run s = match selected s c with
      | some z => .continuing (s.write c.dst z)
      | none => fail .overflow s := by
  rw [Command.execution]
  cases h : c.op with
  | multiply =>
    simp only [selected,h,Op.result]
    cases (product (s.registers c.left) (BinaryOperand.value s c.right)).toOption <;> rfl
  | quotient | remainder => simp [selected,h,Op.result,operands_exact]

theorem controls :
    constant (-7) 4 = (-1,-3) ∧ constant 7 (-3) = (-2,1) ∧
    constant minimum minimum = (1,0) ∧ constant minimum (-1) = (minimum,0) ∧
    dynamic minimum (-1) = some (minimum,0) ∧ dynamic 17 0 = some (-1,17) ∧
    machineDivision minimum (-1) = none ∧ (-(7 : Word)).sshiftRight 2 ≠ (-1 : Word) := by
  simp only [constant_exact,dynamic_exact]
  decide +kernel

end Mettapedia.Machines.TIsa.SignedDivision
