module

public import Mettapedia.Machines.TIsa.BinaryOperand
public import Init.Data.BitVec.Bitblast

/-!
# Checked products and total signed division

Multiplication returns OVERFLOW precisely when the signed product
does not fit. The quotient rounds toward zero. At divisor zero it is
all ones and the dividend is the remainder. At the single unrepresentable
quotient the low word is the signed minimum and the remainder is zero.
The target can compute both outputs together.

These total division conventions are the RISC-V unprivileged ISA, M
extension, division operations. Intel's IDIV instead signals divide
error on zero divisor or quotient overflow. The guarded realization
below never invokes division on either case.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.SignedArithmetic

def Fits (z : ℤ) := -(2^63 : ℤ) ≤ z ∧ z < 2^63

def product (x y : Word) : Except ExitStatus Word :=
  if x.smulOverflow y then .error .overflow else .ok (x*y)

theorem product_fits (x y : Word) : ¬ x.smulOverflow y ↔ Fits (x.toInt * y.toInt) := by
  simp only [BitVec.smulOverflow, Bool.or_eq_true, decide_eq_true_eq, Fits]
  omega

theorem product_ok (x y z : Word) : product x y = .ok z ↔ x.toInt * y.toInt = z.toInt := by
  constructor
  · intro ok
    unfold product at ok
    split at ok
    · contradiction
    · rename_i fits
      cases ok
      exact (BitVec.toInt_mul_of_not_smulOverflow fits).symm
  · intro exactResult
    have fits : ¬ x.smulOverflow y := by
      rw [product_fits,exactResult]
      exact ⟨BitVec.le_toInt z,BitVec.toInt_lt⟩
    rw [product,ite_eq_right fits]
    exact congrArg Except.ok (BitVec.eq_of_toInt_eq
      ((BitVec.toInt_mul_of_not_smulOverflow fits).trans exactResult))

theorem product_overflow (x y : Word) :
    product x y = .error .overflow ↔ ¬ ∃ z : Word, x.toInt * y.toInt = z.toInt := by
  simp only [← product_ok]
  unfold product
  split <;> simp

/-- A target with a double-width product can compare it against the
signed bounds. This agrees with the direct signed overflow flag. -/
theorem wide_product (x y : Word) :
    let wide := x.signExtend 128 * y.signExtend 128
    x.smulOverflow y = (((BitVec.intMax 64).signExtend 128).slt wide ||
      wide.slt ((BitVec.intMin 64).signExtend 128)) := by
  rw [BitVec.smulOverflow_eq]
  rfl

abbrev minimum : Word := BitVec.intMin 64

def divide (x y : Word) : Word × Word :=
  (if y = 0 then -1 else x.sdiv y, x.srem y)

theorem zero (x : Word) : divide x 0 = (-1,x) := by simp [divide]

theorem minus_one (x : Word) : divide x (-1) = (-x,0) := by
  by_cases min : x = minimum
  · subst x
    decide +kernel
  · apply Prod.ext
    · change (if (-1 : Word) = 0 then -1 else x.sdiv (-1)) = _
      rw [ite_eq_right (by decide)]
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (.inl min)]
      change x.toInt.tdiv (-1) = (-x).toInt
      rw [BitVec.toInt_neg_of_ne_intMin min]
      simp
    · apply BitVec.eq_of_toInt_eq
      change (x.srem (-1)).toInt = (0 : Word).toInt
      rw [BitVec.toInt_srem]
      change x.toInt.tmod (-1) = 0
      simp

theorem min_neg : divide minimum (-1) = (minimum,0) := by decide +kernel

theorem ordinary {x y : Word} (nz : y ≠ 0) (possible : x ≠ minimum ∨ y ≠ -1) :
    (divide x y).1.toInt = x.toInt.tdiv y.toInt ∧
    (divide x y).2.toInt = x.toInt.tmod y.toInt := by
  rw [divide,ite_eq_right nz]
  exact ⟨BitVec.toInt_sdiv_of_ne_or_ne x y possible, BitVec.toInt_srem x y⟩

theorem reconstruct (x y : Word) (possible : x ≠ minimum ∨ y ≠ -1) :
    y.toInt * (divide x y).1.toInt + (divide x y).2.toInt = x.toInt := by
  by_cases nz : y = 0
  · subst y
    rw [zero]
    simp
  · rw [(ordinary nz possible).1,(ordinary nz possible).2,Int.mul_tdiv_add_tmod]

/-- A partial machine division on a sign-extended dividend. The two
guards specify exactly the exceptional states that may not be issued. -/
def machineDivision (x y : Word) : Option (Word × Word) :=
  if y = 0 ∨ (x = minimum ∧ y = -1) then none else
    some (BitVec.ofInt 64 (x.toInt.tdiv y.toInt), BitVec.ofInt 64 (x.toInt.tmod y.toInt))

def guarded (x y : Word) : Option (Word × Word) :=
  if y = 0 then some (-1,x)
  else if y = -1 then some (-x,0)
  else machineDivision x y

theorem guarded_exact (x y : Word) : guarded x y = some (divide x y) := by
  unfold guarded
  split
  · rename_i z
    subst y
    rw [zero]
  · rename_i nz
    split
    · rename_i neg
      subst y
      rw [minus_one]
    · rename_i other
      have ok := ordinary (x := x) nz (.inr other)
      rw [machineDivision,ite_eq_right (by tauto),← ok.1,← ok.2,
        BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem signed_controls :
    divide (-7) 3 = (-2,-1) ∧ divide 7 (-3) = (-2,1) ∧
    divide (-7) (-3) = (2,-1) ∧ machineDivision minimum (-1) = none ∧
    machineDivision 3 0 = none ∧ divide 3 0 ≠ ((3 : Word).sdiv 0,3) := by
  decide +kernel

theorem product_controls :
    product minimum 1 = .ok minimum ∧ product minimum (-1) = .error .overflow ∧
    product 0xffffffffffffffff 0xffffffffffffffff = .ok 1 := by
  exact ⟨rfl,rfl,rfl⟩

end Mettapedia.Machines.TIsa.SignedArithmetic
