module

public import Mettapedia.Machines.TIsa.Scalar

/-!
# Bit positions in a term word

The high part of a reference has room for 61 bits. An integer has
one tag bit instead, and a signed shift recovers its sign. The proofs
use arithmetic on the low bits and extensionality on the high bits.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

namespace Bits

theorem bit (x : Word) : (x &&& 1).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1

theorem three (x : Word) : (x &&& 7).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3

theorem even_shift (x : Word) : (x <<< 1) &&& 1 = 0 := by
  rw [← BitVec.toNat_inj,bit,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  change _ = 0
  omega

theorem placed (a t : Word) (low : t.toNat < 8) :
    ((a <<< 3) ||| t).toNat = (a.toNat * 8) % 2^64 + t.toNat := by
  let z := (a.toNat * 8) % 2^64
  have high : (z/8) <<< 3 = z := by
    rw [Nat.shiftLeft_eq]
    unfold z
    omega
  have split := Nat.shiftLeft_add_eq_or_of_lt (i := 3) low (z/8)
  rw [high] at split
  rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  exact split.symm

theorem low_three (a t : Word) (low : t.toNat < 8) : ((a <<< 3) ||| t) &&& 7 = t := by
  rw [← BitVec.toNat_inj,three,placed a t low]
  omega

theorem odd (a t : Word) (low : t.toNat < 8) (one : t.toNat % 2 = 1) :
    ((a <<< 3) ||| t) &&& 1 ≠ 0 := by
  intro eq
  have bad := congrArg BitVec.toNat eq
  rw [bit,placed a t low] at bad
  change _ = 0 at bad
  omega

theorem upper {w : Nat} (a : BitVec w) (t : Word) (fits : w ≤ 61) (low : t.toNat < 8) :
    (((a.setWidth 64 <<< 3) ||| t) >>> 3).toNat = a.toNat := by
  have lt := a.isLt.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) fits)
  rw [BitVec.toNat_ushiftRight,placed _ t low,BitVec.toNat_setWidth_of_le (by omega),
    Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega)]
  omega

theorem upper_word {w : Nat} (a : BitVec w) (t : Word) (fits : w ≤ 61) (low : t.toNat < 8) :
    (((a.setWidth 64 <<< 3) ||| t) >>> 3).setWidth w = a := by
  rw [← BitVec.toNat_inj,BitVec.toNat_setWidth,upper a t fits low,Nat.mod_eq_of_lt a.isLt]

theorem unsigned (x : BitVec 63) :
    ((x.signExtend 64 <<< 1) >>> 1).setWidth 63 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,
    show 1+i-1 = i by omega,BitVec.getLsbD_signExtend]
  simp only [decide_eq_true hi,decide_eq_true (show 1+i < 64 by omega),
    decide_eq_false (show ¬1+i<1 by omega),decide_eq_true (show i < 64 by omega),
    ite_eq_left hi,Bool.true_and,Bool.not_false]

theorem signed (x : BitVec 63) :
    (x.signExtend 64 <<< 1).sshiftRight 1 = x.signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  by_cases near : 1+i < 64
  · rw [ite_eq_left near,BitVec.getLsbD_shiftLeft,show 1+i-1 = i by omega]
    simp [near,show ¬64 ≤ i by omega]
  · have eq : i = 63 := by omega
    subst i
    rw [ite_eq_right near,BitVec.msb_eq_getLsbD_last,BitVec.getLsbD_shiftLeft]
    simp only [show 64-1=63 by rfl,show 63-1=62 by rfl,BitVec.getLsbD_signExtend]
    simp [BitVec.msb_eq_getLsbD_last]

end Bits

end Mettapedia.Machines.TIsa.EquationCompiler.Records
