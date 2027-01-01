module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Read

/-!
# Forming every field after a single end check

The displacement and the start are bounded before computing the sum.
This order rules out modular wraparound. It also lets a signed machine
comparison implement the unsigned check on these nonnegative sizes.
A bound in words and a bound on the final byte address are distinct.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

namespace WordBounds

variable {h n k limit : Word}

theorem plus_exact (left : h.toNat ≤ 2^61) (right : n.toNat ≤ 2^61) :
    (h+n).toNat = h.toNat + n.toNat := by
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]

theorem group (start : h < limit) (width : limit.toNat ≤ 2^61) (literal : n.toNat ≤ 2^61)
    (last : h+n ≤ limit) (asked : k < n) :
    h+k < limit ∧ (h+k).toNat = h.toNat+k.toNat ∧ (h+n).toNat = h.toNat+n.toNat := by
  have lower : h.toNat < limit.toNat := start
  have inc : k.toNat < n.toNat := asked
  have full : (h+n).toNat ≤ limit.toNat := last
  have endOk := plus_exact (lower.le.trans width) literal
  have inner := plus_exact (lower.le.trans width) (inc.le.trans literal)
  refine ⟨?_,inner,endOk⟩
  change (h+k).toNat < limit.toNat
  omega

theorem scalar_compare (start : h.toNat ≤ 2^61) (width : limit.toNat ≤ 2^61)
    (literal : n.toNat ≤ 2^61) :
    (h+n).sle limit ↔ h.toNat+n.toNat ≤ limit.toNat := by
  have sum := plus_exact start literal
  have nonneg (w : Word) (small : w.toNat < 2^63) : w.toInt = w.toNat := by
    rw [BitVec.toInt,ite_eq_left (by omega)]
  rw [BitVec.sle_iff_toInt_le,nonneg (h+n) (by omega),nonneg limit (by omega),sum]
  omega

/-- Subtracting the known start avoids a limit on the count operand. -/
theorem by_subtraction (start : h ≤ limit) :
    n ≤ limit-h ↔ h.toNat+n.toNat ≤ limit.toNat := by
  change h.toNat ≤ limit.toNat at start
  change n.toNat ≤ (limit-h).toNat ↔ _
  rw [BitVec.toNat_sub_of_le start]
  omega

theorem guard_needed :
    let limit : Word := 16
    let h : Word := 9
    let n : Word := 18446744073709551615
    h < limit ∧ h+n ≤ limit ∧ (7 : Word) < n ∧ ¬h+7 < limit ∧ ¬n ≤ limit-h := by
  decide +kernel

theorem byte_width : (BitVec.ofNat 64 (8*2^61)) = 0 := by decide +kernel

end WordBounds

end Mettapedia.Machines.TIsa.EquationCompiler.Records
