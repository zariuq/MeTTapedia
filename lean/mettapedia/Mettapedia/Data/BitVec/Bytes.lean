module

public import Mathlib.Data.BitVec

@[expose] public section

/-! Byte extensionality: two bit vectors of whole bytes are equal when every byte is. -/

set_option autoImplicit false

namespace BitVec

/-- **Byte extensionality**: two bit vectors of `count` bytes that agree on every byte are equal. -/
theorem eq_of_bytes {count : Nat} (left right : BitVec (8 * count))
    (same : ∀ byte : Fin count, left.extractLsb' (8 * byte.val) 8 = right.extractLsb' (8 * byte.val) 8) :
    left = right := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit within
  have quotient : bit / 8 < count := by omega
  have remainder : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have coordinate : 8 * (bit / 8) + bit % 8 = bit := by omega
  have equal := congrArg (fun value : BitVec 8 => value.getLsbD (bit % 8)) (same ⟨bit / 8, quotient⟩)
  simpa only [BitVec.getLsbD_extractLsb', remainder, decide_true, Bool.true_and, coordinate] using equal

end BitVec
