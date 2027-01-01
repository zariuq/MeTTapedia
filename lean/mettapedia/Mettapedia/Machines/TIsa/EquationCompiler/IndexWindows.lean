module

public import Mettapedia.Machines.TIsa.EquationCompiler.IndexFacts

/-!
# Certifying word accesses from a final word

A byte region may have a trailing partial word. An endpoint check
counts only whole words. Address formation and the signed byte offset
of a load have their own bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.IndexFacts

open WordExecution PreparedFrameAccess AddressWindow WordSpan

variable {cap : Capability} {x : Word} {n i c k d : Nat} {test : Comparison}

theorem in_bytes :
    Room cap.length x n ↔ addr cap x.toNat + 8*n ≤ cap.base.toNat + cap.length.toNat := by
  unfold Room words addr
  omega

theorem Room.base_exact (room : Room cap.length x n)
    (valid : cap.base.toNat + cap.length.toNat < 2^64) :
    (pointer cap x.toNat).toNat = addr cap x.toNat := by
  have full := in_bytes.mp room
  rw [pointer,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

/-- Fact available to all byte accesses after this word address.
Dropping a prefix costs exactly eight bytes per skipped word. -/
theorem Room.suffix (room : Room cap.length x n)
    (valid : cap.base.toNat + cap.length.toNat < 2^64) (skip : c ≤ n) :
    HasRoom (granted cap) (pointer cap (plus x c).toNat).toNat (8*n - 8*c) ∧
    (pointer cap (plus x c).toNat).toNat = addr cap x.toNat + 8*c := by
  obtain ⟨index,left⟩ := room.advance skip
  rw [left.base_exact valid]
  have full := in_bytes.mp left
  simp only [HasRoom,granted,ByteRange.stop,addr] at full ⊢
  exact ⟨⟨by omega,by omega⟩,by omega⟩

theorem Room.access (room : Room cap.length x n)
    (valid : cap.base.toNat + cap.length.toNat < 2^64)
    (part : i < n) (literal : 8*i < 2^31) :
    Access cap (pointer cap x.toNat) (offset i) 8 (addr cap (x.toNat+i)) := by
  have endAt := in_bytes.mp room
  have available : HasRoom (granted cap) (pointer cap x.toNat).toNat (8*n) := by
    rw [room.base_exact valid]
    exact ⟨Nat.le_add_right ..,endAt⟩
  have exactDisp := displacement_word (8*i) literal
  have result := qwordAccess_of_room valid available (offset i)
    (by rw [offset,exactDisp];omega) (by rw [offset,exactDisp];omega)
  rw [offset,exactDisp,room.base_exact valid,Int.toNat_natCast] at result
  simpa only [offset,addr,Nat.mul_add,Nat.add_assoc] using result

/-- A check of the actual last access, including its endpoint, can
justify all earlier loads or stores. This also covers a single word. -/
theorem last_word (valid : cap.base.toNat + cap.length.toNat < 2^64)
    (literal : 8*k < 2^31) :
    Access cap (pointer cap x.toNat) (offset k) 8 (addr cap (x.toNat+k)) ↔
      ∀ i ≤ k, Access cap (pointer cap x.toNat) (offset i) 8 (addr cap (x.toNat+i)) := by
  refine ⟨fun access i le => ?_,fun each => each k le_rfl⟩
  have room : Room cap.length x (k+1) := by
    have := access.ends
    rw [in_bytes]
    unfold addr at *
    omega
  exact room.access valid (Nat.lt_succ_of_le le) (by omega)

/-- A successful check on an alias z = x + k can establish a whole
interval for x once x itself is known to have a small magnitude. -/
theorem checked_alias (index : x.toNat < 2^61) (step : k ≤ 2^61)
    (read : Access cap (pointer cap (plus x k).toNat) (offset n) 8
      (addr cap ((plus x k).toNat+n))) :
    Room cap.length x (k+(n+1)) := by
  apply from_shift index step
  have := read.ends
  rw [in_bytes]
  unfold addr at *
  omega

/-- Conversely, the comparison alone can discharge every individually
addressable load in the proved span. -/
theorem by_compare (valid : cap.base.toNat + cap.length.toNat < 2^64)
    (kind : extra test = some d) (index : x.toNat < 2^61) (step : k ≤ 2^61)
    (passed : test.evaluate (plus x k) (limit cap.length))
    (part : i < k+d) (literal : 8*i < 2^31) :
    Access cap (pointer cap x.toNat) (offset i) 8 (addr cap (x.toNat+i)) :=
  ((compare_iff kind index step).mp passed).access valid part literal

theorem trailing_bytes : words 23 = 2 ∧ Room 23 0 2 ∧ ¬ Room 23 0 3 := by
  unfold Room words
  decide +kernel

end Mettapedia.Machines.TIsa.EquationCompiler.IndexFacts
