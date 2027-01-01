module

public import Mettapedia.Machines.TIsa.AddressWindow

/-!
# One formation for a group of word accesses

A stack entry and a term record both occupy consecutive words.
The last required word decides whether the whole group fits. One
address formation at the end, displaced back to the first word,
establishes all accesses in the group. This works only if every
execution reaching the check needs that extent or has already
established it. On a shorter path a speculative check may fail.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.WordSpan

open AddressWindow WordExecution PreparedFrameAccess

variable {cap : Capability} {limit base n i : Nat}

structure RegionFits (cap : Capability) (limit : Nat) : Prop where
  bytes : cap.length.toNat = 8 * limit
  fits : cap.base.toNat + cap.length.toNat < 2^64

def addr (cap : Capability) (base : Nat) := cap.base.toNat + 8 * base
def pointer (cap : Capability) (base : Nat) : Word := BitVec.ofNat 64 (addr cap base)
def offset (i : Nat) := BitVec.ofNat 32 (8 * i)

theorem pointer_eq (region : RegionFits cap limit) (inside : base ≤ limit) :
    (pointer cap base).toNat = addr cap base := by
  rw [pointer,BitVec.toNat_ofNat]
  have h := region.fits
  rw [region.bytes] at h
  exact Nat.mod_eq_of_lt (by unfold addr;omega)

theorem admits (region : RegionFits cap limit) :
    checkedWindow? (granted cap) (addr cap base) (8*n) = some (addr cap base) ↔
      base + n ≤ limit := by
  rw [checkedWindow?_iff]
  have h := region.fits
  rw [region.bytes] at h
  constructor
  · rintro ⟨⟨_,_,_,size⟩,_⟩
    simp only [ByteRange.stop,granted,addr,region.bytes] at size
    omega
  · intro room
    refine ⟨⟨?_,?_,?_,?_⟩,rfl⟩
    · rw [ByteRange.valid64,decide_eq_true_eq]
      simp only [granted,ByteRange.stop,region.bytes]
      omega
    · unfold addr;omega
    · exact Nat.le_add_right ..
    · simp only [ByteRange.stop,granted,addr,region.bytes]
      omega

/-- This is the operation of the word machine, including both
intermediate and final address checks. -/
def form (cap : Capability) (base n : Nat) : Option Nat :=
  MemoryInstructions.address? (granted cap) cap.base.toNat (8*base + 8*n) 0 (-(8*n : Nat) : Int)

theorem form_iff (region : RegionFits cap limit) (small : 8*n ≤ 2^31) :
    form cap base n = some (addr cap base) ↔ base+n ≤ limit := by
  rw [form]
  push_cast
  have eq := single_formation_eq (granted cap) cap.base.toNat (8*base) (8*n)
    (Nat.le_refl _) small
  push_cast at eq
  rw [eq]
  exact admits region

theorem word (region : RegionFits cap limit) (room : base+n ≤ limit)
    (small : 8*n ≤ 2^31) (part : i < n) :
    Access cap (pointer cap base) (offset i) 8 (addr cap (base+i)) := by
  have formOk := ((checkedWindow?_iff _ _ _ _).mp ((admits region).mpr room)).1.2.2
  rw [← pointer_eq region (show base ≤ limit by omega)] at formOk
  have exactDisp := displacement_word (8*i) (by omega)
  have read := qwordAccess_of_room region.fits formOk (offset i)
    (by rw [offset,exactDisp];omega) (by rw [offset,exactDisp];omega)
  rw [offset,exactDisp,pointer_eq region (show base ≤ limit by omega),Int.toNat_natCast] at read
  simpa only [offset,addr,Nat.mul_add,Nat.add_assoc] using read

theorem last_iff (region : RegionFits cap limit) (small : 8*(n+1) ≤ 2^31) :
    Access cap (pointer cap base) (offset n) 8 (addr cap (base+n)) ↔ base+(n+1) ≤ limit := by
  constructor
  · intro read
    have le := read.ends
    rw [region.bytes,addr] at le
    omega
  · exact fun room => word region room small (Nat.lt_succ_self _)

theorem one_check (region : RegionFits cap limit) (small : 8*(n+1) ≤ 2^31) :
    form cap base (n+1) = some (addr cap base) ↔
      ∀ i ≤ n, Access cap (pointer cap base) (offset i) 8 (addr cap (base+i)) := by
  rw [form_iff region small]
  exact ⟨fun room _ h => word region room small (Nat.lt_succ_of_le h),
    fun all => (last_iff region small).mp (all n le_rfl)⟩

/-- The extra word must be available on the current path. -/
theorem shorter :
    let cap : Capability := ⟨64,16,.readWrite⟩
    form cap 1 1 = some 72 ∧ form cap 1 2 = none := by decide +kernel

end Mettapedia.Machines.TIsa.EquationCompiler.WordSpan
