module

public import Mettapedia.Machines.TIsa.X86CanonicalSpan
public import Mettapedia.Machines.TIsa.X86WriteWords

@[expose] public section

/-! Bounds on canonical x86 addresses: a low address read through the 52-bit physical key is itself;
an access inside a canonical area ends below `2 ^ 47`; and every byte a write of a range covers lies
in that range. -/

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa

open _root_.X86Registers X86RegisterRefinement X86Execution

/-- **A low address is its own physical address**: below `2 ^ 47`, the 52-bit sign extension of the
48-bit address of `base + offset` reads back as `base + offset`. -/
theorem X86Execution.address_signExtend_toNat_of_lt (base offset : Nat) (within : base + offset < 2 ^ 47) :
    ((address (base : Int) offset).signExtend 52).toNat = base + offset := by
  let bits := (address (base : Int) offset).signExtend 52
  have signed : bits.toInt = ((base + offset : Nat) : Int) := by
    dsimp only [bits]
    rw [BitVec.toInt_signExtend_of_le (by decide : 48 ≤ 52),
      address_toInt (extent := offset) (base : Int) (by omega) (by exact_mod_cast within) offset (by omega)]
    simp
  have nonnegative : 0 ≤ bits.toInt := by rw [signed]; omega
  have unsigned := BitVec.toInt_eq_toNat_of_lt (BitVec.toInt_pos_iff.mp nonnegative)
  rw [signed] at unsigned
  exact_mod_cast unsigned.symm

/-- **An access inside a canonical area ends below `2 ^ 47`**: the signed address of an offset inside
the area, plus a count that stays inside the area, is at most `2 ^ 47`. -/
theorem X86CanonicalSpan.offset_upper (pointer : Word) (size offset count : Nat) (positive : 0 < size)
    (area : X86CanonicalSpan.Area pointer size) (inside : offset < size) (fits : offset + count ≤ size) :
    (address (X86CanonicalSpan.narrow pointer).toInt offset).toInt + count ≤ (2 ^ 47 : Int) := by
  rw [← X86CanonicalSpan.narrow_offset pointer size offset positive area inside,
    X86CanonicalSpan.narrow_toInt _ (area.2 offset inside),
    X86CanonicalSpan.offset_signed pointer size offset positive area inside]
  have upper := X86CanonicalSpan.area_signed_upper pointer size positive area
  omega

/-- **A low byte address is its own physical key.** -/
theorem X86CanonicalSpan.physical_low (base byte : Nat) (small : base + byte < 2 ^ 47) :
    X86CanonicalSpan.physicalKey (BitVec.ofNat 64 base + BitVec.ofNat 64 byte) = base + byte := by
  rw [← BitVec.ofNat_add]
  have bounded : base + byte < 2 ^ 64 := by omega
  have natValue : (BitVec.ofNat 64 (base + byte)).toNat = base + byte := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]
  have signed : (BitVec.ofNat 64 (base + byte)).toInt = ((base + byte : Nat) : Int) := by
    rw [X86CanonicalSpan.low_toInt _ (by rw [natValue]; exact small), natValue]
  unfold X86CanonicalSpan.physicalKey X86CanonicalSpan.narrow
  rw [signed]
  simpa only [address, Nat.cast_add] using X86Execution.address_signExtend_toNat_of_lt base byte small

/-- **A write covers its range only**: every byte that a write of `size` bytes at a low pointer covers
lies in `[base, base + size)`. -/
theorem X86WriteWords.written_bounds (pointer : BitVec 48) (base size location : Nat) (same : pointer.toInt = base)
    (small : base + size < 2 ^ 47) (member : location ∈ X86WriteWords.written pointer (List.range size)) :
    base ≤ location ∧ location < base + size := by
  obtain ⟨byte, within, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
  have within := List.mem_range.mp within
  unfold X86WriteWords.physicalAddress
  rw [same, X86Execution.address_signExtend_toNat_of_lt base byte (by omega)]
  omega

end Mettapedia.Machines.TIsa
