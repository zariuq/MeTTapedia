module

public import Mettapedia.Machines.TIsa.EquationCompiler.IndexTransfer

/-!
# Discharging address formation and subsequent accesses

The same positive word count justifies both intermediate steps of
an indexed address and every complete word still available through
the resulting pointer. No alignment of the byte length is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.IndexFacts

open WordExecution PreparedFrameAccess AddressWindow WordSpan

variable {cap : Capability} {x : Word} {n i c j : Nat}

/-- The endpoint is in the region. All sums here are in mathematical
integers, before interpreting a machine register as an address. -/
theorem Room.formed (room : Room cap.length x n)
    (valid : cap.base.toNat + cap.length.toNat < 2^64)
    (skip : c ≤ n) (literal : 8*c < 2^31) :
    MemoryInstructions.address? (granted cap) cap.base.toNat x.toNat 3 (offset c).toInt =
      some (addr cap (x.toNat+c)) := by
  have last := in_bytes.mp room
  have disp : (offset c).toInt = (8*c : Nat) := displacement_word _ literal
  rw [disp,MemoryInstructions.address?_iff]
  refine ⟨addr cap x.toNat,?_,?_⟩
  all_goals
    rw [checkedAddress?_iff]
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals
      first
      | rw [ByteRange.valid64, decide_eq_true_eq]; simp only [ByteRange.stop,granted]; omega
      | simp only [granted,ByteRange.stop,addr,addressTarget,addressSum] at last ⊢; omega

/-- The arithmetic actually used by a scaled address also produces
the same word. A carry here would contradict the capability bound. -/
theorem Room.address_word (room : Room cap.length x n)
    (valid : cap.base.toNat + cap.length.toNat < 2^64)
    (skip : c ≤ n) :
    (cap.base + (x <<< 3) + BitVec.ofNat 64 (8*c)).toNat = addr cap (x.toNat+c) := by
  have last := in_bytes.mp room
  unfold addr at *
  have mul : (x <<< 3).toNat = x.toNat * 8 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have sum : (cap.base + (x <<< 3)).toNat = cap.base.toNat + x.toNat*8 := by
    rw [BitVec.toNat_add,mul,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add,sum,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*c < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- Transfer a fact to an offset address, then read or write any
word in the remaining suffix. The record may have begun at a
displacement from an earlier register. -/
theorem Room.displaced (room : Room cap.length x n)
    (valid : cap.base.toNat + cap.length.toNat < 2^64)
    (within : c+i < n) (literal : 8*c < 2^31) (load : 8*i < 2^31) :
    MemoryInstructions.address? (granted cap) cap.base.toNat x.toNat 3 (offset c).toInt =
      some (addr cap (x.toNat+c)) ∧
    HasRoom (granted cap) (pointer cap (x.toNat+c)).toNat (8*n - 8*c) ∧
    Access cap (pointer cap (x.toNat+c)) (offset i) 8 (addr cap (x.toNat+c+i)) := by
  have le : c ≤ n := by omega
  obtain ⟨pos,suffix⟩ := room.advance le
  have atBase := (room.suffix valid le).1
  have accessed := suffix.access valid (by omega : i < n-c) load
  rw [pos] at atBase accessed
  exact ⟨room.formed valid le literal,atBase,accessed⟩

/-- The address operand may be available directly or as a known
sum from an older register. Take the stronger bound only after
transporting both to the same value and matching the region. -/
theorem reuse {f g : Extent} (base : f.Valid cap.length x)
    (shifted : g.Valid cap.length (plus x j))
    (valid : cap.base.toNat + cap.length.toNat < 2^64)
    (within : c+i < max g.sure (f.sure-j))
    (literal : 8*c < 2^31) (load : 8*i < 2^31) :
    let y := (plus x j).toNat
    MemoryInstructions.address? (granted cap) cap.base.toNat y 3 (offset c).toInt =
      some (addr cap (y+c)) ∧
    HasRoom (granted cap) (pointer cap (y+c)).toNat (8 * max g.sure (f.sure-j) - 8*c) ∧
    Access cap (pointer cap (y+c)) (offset i) 8 (addr cap (y+c+i)) := by
  have room : Room cap.length (plus x j) (max g.sure (f.sure-j)) := by
    rcases le_total g.sure (f.sure-j) with bound|bound
    · rw [max_eq_right bound]
      exact (base.advanced j).1 (by simp only [Extent.advance]; omega)
    · rw [max_eq_left bound]
      exact shifted.1 (by omega)
  exact room.displaced valid within literal load

end Mettapedia.Machines.TIsa.EquationCompiler.IndexFacts
