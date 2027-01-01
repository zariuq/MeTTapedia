module

public import Mettapedia.Machines.TIsa.BinaryOperand

/-!
# Signed immediate fields

The width belongs to the realization. An immediate of width `w` that
the target sign-extends can stand for exactly the signed range of that
width. This permits small constants and negative constants on the same
terms. A constant that does not fit remains a full word.

For the 64-bit x86 ADD forms 83 /0 ib and 81 /0 id, see Intel 64 and
IA-32 Architectures Software Developer's Manual, volume 2, ADD.
The theorem here is about operands, not instruction decoding.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.BinaryOperand

variable {w : ℕ}

def Fits (width : ℕ) (k : Word) : Prop :=
  -(2 ^ (width - 1) : Int) ≤ k.toInt ∧ k.toInt < 2 ^ (width - 1)

instance (width : ℕ) (k : Word) : Decidable (Fits width k) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem encodable (positive : 0 < w) (width : w ≤ 64) (k : Word) :
    (∃ bits : BitVec w, bits.signExtend 64 = k) ↔ Fits w k := by
  constructor
  · rintro ⟨bits,rfl⟩
    rw [Fits, BitVec.toInt_signExtend_of_le width]
    exact ⟨BitVec.le_toInt _,BitVec.toInt_lt⟩
  · intro h
    refine ⟨BitVec.ofInt w k.toInt,BitVec.eq_of_toInt_eq ?_⟩
    rw [BitVec.toInt_signExtend_of_le width,
      BitVec.toInt_ofInt_eq_self positive h.1 h.2]

inductive Literal where
  | short (bits : BitVec 8)
  | long (bits : BitVec 32)
  | full (word : Word)
  deriving DecidableEq, Repr

namespace Literal

def choose (k : Word) : Literal :=
  if Fits 8 k then .short (.ofInt 8 k.toInt)
  else if Fits 32 k then .long (.ofInt 32 k.toInt)
  else .full k

def read : Literal → Word
  | .short bits => bits.signExtend 64
  | .long bits => bits.signExtend 64
  | .full k => k

def bytes : Literal → ℕ
  | .short _ => 1
  | .long _ => 4
  | .full _ => 8

theorem correct (k : Word) : (choose k).read = k := by
  unfold choose
  split
  · rename_i h
    apply BitVec.eq_of_toInt_eq
    rw [read, BitVec.toInt_signExtend_of_le (by decide : 8 ≤ 64),
      BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2]
  · split
    · rename_i h
      apply BitVec.eq_of_toInt_eq
      rw [read, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
        BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2]
    · rfl

/-- Among these encodings, the selected field is shortest. This does
not rank whole instruction sequences by latency. -/
theorem shortest (other : Literal) : (choose other.read).bytes ≤ other.bytes := by
  cases other with
  | short bits =>
    have fits := (encodable (by decide : 0 < 8) (by decide : 8 ≤ 64) _).mp ⟨bits,rfl⟩
    rw [choose, read, ite_eq_left fits]
    exact le_rfl
  | long bits =>
    have fits := (encodable (by decide : 0 < 32) (by decide : 32 ≤ 64) _).mp ⟨bits,rfl⟩
    rw [choose, read, ite_eq_left fits]
    split <;> simp only [bytes] <;> decide
  | full k =>
    rw [choose]
    split_ifs <;> simp only [bytes] <;> decide

theorem preserves (op : Op) (x k : Word) :
    op.apply x (choose k).read = op.apply x k := by rw [correct]

theorem boundaries :
    (choose 127).bytes = 1 ∧ (choose 128).bytes = 4 ∧
    (choose 0xffffffffffffff80).bytes = 1 ∧ (choose 0xffffffffffffff7f).bytes = 4 ∧
    (choose 0x7fffffff).bytes = 4 ∧ (choose 0x80000000).bytes = 8 ∧
    (choose 0xffffffff).bytes = 8 ∧ (choose 0xffffffffffffffff).bytes = 1 := by decide

/-- An unsigned 32-bit test in place of a signed one can turn a representable
sum into an overflow. -/
theorem wrong_extension :
    (Op.checked .sadd).apply 0x8000000000000000 0xffffffff =
      .ok 0x80000000ffffffff ∧
    (Op.checked .sadd).apply 0x8000000000000000 (read (.long 0xffffffff)) =
      .error .overflow := by
  constructor <;> rfl

end Literal
end Mettapedia.Machines.TIsa.BinaryOperand
