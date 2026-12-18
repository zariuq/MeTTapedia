module

public import Mettapedia.Machines.TIsa.RV64Model
public import Mettapedia.Machines.TIsa.SignedOverflow
public import Mettapedia.Machines.TIsa.SourceSyntax
public import Mathlib.Tactic.NormNum

/-!
# Checked signed sums and differences on RV64I

RV64I has no flags register. Its unprivileged specification realizes a checked
signed sum with four base instructions, from the observation that the wrapped
sum is smaller than the first operand exactly when the second operand is
negative, unless the sum overflowed:

    add  r, a, b
    slti t, b, 0
    slt  u, r, a
    bne  t, u, overflow

A checked difference is `sub r, a, b; slti t, b, 0; slt u, a, r; bne t, u,
overflow`: the wrapped difference exceeds the first operand exactly when the
second operand is negative, unless the difference overflowed.

The arithmetic and comparison values are the pinned upstream definitions
(`Pinned.RV64.add`, `sub`, `slt`, `slti`). That upstream file has no machine
state, instruction fetch or control transfer, so the integer register file
(with `x0` reading zero and ignoring writes), the program counter, fetch of a
decoded instruction at the program counter, and the conditional branches `bne`
and `blt` (taken to the branch's own address plus its sign-extended offset)
are stated here.

The four-instruction blocks write the wrapped result and reach the branch
target exactly on `saddOverflow` / `ssubOverflow`, from every hart state and
for every pair of operands, under the register conditions the sequence needs.
When the sign of the second operand is known statically, a single comparison
decides overflow (`add r, a, b; blt r, a, overflow` for a nonnegative addend).
The controls run concrete blocks, and show that a result register aliasing an
operand hides an overflow.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.RV64Checked

open Pinned
open SourceSyntax (Checked)

/-! ## Signed overflow as a disagreement of two sign tests -/

private theorem toInt_add_cases (a b : Word) :
    (a + b).toInt = a.toInt + b.toInt ∨ (a + b).toInt = a.toInt + b.toInt - 2 ^ 64 ∨
      (a + b).toInt = a.toInt + b.toInt + 2 ^ 64 := by
  rw [BitVec.toInt_add]
  have h1 := BitVec.le_toInt a
  have h2 := BitVec.toInt_lt (x := a)
  have h3 := BitVec.le_toInt b
  have h4 := BitVec.toInt_lt (x := b)
  simp only [Int.bmod] at *
  norm_num at *
  split <;> omega

private theorem toInt_sub_cases (a b : Word) :
    (a - b).toInt = a.toInt - b.toInt ∨ (a - b).toInt = a.toInt - b.toInt - 2 ^ 64 ∨
      (a - b).toInt = a.toInt - b.toInt + 2 ^ 64 := by
  rw [BitVec.toInt_sub]
  have h1 := BitVec.le_toInt a
  have h2 := BitVec.toInt_lt (x := a)
  have h3 := BitVec.le_toInt b
  have h4 := BitVec.toInt_lt (x := b)
  simp only [Int.bmod] at *
  norm_num at *
  split <;> omega

/-- A signed sum overflows exactly when "the second operand is negative" and
"the wrapped sum is below the first operand" disagree. -/
theorem saddOverflow_iff_signs_differ (a b : Word) :
    a.saddOverflow b = true ↔ b.slt 0#64 ≠ (a + b).slt a := by
  have h1 := BitVec.le_toInt a
  have h2 := BitVec.toInt_lt (x := a)
  have h3 := BitVec.le_toInt b
  have h4 := BitVec.toInt_lt (x := b)
  have h5 := BitVec.le_toInt (a + b)
  have h6 := BitVec.toInt_lt (x := a + b)
  have cases := toInt_add_cases a b
  simp only [BitVec.saddOverflow, BitVec.slt_eq_decide, BitVec.toInt_zero] at *
  norm_num at *
  omega

/-- A signed difference overflows exactly when "the second operand is
negative" and "the wrapped difference is above the first operand" disagree. -/
theorem ssubOverflow_iff_signs_differ (a b : Word) :
    a.ssubOverflow b = true ↔ b.slt 0#64 ≠ a.slt (a - b) := by
  have h1 := BitVec.le_toInt a
  have h2 := BitVec.toInt_lt (x := a)
  have h3 := BitVec.le_toInt b
  have h4 := BitVec.toInt_lt (x := b)
  have h5 := BitVec.le_toInt (a - b)
  have h6 := BitVec.toInt_lt (x := a - b)
  have cases := toInt_sub_cases a b
  simp only [BitVec.ssubOverflow, BitVec.slt_eq_decide, BitVec.toInt_zero] at *
  norm_num at *
  omega

/-- With a nonnegative second operand, a sum overflows exactly when the
wrapped sum is below the first operand. -/
theorem saddOverflow_of_nonnegative (a b : Word) (nonnegative : b.slt 0#64 = false) :
    a.saddOverflow b = (a + b).slt a := by
  rw [Bool.eq_iff_iff, saddOverflow_iff_signs_differ, nonnegative]
  cases (a + b).slt a <;> simp

/-- With a negative second operand, a sum overflows exactly when the wrapped
sum is not below the first operand. -/
theorem saddOverflow_of_negative (a b : Word) (negative : b.slt 0#64 = true) :
    a.saddOverflow b = !((a + b).slt a) := by
  rw [Bool.eq_iff_iff, saddOverflow_iff_signs_differ, negative]
  cases (a + b).slt a <;> simp

/-! ## The pinned RV64I values -/

theorem flag_eq_iff (p q : Bool) : booleanWord p = booleanWord q ↔ p = q := by
  cases p <;> cases q <;> decide

theorem slt_value (left right : Word) : RV64.slt right left = booleanWord (left.slt right) := by
  change (BitVec.ofBool (left.slt right)).setWidth 64 = _
  cases left.slt right <;> rfl

theorem slti_zero_value (value : Word) : RV64.slti 0#12 value = booleanWord (value.slt 0#64) := by
  change BitVec.setWidth 64 (BitVec.ofBool (value.slt (BitVec.signExtend 64 (0#12)))) = _
  rw [show BitVec.signExtend 64 (0#12) = 0#64 by decide]
  cases value.slt 0#64 <;> rfl

/-- The sum sequence's two flag words differ exactly on signed overflow. -/
theorem sum_flags_differ_iff (a b : Word) :
    RV64.slti 0#12 b ≠ RV64.slt a (RV64.add b a) ↔ a.saddOverflow b = true := by
  rw [slti_zero_value, show RV64.add b a = a + b from rfl, slt_value, ne_eq, flag_eq_iff,
    saddOverflow_iff_signs_differ]

/-- The difference sequence's two flag words differ exactly on signed overflow. -/
theorem difference_flags_differ_iff (a b : Word) :
    RV64.slti 0#12 b ≠ RV64.slt (RV64.sub b a) a ↔ a.ssubOverflow b = true := by
  rw [slti_zero_value, show RV64.sub b a = a - b from rfl, slt_value, ne_eq, flag_eq_iff,
    ssubOverflow_iff_signs_differ]

/-! ## A hart and its fetch -/

abbrev XReg := Fin 32

/-- The integer state of one hart: the registers beside `x0`, and the program counter. -/
structure Hart where
  x : XReg → Word
  pc : Word

/-- `x0` reads zero. -/
def Hart.read (hart : Hart) (register : XReg) : Word :=
  if register = 0 then 0 else hart.x register

/-- Writes to `x0` are ignored. -/
def Hart.write (hart : Hart) (register : XReg) (value : Word) : Hart :=
  if register = 0 then hart else {hart with x := Function.update hart.x register value}

/-- Continue at the next instruction. -/
def Hart.next (hart : Hart) : Hart := {hart with pc := hart.pc + 4}

/-- The RV64I instructions of the checked sequences, decoded. Branch offsets are
B-type immediates, relative to the branch itself. -/
inductive Instruction where
  | add (rd rs1 rs2 : XReg)
  | sub (rd rs1 rs2 : XReg)
  | slt (rd rs1 rs2 : XReg)
  | slti (rd rs1 : XReg) (immediate : BitVec 12)
  | blt (rs1 rs2 : XReg) (offset : BitVec 13)
  | bne (rs1 rs2 : XReg) (offset : BitVec 13)
  deriving DecidableEq, Repr

/-- Where a branch goes when taken. -/
def Hart.target (hart : Hart) (offset : BitVec 13) : Word := hart.pc + offset.signExtend 64

def step (hart : Hart) : Instruction → Hart
  | .add rd rs1 rs2 => (hart.write rd (RV64.add (hart.read rs2) (hart.read rs1))).next
  | .sub rd rs1 rs2 => (hart.write rd (RV64.sub (hart.read rs2) (hart.read rs1))).next
  | .slt rd rs1 rs2 => (hart.write rd (RV64.slt (hart.read rs2) (hart.read rs1))).next
  | .slti rd rs1 immediate => (hart.write rd (RV64.slti immediate (hart.read rs1))).next
  | .blt rs1 rs2 offset =>
      if (hart.read rs1).slt (hart.read rs2) then {hart with pc := hart.target offset} else hart.next
  | .bne rs1 rs2 offset =>
      if hart.read rs1 ≠ hart.read rs2 then {hart with pc := hart.target offset} else hart.next

/-- Decoded instructions by address. -/
abbrev Program := Word → Option Instruction

/-- Run `count` instructions, each fetched at the program counter. A missing
instruction ends the run without a state. -/
def run (program : Program) : ℕ → Hart → Option Hart
  | 0, hart => some hart
  | count + 1, hart => (program hart.pc).bind fun instruction => run program count (step hart instruction)

/-- A block of instructions placed at consecutive words from `start`. -/
def Placed (program : Program) (start : Word) (block : List Instruction) : Prop :=
  ∀ index (inside : index < block.length),
    program (start + BitVec.ofNat 64 (4 * index)) = some block[index]

/-- A B-type displacement that the encoding can hold and whose taken branch
stays on a 4-byte instruction boundary (IALIGN = 32, no compressed
instructions): a multiple of 4. B-type immediates encode bits 12 to 1, so an
odd displacement has no encoding; one that is 2 modulo 4 is encodable, but its
taken branch raises an instruction-address-misaligned exception, which the
decoded machine here does not model. -/
def Encodable (offset : BitVec 13) : Prop := offset.toNat % 4 = 0

/-- An instruction address on a 4-byte boundary. -/
def Aligned (address : Word) : Prop := address.toNat % 4 = 0

instance (offset : BitVec 13) : Decidable (Encodable offset) := inferInstanceAs (Decidable (_ = _))
instance (address : Word) : Decidable (Aligned address) := inferInstanceAs (Decidable (_ = _))

/-! ## The checked blocks -/

/-- The four-instruction RV64I block of a checked operation. -/
def block (operation : Checked) (r a b t u : XReg) (offset : BitVec 13) : List Instruction :=
  match operation with
  | .sadd => [.add r a b, .slti t b 0#12, .slt u r a, .bne t u offset]
  | .ssub => [.sub r a b, .slti t b 0#12, .slt u a r, .bne t u offset]

/-- The registers a checked block needs: the result and both flags are real
registers; the result is apart from the operands it is computed from, the
first flag from what the comparison reads, the second flag from the first, and
neither flag overwrites the result. -/
structure Apart (r a b t u : XReg) : Prop where
  result : r ≠ 0
  first : t ≠ 0
  second : u ≠ 0
  resultLeft : r ≠ a
  resultRight : r ≠ b
  firstLeft : t ≠ a
  firstResult : t ≠ r
  secondFirst : u ≠ t
  secondResult : u ≠ r

instance (r a b t u : XReg) : Decidable (Apart r a b t u) :=
  decidable_of_iff (r ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0 ∧ r ≠ a ∧ r ≠ b ∧ t ≠ a ∧ t ≠ r ∧ u ≠ t ∧ u ≠ r)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

private theorem read_write_same (hart : Hart) {register : XReg} (real : register ≠ 0) (value : Word) :
    (hart.write register value).read register = value := by
  simp [Hart.read, Hart.write, real]

private theorem read_write_other (hart : Hart) {register other : XReg} (apart : other ≠ register)
    (value : Word) : (hart.write register value).read other = hart.read other := by
  unfold Hart.read Hart.write
  by_cases zero : register = 0
  · simp [zero]
  · simp [zero, Function.update_of_ne apart]

private theorem read_next (hart : Hart) (register : XReg) : hart.next.read register = hart.read register := rfl

private theorem pc_write (hart : Hart) (register : XReg) (value : Word) :
    (hart.write register value).pc = hart.pc := by
  unfold Hart.write
  split <;> rfl

private theorem fetch (program : Program) (start : Word) (block : List Instruction)
    (placed : Placed program start block) (index : ℕ) (inside : index < block.length) :
    program (start + BitVec.ofNat 64 (4 * index)) = some block[index] :=
  placed index inside

/-- **The checked block on RV64I.** From every hart whose program counter is at
the placed block, four fetched instructions write the wrapped result and
continue at the branch target (twelve bytes past the block's start, plus the
offset) exactly when the operation overflows, and at the next instruction
after the block otherwise. -/
theorem checked_block (operation : Checked) (program : Program) (hart : Hart)
    (r a b t u : XReg) (offset : BitVec 13) (apart : Apart r a b t u)
    (placed : Placed program hart.pc (block operation r a b t u offset)) :
    ∃ after, run program 4 hart = some after ∧
      after.read r = operation.evaluate (hart.read a) (hart.read b) ∧
      after.pc = if operation.overflows (hart.read a) (hart.read b)
        then hart.pc + 12 + offset.signExtend 64 else hart.pc + 16 := by
  have f0 := fetch program hart.pc _ placed 0 (by cases operation <;> simp [block])
  have f1 := fetch program hart.pc _ placed 1 (by cases operation <;> simp [block])
  have f2 := fetch program hart.pc _ placed 2 (by cases operation <;> simp [block])
  have f3 := fetch program hart.pc _ placed 3 (by cases operation <;> simp [block])
  simp only [Nat.mul_zero, BitVec.add_zero] at f0
  cases operation with
  | sadd =>
    simp only [block, List.getElem_cons_zero, List.getElem_cons_succ] at f0 f1 f2 f3
    let h1 := (hart.write r (RV64.add (hart.read b) (hart.read a))).next
    let h2 := (h1.write t (RV64.slti 0#12 (h1.read b))).next
    let h3 := (h2.write u (RV64.slt (h2.read a) (h2.read r))).next
    have p1 : h1.pc = hart.pc + 4 := by simp [h1, Hart.next, pc_write]
    have p2 : h2.pc = hart.pc + 8 := by
      simp only [h2, Hart.next, pc_write, p1]; rw [BitVec.add_assoc]; rfl
    have p3 : h3.pc = hart.pc + 12 := by
      simp only [h3, Hart.next, pc_write, p2]; rw [BitVec.add_assoc]; rfl
    have rA : h1.read a = hart.read a := by
      rw [read_next, read_write_other _ apart.resultLeft.symm]
    have rB : h1.read b = hart.read b := by
      rw [read_next, read_write_other _ apart.resultRight.symm]
    have rR1 : h1.read r = hart.read a + hart.read b := by
      rw [read_next, read_write_same _ apart.result]; rfl
    have rA2 : h2.read a = hart.read a := by
      rw [read_next, read_write_other _ apart.firstLeft.symm, rA]
    have rR2 : h2.read r = hart.read a + hart.read b := by
      rw [read_next, read_write_other _ apart.firstResult.symm, rR1]
    have rT2 : h2.read t = RV64.slti 0#12 (hart.read b) := by
      rw [read_next, read_write_same _ apart.first, rB]
    have rT3 : h3.read t = RV64.slti 0#12 (hart.read b) := by
      rw [read_next, read_write_other _ apart.secondFirst.symm, rT2]
    have rU3 : h3.read u = RV64.slt (hart.read a) (hart.read a + hart.read b) := by
      rw [read_next, read_write_same _ apart.second, rA2, rR2]
    have rR3 : h3.read r = hart.read a + hart.read b := by
      rw [read_next, read_write_other _ apart.secondResult.symm, rR2]
    have s0 : program hart.pc = some (.add r a b) := f0
    have s1 : program h1.pc = some (.slti t b 0#12) := by rw [p1]; exact f1
    have s2 : program h2.pc = some (.slt u r a) := by rw [p2]; exact f2
    have s3 : program h3.pc = some (.bne t u offset) := by rw [p3]; exact f3
    let final := step h3 (.bne t u offset)
    refine ⟨final, ?_, ?_, ?_⟩
    · simp only [run, s0, Option.bind_some]
      change (program h1.pc).bind _ = _
      simp only [s1, Option.bind_some]
      change (program h2.pc).bind _ = _
      simp only [s2, Option.bind_some]
      change (program h3.pc).bind _ = _
      simp only [s3, Option.bind_some]
      rfl
    · simp only [final, step]
      split
      · exact rR3
      · rw [read_next]; exact rR3
    · have decided := sum_flags_differ_iff (hart.read a) (hart.read b)
      simp only [final, step, rT3, rU3]
      simp only [show RV64.add (hart.read b) (hart.read a) = hart.read a + hart.read b from rfl]
        at decided
      by_cases overflow : (hart.read a).saddOverflow (hart.read b) = true
      · have differ := decided.mpr overflow
        simp only [Checked.overflows, overflow, ite_true, differ, ne_eq, not_false_eq_true]
        simp [Hart.target, p3]
      · have same : ¬RV64.slti 0#12 (hart.read b) ≠ RV64.slt (hart.read a) (hart.read a + hart.read b) :=
          fun differ => overflow (decided.mp differ)
        simp only [Checked.overflows, overflow, Bool.false_eq_true, ite_false, same]
        simp only [Hart.next, p3]; rw [BitVec.add_assoc]; rfl
  | ssub =>
    simp only [block, List.getElem_cons_zero, List.getElem_cons_succ] at f0 f1 f2 f3
    let h1 := (hart.write r (RV64.sub (hart.read b) (hart.read a))).next
    let h2 := (h1.write t (RV64.slti 0#12 (h1.read b))).next
    let h3 := (h2.write u (RV64.slt (h2.read r) (h2.read a))).next
    have p1 : h1.pc = hart.pc + 4 := by simp [h1, Hart.next, pc_write]
    have p2 : h2.pc = hart.pc + 8 := by
      simp only [h2, Hart.next, pc_write, p1]; rw [BitVec.add_assoc]; rfl
    have p3 : h3.pc = hart.pc + 12 := by
      simp only [h3, Hart.next, pc_write, p2]; rw [BitVec.add_assoc]; rfl
    have rA : h1.read a = hart.read a := by
      rw [read_next, read_write_other _ apart.resultLeft.symm]
    have rB : h1.read b = hart.read b := by
      rw [read_next, read_write_other _ apart.resultRight.symm]
    have rR1 : h1.read r = hart.read a - hart.read b := by
      rw [read_next, read_write_same _ apart.result]; rfl
    have rA2 : h2.read a = hart.read a := by
      rw [read_next, read_write_other _ apart.firstLeft.symm, rA]
    have rR2 : h2.read r = hart.read a - hart.read b := by
      rw [read_next, read_write_other _ apart.firstResult.symm, rR1]
    have rT2 : h2.read t = RV64.slti 0#12 (hart.read b) := by
      rw [read_next, read_write_same _ apart.first, rB]
    have rT3 : h3.read t = RV64.slti 0#12 (hart.read b) := by
      rw [read_next, read_write_other _ apart.secondFirst.symm, rT2]
    have rU3 : h3.read u = RV64.slt (hart.read a - hart.read b) (hart.read a) := by
      rw [read_next, read_write_same _ apart.second, rA2, rR2]
    have rR3 : h3.read r = hart.read a - hart.read b := by
      rw [read_next, read_write_other _ apart.secondResult.symm, rR2]
    have s0 : program hart.pc = some (.sub r a b) := f0
    have s1 : program h1.pc = some (.slti t b 0#12) := by rw [p1]; exact f1
    have s2 : program h2.pc = some (.slt u a r) := by rw [p2]; exact f2
    have s3 : program h3.pc = some (.bne t u offset) := by rw [p3]; exact f3
    let final := step h3 (.bne t u offset)
    refine ⟨final, ?_, ?_, ?_⟩
    · simp only [run, s0, Option.bind_some]
      change (program h1.pc).bind _ = _
      simp only [s1, Option.bind_some]
      change (program h2.pc).bind _ = _
      simp only [s2, Option.bind_some]
      change (program h3.pc).bind _ = _
      simp only [s3, Option.bind_some]
      rfl
    · simp only [final, step]
      split
      · exact rR3
      · rw [read_next]; exact rR3
    · have decided := difference_flags_differ_iff (hart.read a) (hart.read b)
      simp only [final, step, rT3, rU3]
      simp only [show RV64.sub (hart.read b) (hart.read a) = hart.read a - hart.read b from rfl]
        at decided
      by_cases overflow : (hart.read a).ssubOverflow (hart.read b) = true
      · have differ := decided.mpr overflow
        simp only [Checked.overflows, overflow, ite_true, differ, ne_eq, not_false_eq_true]
        simp [Hart.target, p3]
      · have same : ¬RV64.slti 0#12 (hart.read b) ≠ RV64.slt (hart.read a - hart.read b) (hart.read a) :=
          fun differ => overflow (decided.mp differ)
        simp only [Checked.overflows, overflow, Bool.false_eq_true, ite_false, same]
        simp only [Hart.next, p3]; rw [BitVec.add_assoc]; rfl

/-! ## A realization under a fact: a nonnegative addend -/

/-- With the addend known to be nonnegative, `add r, a, b; blt r, a, overflow`
decides overflow of the sum. -/
def nonnegativeBlock (r a b : XReg) (offset : BitVec 13) : List Instruction :=
  [.add r a b, .blt r a offset]

/-- **Two instructions suffice under the fact.** When the second operand is
nonnegative, the placed two-instruction block writes the wrapped sum and
branches exactly on signed overflow. -/
theorem nonnegative_block (program : Program) (hart : Hart) (r a b : XReg) (offset : BitVec 13)
    (real : r ≠ 0) (left : r ≠ a) (placed : Placed program hart.pc (nonnegativeBlock r a b offset))
    (nonnegative : (hart.read b).slt 0#64 = false) :
    ∃ after, run program 2 hart = some after ∧
      after.read r = hart.read a + hart.read b ∧
      after.pc = if (hart.read a).saddOverflow (hart.read b)
        then hart.pc + 4 + offset.signExtend 64 else hart.pc + 8 := by
  have f0 := fetch program hart.pc _ placed 0 (by simp [nonnegativeBlock])
  have f1 := fetch program hart.pc _ placed 1 (by simp [nonnegativeBlock])
  simp only [nonnegativeBlock, Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
    List.getElem_cons_succ] at f0 f1
  let h1 := (hart.write r (RV64.add (hart.read b) (hart.read a))).next
  have p1 : h1.pc = hart.pc + 4 := by simp [h1, Hart.next, pc_write]
  have rR : h1.read r = hart.read a + hart.read b := by
    rw [read_next, read_write_same _ real]; rfl
  have rA : h1.read a = hart.read a := by
    rw [read_next, read_write_other _ left.symm]
  have s1 : program h1.pc = some (.blt r a offset) := by rw [p1]; exact f1
  refine ⟨step h1 (.blt r a offset), ?_, ?_, ?_⟩
  · simp only [run, f0, Option.bind_some]
    change (program h1.pc).bind _ = _
    simp only [s1, Option.bind_some]
    rfl
  · simp only [step]
    split
    · exact rR
    · rw [read_next]; exact rR
  · simp only [step, rR, rA, saddOverflow_of_nonnegative _ _ nonnegative]
    split
    · simp [Hart.target, p1]
    · simp only [Hart.next, p1]; rw [BitVec.add_assoc]; rfl

namespace Controls

/-- The sum block at `0x1000`: result `x5`, operands `x10` and `x11`, flags `x6`
and `x7`, branch offset 64. -/
def sumProgram : Program := fun address =>
  if address = 0x1000 then some (.add 5 10 11)
  else if address = 0x1004 then some (.slti 6 11 0#12)
  else if address = 0x1008 then some (.slt 7 5 10)
  else if address = 0x100c then some (.bne 6 7 64#13)
  else none

/-- The difference block at `0x1000` with the same registers and offset. -/
def differenceProgram : Program := fun address =>
  if address = 0x1000 then some (.sub 5 10 11)
  else if address = 0x1004 then some (.slti 6 11 0#12)
  else if address = 0x1008 then some (.slt 7 10 5)
  else if address = 0x100c then some (.bne 6 7 64#13)
  else none

/-- The sum block with branch offset 2: encodable, but its taken branch is misaligned. -/
def halfwordProgram : Program := fun address =>
  if address = 0x1000 then some (.add 5 10 11)
  else if address = 0x1004 then some (.slti 6 11 0#12)
  else if address = 0x1008 then some (.slt 7 5 10)
  else if address = 0x100c then some (.bne 6 7 2#13)
  else none

/-- The same block with its result written over the left operand. -/
def aliasedProgram : Program := fun address =>
  if address = 0x1000 then some (.add 10 10 11)
  else if address = 0x1004 then some (.slti 6 11 0#12)
  else if address = 0x1008 then some (.slt 7 10 10)
  else if address = 0x100c then some (.bne 6 7 64#13)
  else none

def operands (left right : Word) : Hart :=
  ⟨fun register => if register = 10 then left else if register = 11 then right else 0, 0x1000⟩

theorem sum_placed : Placed sumProgram 0x1000 (block .sadd 5 10 11 6 7 64#13) := by
  intro index inside
  have small : index < 4 := by simpa [block] using inside
  rcases index with _ | _ | _ | _ | index
  · decide +revert
  · decide +revert
  · decide +revert
  · decide +revert
  · omega

theorem difference_placed : Placed differenceProgram 0x1000 (block .ssub 5 10 11 6 7 64#13) := by
  intro index inside
  have small : index < 4 := by simpa [block] using inside
  rcases index with _ | _ | _ | _ | index
  · decide +revert
  · decide +revert
  · decide +revert
  · decide +revert
  · omega

theorem sum_registers : Apart 5 10 11 6 7 := by decide

/-- The decoded machine takes a branch to a halfword: with offset 2 the
overflow edge is `0x100e`. The contract excludes it, and an odd offset, which
has no B-type encoding. -/
theorem halfword_branch_excluded :
    (run halfwordProgram 4 (operands 0x7fffffffffffffff 1)).map (fun hart => hart.pc) = some 0x100e ∧
      ¬Encodable 2#13 ∧ ¬Encodable 1#13 ∧ Encodable 64#13 ∧ Aligned 0x1000 := by
  decide

/-- `INT64_MAX + 1` writes `INT64_MIN` and takes the branch to `0x100c + 64`. -/
theorem maximum_plus_one_branches :
    (run sumProgram 4 (operands 0x7fffffffffffffff 1)).map (fun hart => (hart.read 5, hart.pc)) =
      some (0x8000000000000000, 0x104c) := by decide

/-- `-1 + 1` wraps as an unsigned sum, fits as a signed sum, and continues after the block. -/
theorem unsigned_wrap_continues :
    (run sumProgram 4 (operands 0xffffffffffffffff 1)).map (fun hart => (hart.read 5, hart.pc)) =
      some (0, 0x1010) := by decide

/-- `INT64_MIN + INT64_MIN` overflows downward and branches. -/
theorem minimum_plus_minimum_branches :
    (run sumProgram 4 (operands 0x8000000000000000 0x8000000000000000)).map
      (fun hart => (hart.read 5, hart.pc)) = some (0, 0x104c) := by decide

/-- The general theorem specializes to the placed block. -/
example (left right : Word) :
    ∃ after, run sumProgram 4 (operands left right) = some after ∧
      after.read 5 = Checked.sadd.evaluate ((operands left right).read 10) ((operands left right).read 11) :=
  let ⟨after, ran, written, _⟩ :=
    checked_block .sadd sumProgram (operands left right) 5 10 11 6 7 64#13 sum_registers sum_placed
  ⟨after, ran, written⟩

/-- A result written over the left operand hides an overflow: `INT64_MAX + 1`
continues after the block, because the comparison then reads the sum twice. -/
theorem aliased_result_hides_overflow :
    (0x7fffffffffffffff#64).saddOverflow 1 = true ∧
      (run aliasedProgram 4 (operands 0x7fffffffffffffff 1)).map (fun hart => hart.pc) = some 0x1010 ∧
      ¬Apart 10 10 11 6 7 := by decide

end Controls

end Mettapedia.Machines.TIsa.RV64Checked
