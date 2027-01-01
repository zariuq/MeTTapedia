module

public import Mettapedia.Machines.TIsa.Funded.Correspondence

/-!
# Round trips for the scalar and memory fields

The printer is partial on an uninitialized type. The reader bounds
the shift amount and extraction fields by their storage width.
Instruction typing and data-dependent checks are separate from these
structural limits. In particular a field can be printable while the
requested shift is too wide to execute.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Extended.Codec

open SourceSyntax Regions
open Algorithms.MeTTa.Simple.Parser (SExpr)
open BinaryOperand (natural_atom reg_atom word_atom u32_atom)
open WordOperation (displacement_exact width_exact region_exact)

def Fits : Instr → Prop
  | .shift _ t _ _ k => t ≠ .uninit ∧ k < 256
  | .extract t _ _ lo len => t ≠ .uninit ∧ lo < 256 ∧ len < 256
  | .immediate t .. | .move t .. | .binary _ t .. | .compare _ t .. | .select t ..
  | .load t .. | .loadFrame t .. => t ≠ .uninit
  | .checked .. | .address .. | .store .. => True

theorem type_round {t : TypeTag} (ok : t ≠ .uninit) :
    ∃ a, typeName? t = some a ∧ type? a = some t := by
  cases t <;> first | contradiction | exact ⟨_,rfl,rfl⟩

theorem bounded_round {n : ℕ} (a : Fin n) : bounded? n (atom a.val) = some a := by
  simp [bounded?,natural_atom,a.isLt]

theorem plain_round (b : Binary) : bin? (.atom (binName b)) = some b ∧
    checked? (.atom (binName b)) = none := by cases b <;> exact ⟨rfl,rfl⟩

theorem checked_round (c : Checked) : checked? (.atom (checkedName c)) = some c := by
  cases c <;> rfl

theorem shift_round (s : Shift) : shift? (.atom (shiftName s)) = some s := by cases s <;> rfl

theorem compare_round (c : Comparison) : cond? (.atom (condName c)) = some c := by cases c <;> rfl

theorem arg_round (a : Operand) : operand? (encodeOperand a) = some a := by
  cases a <;> simp [encodeOperand,operand?,reg_atom,word_atom]

theorem index_round (i : Option Reg) : index? (encodeIndex i) = some i := by
  cases i <;> simp [encodeIndex,index?,reg_atom]

theorem status_round (tag : ExitStatus) : outcome? (atom tag.word.toNat) = some tag := by
  simp only [outcome?,natural_atom,bind,Option.bind]
  cases tag <;> rfl

theorem region_round (r : RegionDecl) : regionDecl? (encodeRegion r) = some r := by
  have mode (x : Mode) : mode? (atom x.number) = some x := by
    simp only [mode?,natural_atom,bind,Option.bind]
    cases x <;> rfl
  simp [regionDecl?,encodeRegion,mode,u32_atom]

theorem entry_round (r : EntryReg) (typed : r.ty ≠ .uninit) :
    ∃ x, encodeEntry r = some x ∧ entry? x = some r := by
  obtain ⟨a,p,q⟩ := type_round typed
  simp [encodeEntry,p,entry?,q,reg_atom,region_exact]

/-- Every printable base operation gets its own interpretation before
an extra operation can be considered. -/
theorem base_round (i : Instr) (ok : Fits i) :
    ∃ raw, encodeInstr i = some raw ∧
      BinaryOperand.decode .sexpr raw = none ∧ instr? raw = some i := by
  cases i with
  | shift o t dst x k =>
    obtain ⟨a,p,q⟩ := type_round ok.1
    have h : k < 256 := ok.2
    simp [encodeInstr,p,BinaryOperand.decode,instr?,shift_round,q,reg_atom,natural_atom,h]
  | extract t dst x l n =>
    obtain ⟨a,p,q⟩ := type_round ok.1
    have h : l < 256 ∧ n < 256 := ok.2
    simp [encodeInstr,p,BinaryOperand.decode,instr?,q,reg_atom,natural_atom,h.1,h.2]
  | address =>
    simp [encodeInstr,BinaryOperand.decode,instr?,reg_atom,region_exact,index_round,
      bounded_round,displacement_exact]
  | store =>
    simp [encodeInstr,BinaryOperand.decode,instr?,width_exact,region_exact,reg_atom,displacement_exact]
  | checked op =>
    simp [encodeInstr,BinaryOperand.decode,instr?,checked_round,type?,reg_atom]
  | _ =>
    simp only [Fits] at ok
    obtain ⟨a,p,q⟩ := type_round ok
    simp [encodeInstr,p,BinaryOperand.decode,instr?,q,reg_atom,word_atom,(plain_round _).1,
      (plain_round _).2,compare_round,arg_round,region_exact,bounded_round,width_exact,
      displacement_exact]

end Mettapedia.Machines.TIsa.FundedLoop.Extended.Codec
