module

public import Mettapedia.Machines.TIsa.Funded.Fields

/-!
# Every word program in range has a spelling

The input criterion is structural. No premise asserts acceptance by
the reader. The argument works for an open vocabulary whose extra
generators have disjoint spellings. Region and entry lists retain
their order, including repeated declarations. Whether an entry or a
run is admissible is a further question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Extended.Codec

open SourceSyntax Regions
open Algorithms.MeTTa.Simple.Parser (SExpr)
open BinaryOperand (reg_atom u32_atom)

variable {E : Type}

/-- Exactly the bounds needed for writing fields. Tail permission is
checked independently at the root of a program. -/
inductive Fields : Form E → Prop
  | skip : Fields .skip
  | word (i : Instr) (inRange : Fits i) : Fields (.instruction i.toStore)
  | target (e : E) : Fields (extra (.target e))
  | constant (op : BinaryOperand.Op) (d x : Reg) (k : Word)
      (named : BinaryOperand.typeField op ≠ .uninit) : Fields (literal op d x k)
  | leave : Fields (extra .leave)
  | seq {x y} : Fields x → Fields y → Fields (.seq x y)
  | branch (c : Reg) {x y} : Fields x → Fields y → Fields (.branch c x y)
  | counted (i n : Reg) (cap : BitVec 32) {x} : Fields x → Fields (.counted i n cap x)
  | early (i n c : Reg) (cap : BitVec 32) {x} : Fields x → Fields (.early i n c cap x)
  | loop (g : Funding.Grade) {x y} : Fields x → Fields y → Fields (funded g x y)
  | pay (u : BitVec 32) : Fields (.fund u)
  | ret (tag : ExitStatus) (r : Reg) : Fields (.ret tag r)

variable (v : Vocabulary E)

theorem write_word (i : Instr) (h : Fits i) :
    ∃ raw, encode v (.instruction i.toStore) = some raw ∧
      decode v raw = some (.instruction i.toStore) := by
  obtain ⟨e,given,absent,found⟩ := base_round i h
  refine ⟨.list [.atom "TInstr",e],?_,?_⟩
  · cases i <;> simp only [Instruction.toStore,encode,Instruction.view,given] <;> rfl
  · simp [decode,readInstruction,absent,found]

theorem write_constant (op : BinaryOperand.Op) (d x : Reg) (k : Word)
    (named : BinaryOperand.typeField op ≠ .uninit) :
    ∃ raw, encode v (literal op d x k) = some raw ∧
      decode v raw = some (literal op d x k) := by
  obtain ⟨ty,tag,_⟩ := type_round named
  let c : BinaryOperand.LiteralOp := ⟨op,d,x,k⟩
  have printed : ∃ t, BinaryOperand.encode .sexpr c = some t := by
    simp [BinaryOperand.encode,c,tag]
  obtain ⟨t,h⟩ := printed
  refine ⟨_,?_,literal_exact v c h⟩
  simp only [literal,extra,encode,Instruction.view]
  rw [h]; rfl

theorem form_round {s : Form E} (ok : Fields s) :
    ∃ t, encode v s = some t ∧ decode v t = some s := by
  induction ok with
  | skip => exact ⟨_,by rw [encode],by rw [decode]⟩
  | word i h => exact write_word v i h
  | target e =>
    refine ⟨_,?_,new_exact v e⟩
    simp [extra,encode,Instruction.view]
  | constant op d x k h => exact write_constant v op d x k h
  | leave => simp [extra,encode,decode]
  | seq _ _ a b | branch _ _ _ a b =>
    obtain ⟨x,em,read⟩ := a
    obtain ⟨y,em',read'⟩ := b
    simp [encode,em,em',decode,read,read',reg_atom]
  | counted _ _ _ _ a | early _ _ _ _ _ a =>
    obtain ⟨x,em,read⟩ := a
    simp [encode,em,decode,read,reg_atom,u32_atom]
  | loop g _ _ a b =>
    obtain ⟨x,em,read⟩ := a
    obtain ⟨y,em',read'⟩ := b
    refine ⟨_,?_,loop_exact v g read read'⟩
    simp [funded,extra,encode,em,em']
  | pay => simp [encode,encodeStmt,decode,u32_atom]
  | ret => simp [encode,encodeStmt,decode,status_round,reg_atom]

theorem regions (rs : List RegionDecl) :
    (rs.map encodeRegion).mapM regionDecl? = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [List.mapM_cons,region_round,ih]

theorem entries (xs : List EntryReg) (typed : ∀ i ∈ xs, i.ty ≠ .uninit) :
    ∃ raw, xs.mapM encodeEntry = some raw ∧ raw.mapM entry? = some xs := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,m,n⟩ := entry_round x (typed x List.mem_cons_self)
    obtain ⟨b,h,g⟩ := ih (fun i hi => typed i (List.mem_cons_of_mem _ hi))
    exact ⟨a::b,by simp [List.mapM_cons,m,h],by simp [List.mapM_cons,n,g]⟩

structure InRange (prog : Extended.Program E) : Prop where
  regions : prog.regions.length ≤ 9
  typed : ∀ i ∈ prog.entry, i.ty ≠ .uninit
  fields : Fields prog.body
  exits : wellScoped false prog.body = true

theorem program_round {p : Extended.Program E} (ok : InRange p) :
    ∃ raw, emit v p = some raw ∧ accept v raw = some p := by
  obtain ⟨body,written,decoded⟩ := form_round v ok.fields
  obtain ⟨args,e,r⟩ := entries p.entry ok.typed
  have rs := regions p.regions
  simp at rs
  simp [emit,e,written,accept,ok.regions,decoded,ok.exits,rs,r]

theorem injective {p q : Extended.Program E} (a : InRange p) (b : InRange q)
    (same : emit v p = emit v q) : p = q := by
  obtain ⟨x,written,read⟩ := program_round v a
  obtain ⟨y,written',read'⟩ := program_round v b
  rw [written,written'] at same
  cases Option.some.inj same
  exact Option.some.inj (read.symm.trans read')

end Mettapedia.Machines.TIsa.FundedLoop.Extended.Codec
