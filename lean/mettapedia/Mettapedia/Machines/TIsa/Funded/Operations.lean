module

public import Mettapedia.Machines.TIsa.SignedOperations
public import Mettapedia.Machines.TIsa.Funded.LiteralStore
public import Mettapedia.Machines.TIsa.BinaryOperandCodec
public import Std.Data.String.ToInt

/-!
# Combining operations at one word profile

The signed operations and immediate stores have different effects.
Only their control interface needs to agree. A sum of two families
has a lowering without any joint hypotheses about their registers.
The word reader recognizes both in the same nested program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.Regions

open SourceSyntax SignedArithmetic
open Algorithms.MeTTa.Simple.Parser (SExpr)

def Lowering.Family.sum {A B : Type} {h : Word} (left : Lowering.Family A h)
    (right : Lowering.Family B h) : Lowering.Family (A ⊕ B) h where
  operation := Sum.elim left.operation right.operation
  realize
    | .inl a => left.realize a
    | .inr b => right.realize b

abbrev WordOperation := SignedArithmetic.Command ⊕ LiteralStore

namespace WordOperation

def stores (halt : Word) : Lowering.Family LiteralStore halt :=
  ⟨LiteralStore.block,fun op => op.lower halt⟩

def family (halt : Word) : Lowering.Family WordOperation halt :=
  (SignedArithmetic.family halt).sum (stores halt)

def binName : Op → String
  | .multiply => "BinSMulChk"
  | .quotient _ => "BinSDiv"
  | .remainder _ => "BinSRem"

def result : Op → ResultType
  | .multiply => .u64
  | .quotient t | .remainder t => t

def tag : ResultType → SExpr
  | .u64 => .atom "TyU64"
  | .u32z => .atom "TyU32Z"
  | .i32s => .atom "TyI32S"

theorem tag_agrees (t : ResultType) : typeName? t.tag = some (tag t) := by
  cases t <;> rfl

def signed? (name ty : SExpr) : Option Op := do
  let t ← match ← type? ty with
    | .u64 => some ResultType.u64
    | .u32z => some .u32z
    | .i32s => some .i32s
    | _ => none
  match name with
  | .atom "BinSMulChk" => if t = .u64 then some .multiply else none
  | .atom "BinSDiv" => some (.quotient t)
  | .atom "BinSRem" => some (.remainder t)
  | _ => none

def binary (style : BinaryOperand.Style) (c : Command) : SExpr :=
  let make (name : String) (rhs : SExpr) := SExpr.list
    [.atom name,.atom (binName c.op),tag (result c.op),atom c.dst.val,atom c.left.val,rhs]
  match c.right with
  | .register r => make "TBin" (atom r.val)
  | .immediate v => make "TBinImm" (BinaryOperand.field style v)

def command? (style : BinaryOperand.Style) : SExpr → Option Command
  | .list [.atom "TBin",op,t,d,x,y] => do
    pure ⟨← signed? op t,← reg? d,← reg? x,.register (← reg? y)⟩
  | .list [.atom "TBinImm",op,t,d,x,y] => do
    pure ⟨← signed? op t,← reg? d,← reg? x,.immediate (← BinaryOperand.field? style y)⟩
  | _ => none

def encode : WordOperation → SExpr
  | .inl c => binary .sexpr c
  | .inr s => .list [.atom "TStoreImm",atom s.width.bytes,atom s.region.val,atom s.pointer.val,
      .atom s.displacement.toInt.repr,atom s.value.toNat]

def decode : SExpr → Option WordOperation
  | .list [.atom "TStoreImm",w,r,p,disp,k] => do
    pure (.inr ⟨← width? w,← region? r,← reg? p,← displacement? disp,← word? k⟩)
  | raw => (command? .sexpr raw).map Sum.inl

theorem signed_exact (op : Op) :
    signed? (.atom (binName op)) (tag (result op)) = some op := by
  cases op with
  | multiply => rfl
  | quotient t | remainder t => cases t <;> rfl

theorem binary_exact (style : BinaryOperand.Style) (c : Command) :
    command? style (binary style c) = some c := by
  obtain ⟨op,d,x,r⟩ := c
  cases r <;> simp [binary,command?,signed_exact,BinaryOperand.reg_atom,BinaryOperand.field_exact]

theorem displacement_exact (d : BitVec 32) :
    displacement? (.atom d.toInt.repr) = some d := by
  have ok : -(2^31 : Int) ≤ d.toInt ∧ d.toInt < 2^31 :=
    ⟨BitVec.le_toInt d,BitVec.toInt_lt⟩
  simp only [displacement?,Int.toInt?_repr,bind,Option.bind,ite_eq_left ok,BitVec.ofInt_toInt]

theorem width_exact (w : Width) : width? (atom w.bytes) = some w := by
  cases w <;> simp [width?,Width.bytes,BinaryOperand.natural_atom]

theorem region_exact (r : Region) : region? (atom r.val) = some r := by
  simp [region?,bounded?,BinaryOperand.natural_atom,r.isLt]

theorem decoded (op : WordOperation) : decode (encode op) = some op := by
  cases op with
  | inl c =>
    suffices h : decode (binary .sexpr c) = (command? .sexpr (binary .sexpr c)).map Sum.inl by
      rw [encode,h,binary_exact]; rfl
    cases right : c.right <;> simp only [binary,right] <;> rfl
  | inr s => simp [encode,decode,width_exact,region_exact,BinaryOperand.reg_atom,
      displacement_exact,BinaryOperand.word_atom]

theorem distinct (op : WordOperation) :
    BinaryOperand.decode .sexpr (encode op) = none ∧ instr? (encode op) = none := by
  cases op with
  | inl c =>
    obtain ⟨op,d,x,r⟩ := c
    cases r <;> cases op with
    | multiply => exact ⟨rfl,rfl⟩
    | quotient t | remainder t => cases t <;> exact ⟨rfl,rfl⟩
  | inr => exact ⟨rfl,rfl⟩

end WordOperation
end Mettapedia.Machines.TIsa.FundedLoop.Regions
