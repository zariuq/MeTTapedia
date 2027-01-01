module

public import Mettapedia.Machines.TIsa.BinaryOperand
public import Mettapedia.Machines.TIsa.SourceSyntaxCodec
public import Std.Data.String.ToNat

/-!
# Immediate operands at the structural boundary

A literal and a register number of the same magnitude have different
constructors. Both spellings of the literal field, a decimal atom and
the parenthesized word form, retain all 64 bits. Checked arithmetic
requires the U64 tag. The original source component still handles TBin.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.BinaryOperand

open SourceSyntax
open Algorithms.MeTTa.Simple.Parser (SExpr)

inductive Style where
  | sexpr
  | hol
  deriving DecidableEq

def field (style : Style) (k : Word) : SExpr :=
  match style with
  | .sexpr => atom k.toNat
  | .hol => .list [.atom "word", atom k.toNat]

def field? : Style → SExpr → Option Word
  | .sexpr, e => word? e
  | .hol, .list [.atom "word", k] => word? k
  | .hol, _ => none

def opField : Op → String
  | .plain op _ => binName op
  | .checked op => checkedName op

def typeField : Op → TypeTag
  | .plain _ ty => ty
  | .checked _ => .u64

def operation? (op ty : SExpr) : Option Op := do
  let t ← type? ty
  match checked? op with
  | some c => if t = .u64 then some (.checked c) else none
  | none => pure (.plain (← bin? op) t)

structure LiteralOp where
  operation : Op
  dst : Reg
  left : Reg
  constant : Word
  deriving DecidableEq, Repr

def encode (style : Style) (x : LiteralOp) : Option SExpr := do
  let tag ← typeName? (typeField x.operation)
  pure (.list [.atom "TBinImm", .atom (opField x.operation), tag,
    atom x.dst.val, atom x.left.val, field style x.constant])

def decode (style : Style) : SExpr → Option LiteralOp
  | .list [.atom "TBinImm", op, ty, dst, left, k] => do
    pure ⟨← operation? op ty, ← reg? dst, ← reg? left, ← field? style k⟩
  | _ => none

theorem natural_atom (n : ℕ) : natural? (atom n) = some n :=
  Nat.toNat?_repr n

theorem reg_atom (r : Reg) : reg? (atom r.val) = some r := by
  simp [reg?,bounded?,natural_atom,r.isLt]

theorem word_atom (k : Word) : word? (atom k.toNat) = some k := by
  simp [word?,natural_atom,k.isLt]

theorem u32_atom (k : BitVec 32) : u32? (atom k.toNat) = some k := by
  simp [u32?,natural_atom,k.isLt]

theorem field_exact (style : Style) (k : Word) : field? style (field style k) = some k := by
  cases style <;> exact word_atom k

theorem op_exact (op : Op) {tag : SExpr} (name : typeName? (typeField op) = some tag) :
    operation? (.atom (opField op)) tag = some op := by
  cases op with
  | checked c => cases c <;> cases name <;> rfl
  | plain o ty =>
    cases ty <;> cases o <;> cases name <;> rfl

theorem exact_literal (style : Style) (x : LiteralOp) {raw : SExpr}
    (printed : encode style x = some raw) : decode style raw = some x := by
  unfold encode at printed
  cases name : typeName? (typeField x.operation) with
  | none => simp [name] at printed
  | some tag =>
    simp [name] at printed
    subst raw
    simp [decode,op_exact _ name,reg_atom,field_exact]

theorem no_register_alias (style : Style) (op ty dst left x : SExpr) :
    decode style (.list [.atom "TBin",op,ty,dst,left,x]) = none := by
  cases style <;> rfl

end Mettapedia.Machines.TIsa.BinaryOperand
