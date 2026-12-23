module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes

/-!
# Widths of simultaneous binders at a judgment use

One field declaration covers every positive width. Retain the block
as such, including its boundary, alongside the local telescope used
for checking the body. Two consecutive unary abstractions cannot
supply an explicitly grouped binder. The type of a local telescope
depends on the shape alone, independently of names and operands.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr Pattern)
open InductiveSyntax (Term)
open JudgmentTelescopes (simple)
open LbnfDecode (Decode)

/-- Ordinary slots consume one layer when a later block still has
to be located. The terminal part has no further variadic domain. -/
inductive Shape where
  | done
  | single (inside : Shape)
  | block (width : Nat) (inside : Shape)
  deriving DecidableEq, Repr

def varying : TypeExpr → Bool
  | .arrow (.multiBinder _) _ => true
  | .arrow _ r => varying r
  | _ => false

def namesFit (k : Nat) (ns : List String) : Bool :=
  0 < k && (ns.isEmpty || ns.length == k)

def unary : Pattern → Option Pattern
  | .lambda _ p => some p
  | .multiLambda 1 ns p => if namesFit 1 ns then some p else none
  | _ => none

def shape : TypeExpr → Pattern → Option Shape
  | .arrow (.multiBinder _) r,p =>
    match p with
    | .multiLambda k ns b =>
      if namesFit k ns then (shape r b).map (.block k) else none
    | _ => none
  | .arrow _ r,p =>
    if varying r then (unary p).bind fun b => (shape r b).map .single else some .done
  | _,_ => some .done

def arrows (a : Term) (b : Term) : Nat → Term
  | 0 => b
  | n+1 => .arrow a (arrows a b n)

/-- Construct the checking telescope only after the widths are known. -/
def specialize : TypeExpr → Shape → Decode Term
  | t,.done => simple t
  | .arrow a r,.single q => return .arrow (← simple a) (← specialize r q)
  | .arrow (.multiBinder a) r,.block (k+1) q =>
    return arrows (← simple a) (← specialize r q) (k+1)
  | _,_ => throw "unmatched binder shape in judgment field"

theorem block_iff (a r : TypeExpr) (k n : Nat) (ns : List String) (p : Pattern) (q : Shape) :
    shape (.arrow (.multiBinder a) r) (.multiLambda k ns p) = some (.block n q) ↔
      0 < k ∧ (ns = [] ∨ ns.length = k) ∧ k = n ∧ shape r p = some q := by
  simp [shape,namesFit,Option.map_eq_some_iff,and_assoc]
  exact fun _ _ => and_comm

theorem single_rejected (a r : TypeExpr) (nm : Option String) (p : Pattern) :
    shape (.arrow (.multiBinder a) r) (.lambda nm p) = none := by simp [shape]

theorem every_width (a b : String) (k : Nat) (ns : List String)
    (arity : ns = [] ∨ ns.length = k+1) (p : Pattern) :
    let t := TypeExpr.arrow (.multiBinder (.base a)) (.base b)
    shape t (.multiLambda (k+1) ns p) = some (.block (k+1) .done) ∧
      specialize t (.block (k+1) .done) = .ok (arrows (.name a) (.name b) (k+1)) := by
  exact ⟨(block_iff ..).mpr ⟨Nat.succ_pos _,arity,rfl,rfl⟩,rfl⟩

theorem widths_distinct (a b : Term) (k m : Nat) :
    arrows a b k = arrows a b m ↔ k = m := by
  have size (i : Nat) : sizeOf (arrows a b i) = sizeOf b + i * (1 + sizeOf a) := by
    induction i with
    | zero => simp [arrows]
    | succ i h => simp [arrows,Nat.succ_mul,h];omega
  refine ⟨fun h => ?_,by rintro rfl;rfl⟩
  have eq := congrArg sizeOf h
  rw [size,size] at eq
  exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel eq)

end Mettapedia.GSLT.LanguageDef.ModuleSource.Variadic
