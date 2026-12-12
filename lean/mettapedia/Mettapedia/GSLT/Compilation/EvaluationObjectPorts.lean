module

public import Mettapedia.GSLT.Compilation.PositionedEvaluationRunner
public import Mettapedia.GSLT.Compilation.RootRewritesOnTheStep

/-! # Operand access in the actual GSLT object rows

A constructor is encoded by a tag, a name and a list of encoded arguments.
Opening its argument list requires checking the constructor tag. The other
pattern forms can be matched or moved whole at this evaluation boundary.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationObjectPorts
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.Metagraph (Path part? replace?)
open EvaluationMetagraphValues (tree trees trees_eq)
open RootRewritesOnTheStep (encode encodeList)

def read (s : Pattern) : Path → Option Pattern
  | [] => some s
  | i::ps => match s with
    | .apply _ args => args[i]?.bind (fun a => read a ps)
    | _ => none

def put (s : Pattern) (p : Path) (v : Pattern) : Option Pattern :=
  match p,s with
  | [],_ => some v
  | i::ps,.apply c args => do
    let a ← args[i]?
    let b ← put a ps v
    return .apply c (args.set i b)
  | _::_,_ => none

theorem put_isSome (s v : Pattern) (p : Path) : (put s p v).isSome = (read s p).isSome := by
  induction p generalizing s with
  | nil => rfl
  | cons i ps ih =>
    cases s <;> try rfl
    case apply c xs =>
      simp only [put,read]
      cases xs[i]? with
      | none => rfl
      | some a =>
        simp only [Option.bind_eq_bind,Option.bind_some]
        cases get : put a ps v <;> simpa [get] using ih a

theorem tree_read (s : Pattern) (p : Path) :
    part? (tree s) p = (read s p).map tree := by
  induction p generalizing s with
  | nil => rfl
  | cons i ps ih =>
    cases s <;> try rfl
    case apply c args =>
      simp only [tree,part?,read,trees_eq,List.getElem?_map]
      cases at_ : args[i]? with
      | none => rfl
      | some a => exact ih a

theorem tree_put (s v : Pattern) (p : Path) :
    replace? (tree s) p (tree v) = (put s p v).map tree := by
  induction p generalizing s with
  | nil => rfl
  | cons i ps ih =>
    cases s <;> try rfl
    case apply c args =>
      simp only [tree,replace?,put,trees_eq,List.getElem?_map]
      cases at_ : args[i]? with
      | none => rfl
      | some a =>
        simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,ih]
        cases put a ps v <;> simp [tree,trees_eq]

def entry? (list : Expr) : Nat → Option Expr
  | 0 => match list with | .app a _ => some a | _ => none
  | i+1 => match list with | .app _ more => entry? more i | _ => none

def update? (list : Expr) (value : Expr) : Nat → Option Expr
  | 0 => match list with | .app _ more => some (.app value more) | _ => none
  | i+1 => match list with | .app a more => (update? more value i).map (.app a) | _ => none

theorem list_read (xs : List Pattern) (i : Nat) :
    entry? (encodeList xs) i = xs[i]?.map encode := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih => cases i with | zero => rfl | succ i => exact ih i

theorem list_put (xs : List Pattern) (v : Pattern) (i : Nat) :
    update? (encodeList xs) (encode v) i = xs[i]?.map (fun _ => encodeList (xs.set i v)) := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [encodeList,update?,ih,List.getElem?_cons_succ,List.set_cons_succ]
      cases xs[i]? <;> rfl

def readRow (s : Expr) : Path → Option Expr
  | [] => some s
  | i::ps => match s with
    | .app (.sym 2) (.app (.sym _) args) => (entry? args i).bind (fun a => readRow a ps)
    | _ => none

def putRow (s : Expr) (p : Path) (v : Expr) : Option Expr :=
  match p,s with
  | [],_ => some v
  | i::ps,.app (.sym 2) (.app (.sym c) args) => do
    let a ← entry? args i
    let b ← putRow a ps v
    let rebuilt ← update? args b i
    return .app (.sym 2) (.app (.sym c) rebuilt)
  | _::_,_ => none

theorem row_read (s : Pattern) (p : Path) : readRow (encode s) p = (read s p).map encode := by
  induction p generalizing s with
  | nil => rfl
  | cons i ps ih =>
    cases s <;> try rfl
    case apply c args =>
      simp only [encode,readRow,read,list_read]
      cases args[i]? with | none => rfl | some a => exact ih a

theorem row_put (s v : Pattern) (p : Path) : putRow (encode s) p (encode v) = (put s p v).map encode := by
  induction p generalizing s with
  | nil => rfl
  | cons i ps ih =>
    cases s <;> try rfl
    case apply c args =>
      simp only [encode,putRow,put,list_read]
      cases at_ : args[i]? with
      | none => rfl
      | some a =>
        simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,ih]
        cases h : put a ps v with
        | none => rfl
        | some b =>
          simp [list_put,at_,encode]

/-- Every legal position denotes the same observation on the direct
metagraph and on the object syntax used by the compiled rules. -/
theorem read_agrees (s t : Pattern) (p : Path) :
    readRow (encode s) p = some (encode t) ↔ part? (tree s) p = some (tree t) := by
  rw [row_read,tree_read]
  cases read s p <;> simp [RootRewritesOnTheStep.encode_injective.eq_iff,EvaluationMetagraphValues.tree_injective.eq_iff]

end Mettapedia.GSLT.Compilation.EvaluationObjectPorts
