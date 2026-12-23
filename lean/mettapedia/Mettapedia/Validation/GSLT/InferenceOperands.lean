module

public import Mettapedia.Tools.Formats.GSLT.ModuleTree
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawPositions
public import Mettapedia.GSLT.Compilation.Correctness.FormationLawApplications
public import Mettapedia.GSLT.Compilation.Correctness.CollectionNotation

/-!
# Reading operands of a judgment receipt

A collection operator applied to a sequence of fields prints the name
of the operator as its head. Recover the collection field from that
declaration. An anonymous collection instead declares its kind in the
head. Slots introduced by a binder are counted from the innermost one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.InferenceReceipt

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL Syntax
open LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom Runtime.parseProgram)

def natural : Atom → Decode Nat
  | .gnd (.int n) => if n < 0 then throw "negative position" else return n.toNat
  | _ => throw "expected a position"

def name : Atom → Decode String
  | .sym n | .gnd (.str n) => return n
  | _ => throw "a label must be a name"

def kind : String → Decode CollType
  | "Vec" => return .vec
  | "HashSet" => return .hashSet
  | "HashBag" => return .hashBag
  | _ => throw "unknown collection family"

def typeOf : Atom → Decode TypeExpr
  | .gnd (.str n) => return .base n
  | .expr [.sym "Arrow",a,b] => return .arrow (← typeOf a) (← typeOf b)
  | .expr [.sym k,a] => return .collection (← kind k) (← typeOf a)
  | _ => throw "expected an object sort"
termination_by structural a => a

def typed : Atom → Decode (String × TypeExpr)
  | .expr [.var x,a] => return (x,← typeOf a)
  | _ => throw "expected a named parameter and its sort"

abbrev Scope := List String

variable (p : Program)

def declaration (label : String) : Decode GrammarRule := do
  let some g := p.input.proof.entry.literals.terms.find? (·.label == label)
    | throw s!"unknown operator {label}"
  return g

def codomain : Option TypeExpr → Option TypeExpr
  | some (.arrow _ b) => some b
  | _ => none

mutual
def term (scope : Scope) (expected : Option TypeExpr) : Atom → Decode Pattern
  | .var n => return .fvar n
  | .sym n => do
    let some i := scope.findIdx? (· == n) | throw s!"unbound variable {n}"
    return .bvar i
  | .expr (.gnd (.str label) :: xs) => do
    let g ← declaration p label
    match CollectionViews.kind g,g.params.map TermParam.typeExpr with
    | some k,[TypeExpr.collection _ ty] =>
      let fields ← terms scope (List.replicate xs.length (some ty)) xs
      return .apply label [.collection k fields none]
    | none,types => return .apply label (← terms scope (types.map some) xs)
    | _,_ => throw "malformed collection operator"
  | .expr (.expr [.sym tag,t] :: xs) => do
    let k ← kind tag
    let ty ← typeOf t
    unless expected == some (.collection k ty) do
      throw "a literal has a different collection sort at this occurrence"
    return .collection k (← terms scope (List.replicate xs.length (some ty)) xs) none
  | .expr (.sym "@apply" :: args) =>
    return .apply Pattern.evalHead (← terms scope (List.replicate args.length none) args)
  | .expr [.sym binder,b] => do
    unless binder.endsWith "." do throw "expected a binder"
    let x := (binder.dropEnd 1).toString
    return .lambda (some x) (← term (x :: scope) (codomain expected) b)
  | _ => throw "expected a scoped operand"
termination_by structural a => a

def terms (scope : Scope) : List (Option TypeExpr) → List Atom → Decode (List Pattern)
  | [],[] => return []
  | t :: ts,x :: xs => return (← term scope t x) :: (← terms scope ts xs)
  | _,_ => throw "wrong number of arguments"
termination_by structural _ xs => xs
end

def call : Atom → Decode Judgments.Call
  | .expr (j :: args) => do
    let label ← name j
    let some d := p.declarations.find? (·.name == label) | throw s!"unknown judgment {label}"
    return ⟨label,← terms p [] ((d.inputs ++ d.outputs).map some) args⟩
  | _ => throw "expected a judgment call"

def sorts : Atom → Decode (TypeExpr × TypeExpr)
  | .expr [.sym "sorts",a,b] => return (← typeOf a, ← typeOf b)
  | x => do let a ← typeOf x; return (a,a)

def relation : String → Decode Judgments.Claim
  | "=" => return .holds .equation
  | "~>" => return .holds .step
  | "~>*" => return .path
  | _ => throw "unknown relation"

mutual
def premise : Atom → Decode Judgments.Premise
  | .expr (.sym "fresh" :: binder :: rest) => do
    let (x,a) ← typed binder
    return .fresh x a (← premises rest)
  | .expr (.sym "with" :: fact :: rest) => return .assuming (← call p fact) (← premises rest)
  | .expr [.sym "prove",ts,x,.sym op,y] => do
    let (a,b) ← sorts ts
    return .proving (← relation op) a b (← term p [] (some a) x) (← term p [] (some b) y)
  | q => return .call (← call p q)
termination_by structural a => a

def premises : List Atom → Decode (List Judgments.Premise)
  | [] => return []
  | x :: xs => return (← premise x) :: (← premises xs)
termination_by structural xs => xs
end

end Mettapedia.Validation.GSLT.InferenceReceipt
