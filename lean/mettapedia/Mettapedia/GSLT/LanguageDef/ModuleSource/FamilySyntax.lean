module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfTree

/-!
# Families at a module entry

A family binds data in source order. The expression `each[i] e` binds a
natural index, whereas `^x.e` binds an object variable. The two binders
have different eliminations. An ordinary theory projection keeps the
original entry, including its arguments, after all family declarations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.FamilySyntax

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode

inductive Value where
  | ref (name : String)
  | text (s : String)
  | nat (n : Nat)
  | port (n : Nat)
  | step | path | equal
  | tuple (items : List Value)
  | node (tag : String) (fields : List Value)
  | term (head : String) (fields : List Value)
  | abs (name : String) (body : Value)
  | each (name : String) (body : Value)
  deriving Repr, BEq

inductive Row where
  | define (name : String) (value : Value)
  | ask (name : String) (listing question : Value)
  deriving Repr, BEq

def Row.name : Row → String
  | .define n _ | .ask n _ _ => n

structure Declaration where
  name : String
  rows : List Row
  deriving Repr, BEq

def number (a : Atom) : Decode Nat := do
  let some i := (← token a).toNat? | throw "expected a natural number"
  return i

def value (a : Atom) : Decode Value := do
  match ← subterms a with
  | ("FRef",[n]) => return .ref (← token n)
  | ("FText",[s]) => return .text (← token s)
  | ("FNat",[i]) => return .nat (← number i)
  | ("FPort",[i]) => return .port (← number i)
  | ("FStep",[]) => return .step
  | ("FPath",[]) => return .path
  | ("FEqual",[]) => return .equal
  | ("FTuple",[xs]) => return .tuple (← (← elements xs).mapM fun (x : Child xs) => value x)
  | ("FTerm",[n,xs]) => return .term (← token n) (← (← elements xs).mapM fun (x : Child xs) => value x)
  | ("FNode",[n,xs]) =>
    let (label,[name]) ← node n | throw "expected a constructor name"
    unless label == "Identifier" || label == "QuotedIdentifier" do throw "invalid constructor name"
    return .node (← token name) (← (← elements xs).mapM fun (x : Child xs) => value x)
  | ("FAbs",[n,body]) => return .abs (← token n) (← value body)
  | ("FEach",[word,n,body]) =>
    unless (← token word) == "each" do throw "expected each"
    return .each (← token n) (← value body)
  | (tag,_) => throw s!"unexpected family expression {tag}"
termination_by sizeOf a

def row (a : Atom) : Decode Row := do
  match ← node a with
  | ("FDefine",[n,v]) => return .define (← token n) (← value v)
  | ("FAsk",[word,n,d,q]) =>
    unless (← token word) == "ask" do throw "expected ask"
    return .ask (← token n) (← value d) (← value q)
  | (tag,_) => throw s!"unexpected family declaration {tag}"

def splitEntry (a : Atom) : Decode (List Declaration × Atom) := do
  match ← subterms a with
  | ("MFamilyEntry",[word,n,items,rest]) =>
    unless (← token word) == "Family" do throw "expected Family"
    let name ← token n
    let rows ← (← list items).mapM row
    unless (rows.map Row.name).Nodup do throw s!"duplicate binding in family {name}"
    let (more,entry) ← splitEntry rest
    if more.any (·.name == name) then throw s!"duplicate family {name}"
    return (⟨name,rows⟩ :: more,entry)
  | ("MEntry",[_,_]) | ("MChosen",[_]) | ("MNoEntry",[]) => return ([],a)
  | (tag,_) => throw s!"unexpected entry {tag}"
termination_by sizeOf a

def read (tree : Atom) : Decode (List Declaration) := do
  match ← node tree with
  | ("MFile",[_,_,_,entry]) | ("MFileAttached",[_,_,_,_,_,entry]) =>
    return (← splitEntry entry).1
  | _ => throw "expected a module"

end Mettapedia.GSLT.LanguageDef.ModuleSource.FamilySyntax
