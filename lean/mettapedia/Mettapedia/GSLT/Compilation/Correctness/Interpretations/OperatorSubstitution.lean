module

public import Mettapedia.GSLT.Compilation.Correctness.Binding.SourceOperands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.EmbeddedPatterns

/-!
# Substitution into authored operator images

Keep literal leaves in a separate array so that equal spellings at
different sorts remain distinct. Indices under abstractions track
the local binders while templates are instantiated.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.Control.OperatorTemplates (Rule build)
open SourceOperands (binder)

abbrev Leaves := Array Atom
abbrev Save := StateT Leaves (Except String)

def leaf (a : Atom) : Save Pattern := do
  let before ← get
  set (before.push a)
  return .fvar (toString before.size)

/-- All authored operation names are embedded by literalHead, so this
internal head for a tuple cannot coincide with one of them. -/
def tupleHead := "$$tuple"

theorem tuple_distinct (x : String) : Pattern.literalHead x ≠ tupleHead := by
  unfold Pattern.literalHead tupleHead
  split
  · intro eq
    have h := congrArg String.toList eq
    simp [String.reduceToList] at h
  · rename_i h
    intro eq
    exact h _ (by rw [eq]; rfl)

mutual

def store (names : List (Option String)) : Atom → Save Pattern
  | .symbol x => do
    if x.startsWith "^" then
      if let some k := (x.drop 1).toString.toNat? then
        unless x == s!"^{k}" do throw "noncanonical binder index"
        return .bvar k
    if let some j := names.findIdx? (· == some x) then return .bvar j
    leaf (.symbol x)
  | a@(.expression [.expression [.symbol "Free",_],_]) => leaf a
  | .expression (.symbol "@apply" :: f :: args) =>
    return .apply Pattern.evalHead ((← store names f) :: (← storeAll names args))
  | .expression [.symbol x,p] => do
    if let .ok hint := binder x then return .lambda hint (← store (hint :: names) p)
    return .apply tupleHead [← leaf (.symbol x),← store names p]
  | .expression (.grounded (.string head) :: args) =>
    return .apply (Pattern.literalHead head) (← storeAll names args)
  | .expression [.symbol "@bind",count,x] => do
    let p ← store names x
    let width ← liftM (SourceOperands.natural count)
    liftM (SourceOperands.group width p)
  | .expression xs => return .apply tupleHead (← storeAll names xs)
  | t => leaf t
termination_by structural a => a

def storeAll (names : List (Option String)) : List Atom → Save (List Pattern)
  | [] => return []
  | x :: xs => return (← store names x) :: (← storeAll names xs)
termination_by structural xs => xs

end

def consume (f x : Pattern) : Pattern :=
  match f with
  | .lambda _ body => Substitution.instantiateBVar x body
  | .apply op args =>
    if op == Pattern.evalHead then .apply op (args ++ [x]) else .apply Pattern.evalHead [f,x]
  | _ => .apply Pattern.evalHead [f,x]

mutual

def applySpines : Pattern → Pattern
  | .apply f xs =>
    let args := allSpines xs
    match args with
    | g :: rest => if f == Pattern.evalHead then rest.foldl consume g else .apply f args
    | [] => .apply f []
  | .lambda hint body => .lambda hint (applySpines body)
  | .multiLambda n ns body => .multiLambda n ns (applySpines body)
  | .subst body arg => Substitution.instantiateBVar (applySpines arg) (applySpines body)
  | .collection k xs rest => .collection k (allSpines xs) rest
  | p => p
termination_by structural p => p

def allSpines : List Pattern → List Pattern
  | [] => []
  | p :: ps => applySpines p :: allSpines ps
termination_by structural ps => ps

end

mutual

def emit (saved : Leaves) : Pattern → Decode Atom
  | .fvar x => do
    let some j := x.toNat? | throw "unknown slot"
    let some a := saved[j]? | throw "missing leaf"
    return a
  | .bvar i => return .symbol s!"^{i}"
  | .lambda _ p => return .expression [.symbol "lam",← emit saved p]
  | .multiLambda n _ p => do
    let body ← emit saved p
    let xs := (List.range n).foldr (fun _ x => Atom.expression [.symbol "lam",x]) body
    return .expression [.symbol "@bind",.grounded (.int n),xs]
  | .apply op ps => do
    let args ← emitAll saved ps
    if op == tupleHead then return .expression args
    match Pattern.Head.read op with
    | .constructor name => return .expression (.grounded (.string name) :: args)
    | .eval => return .expression (.symbol "@apply" :: args)
    | _ => throw "unknown operation in image"
  | .collection .. => throw "a literal collection needs a type"
  | .subst .. => throw "unopened substitution"
termination_by structural p => p

def emitAll (saved : Leaves) : List Pattern → Decode (List Atom)
  | [] => return []
  | x :: xs => return (← emit saved x) :: (← emitAll saved xs)
termination_by structural ps => ps

end

/-- Resolve a reference to a binder outside the argument before crossing
any binders introduced by its image. A nominal literal, including its
displayed sort and word, stays a single leaf. -/
def imageAt (names : List (Option String)) (op : Rule) (args : List Atom) : Decode Atom := do
  unless op.arity == args.length do throw "wrong template arity"
  let (patterns,leaves) ← (storeAll names args).run #[]
  emit leaves (applySpines (build [op] op.symbol patterns))

def image := imageAt []

#print axioms tuple_distinct

end Mettapedia.GSLT.Compilation.Correctness.OperatorSubstitution
