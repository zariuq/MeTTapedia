module

public import Mettapedia.Languages.OpenTheory.Binding

/-! # Address-only HOL syntax

Symbol numbers belong to a receiving signature. A typed de Bruijn node is a
shareable syntax template. Open uses carry a physical lexical scope and only
compose in that scope. Closed proof operands use their canonical term IDs.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
open Mettapedia.Languages.OpenTheory

abbrev Id := Nat

structure Builtins where
  fnOp : Id := 0
  boolOp : Id := 1
  eqConst : Id := 0
  deriving DecidableEq, Repr, Inhabited

inductive TyKey where
  | var (name : Name)
  | op (operator : Id) (args : List Id)
  deriving DecidableEq, Repr

inductive TermKey where
  | const (symbol ty : Id)
  | free (name : Name) (ty : Id)
  | bound (index ty : Id)
  | app (fn arg : Id)
  | lam (domain body : Id)
  deriving DecidableEq, Repr

structure TermNode where
  key : TermKey
  ty : Id
  /-- Minimum number of enclosing binders needed by the template. -/
  need : Nat
  deriving DecidableEq, Repr

inductive NamedKey where
  | var (name : Name) (ty : Id)
  | const (symbol ty : Id)
  | app (fn arg : Id)
  | abs (name : Name) (ty body : Id)
  deriving DecidableEq, Repr

structure NamedNode where
  key : NamedKey
  term : Id
  deriving DecidableEq, Repr

structure ScopeNode where
  parent : Id
  domain : Id
  deriving Repr

structure Occurrence where
  scope : Id
  term : Id
  deriving DecidableEq, Repr

structure Graph where
  ops : Builtins := {}
  types : Array TyKey := #[]
  terms : Array TermNode := #[]
  named : Array NamedNode := #[]
  /-- Scope zero is empty. A binder numbered i+1 occupies slot i. -/
  scopes : Array ScopeNode := #[]
  uses : Array Occurrence := #[]

def internBy [DecidableEq β] (key : α → β) (rows : Array α) (x : α) : Array α × Id :=
  match rows.findIdx? (fun y => decide (key y = key x)) with
  | some i => (rows,i)
  | none => (rows.push x,rows.size)

def intern [DecidableEq α] (rows : Array α) (x : α) : Array α × Id := internBy id rows x

def putType (g : Graph) (key : TyKey) : Graph × Id :=
  let (rows,id) := intern g.types key
  ({g with types := rows},id)

def putNode (g : Graph) (n : TermNode) : Graph × Id :=
  let (rows,id) := internBy TermNode.key g.terms n
  ({g with terms := rows},id)

def typeKeyOK (g : Graph) : TyKey → Bool
  | .var _ => true
  | .op sym args => args.all (· < g.types.size) &&
      (sym != g.ops.fnOp || args.length == 2) && (sym != g.ops.boolOp || args.isEmpty)

def mkType (g : Graph) (key : TyKey) : Option (Graph × Id) :=
  if typeKeyOK g key then some (putType g key) else none

def boolTy (g : Graph) : Graph × Id := putType g (.op g.ops.boolOp [])

def mkArrow (g : Graph) (domain codomain : Id) : Option (Graph × Id) :=
  mkType g (.op g.ops.fnOp [domain,codomain])

def typeOf? (g : Graph) (term : Id) : Option Id := (g.terms[term]?).map (·.ty)

def closedB (g : Graph) (term : Id) : Bool := (g.terms[term]?).any (·.need == 0)

def mkConst (g : Graph) (symbol ty : Id) : Option (Graph × Id) := do
  guard (ty < g.types.size)
  return putNode g ⟨.const symbol ty,ty,0⟩

def mkFree (g : Graph) (name : Name) (ty : Id) : Option (Graph × Id) := do
  guard (ty < g.types.size)
  return putNode g ⟨.free name ty,ty,0⟩

/-- Build an application template. The open-use interface additionally checks
the physical owner of both operands. -/
def appCode (g : Graph) (fn arg : Id) : Option (Graph × Id) := do
  let f ← g.terms[fn]?
  let a ← g.terms[arg]?
  let .op symbol [domain,codomain] ← g.types[f.ty]? | none
  guard (symbol = g.ops.fnOp ∧ domain = a.ty)
  return putNode g ⟨.app fn arg,codomain,max f.need a.need⟩

def mkApp (g : Graph) (fn arg : Id) : Option (Graph × Id) := do
  guard (closedB g fn && closedB g arg)
  appCode g fn arg

def lambdaCode (g : Graph) (domain body : Id) : Option (Graph × Id) := do
  let b ← g.terms[body]?
  let (g',ty) ← mkArrow g domain b.ty
  return putNode g' ⟨.lam domain body,ty,b.need-1⟩

def mkEq (g : Graph) (left right : Id) : Option (Graph × Id) := do
  let ty ← typeOf? g left
  guard ((← typeOf? g right) = ty)
  let (g,b) := boolTy g
  let (g,f) ← mkArrow g ty b
  let (g,ft) ← mkArrow g ty f
  let (g,eq) ← mkConst g g.ops.eqConst ft
  let (g,half) ← mkApp g eq left
  mkApp g half right

/-- Recognize the designated equality symbol at its full binary equality type.
The arms and the Boolean result are checked in the same address space. -/
def destEq? (g : Graph) (root : Id) : Option (Id × Id) := do
  let r ← g.terms[root]?
  let .app leftFn right := r.key | none
  let f ← g.terms[leftFn]?
  let .app atom left := f.key | none
  let c ← g.terms[atom]?
  let .const symbol annotation := c.key | none
  let .op fn [a,mid] ← g.types[annotation]? | none
  let .op fn' [a',b] ← g.types[mid]? | none
  let .op bool [] ← g.types[b]? | none
  let l ← g.terms[left]?
  let x ← g.terms[right]?
  guard (symbol = g.ops.eqConst ∧ fn = g.ops.fnOp ∧ fn' = fn ∧ bool = g.ops.boolOp)
  guard (c.ty = annotation ∧ f.ty = mid ∧ r.ty = b ∧ l.ty = a ∧ x.ty = a ∧ a' = a)
  guard (l.need = 0 ∧ x.need = 0)
  return (left,right)

def validScope (g : Graph) (s : Id) : Bool := s ≤ g.scopes.size

def pushScope (g : Graph) (parent domain : Id) : Option (Graph × Id) := do
  guard (validScope g parent && domain < g.types.size)
  return ({g with scopes := g.scopes.push ⟨parent,domain⟩},g.scopes.size+1)

def binderIndex (g : Graph) (owner : Id) : Nat → Id → Option (Nat × Id)
  | 0, _ | _, 0 => none
  | fuel+1, current+1 => do
    let s ← g.scopes[current]?
    if current+1 = owner then return (0,s.domain)
    let (i,t) ← binderIndex g owner fuel s.parent
    return (i+1,t)

def putUse (g : Graph) (scope term : Id) : Graph × Id :=
  let (rows,i) := intern g.uses ⟨scope,term⟩
  ({g with uses := rows},i)

def closedUse (g : Graph) (scope term : Id) : Option (Graph × Id) := do
  guard (validScope g scope && closedB g term)
  return putUse g scope term

def boundUse (g : Graph) (scope owner : Id) : Option (Graph × Id) := do
  let (i,ty) ← binderIndex g owner g.scopes.size scope
  let (g,t) := putNode g ⟨.bound i ty,ty,i+1⟩
  return putUse g scope t

def appUse (g : Graph) (left right : Id) : Option (Graph × Id) := do
  let a ← g.uses[left]?
  let b ← g.uses[right]?
  guard (a.scope = b.scope)
  let (g,t) ← appCode g a.term b.term
  return putUse g a.scope t

def absUse (g : Graph) (scope body : Id) : Option (Graph × Id) := do
  let u ← g.uses[body]?
  guard (u.scope = scope)
  let s+1 := scope | none
  let decl ← g.scopes[s]?
  let (g,t) ← lambdaCode g decl.domain u.term
  return putUse g decl.parent t

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
