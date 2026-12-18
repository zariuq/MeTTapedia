module

public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef

/-!
# Application at a captured body

The operator telescope fixes how many names a body may depend on.
All its binding positions must make those dependencies available.
At a use under a prefix of that telescope, only the missing slots
remain for application. A supplied function takes its explicit
arguments instead.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.CoreReduction

open Syntax

/-- An explicitly supplied formal consumes its arrow arguments. Applying
an abstraction body at its declaration instead opens the corresponding
slot. The body of a bare slot acquires its binders from the signature in
the ordinary eta-long reading. -/
structure Applications where
  bodies : List String := []
  slots : List (String × List Nat) := []
  captured : String → Nat := fun _ => 0
  depth : Nat := 0

def Applications.body (φ : Applications) (name : String) : Bool :=
  φ.bodies.contains name

def Applications.apply (φ : Applications) (body arg : Pattern) : Pattern :=
  match body with
  | .fvar x =>
    if φ.body x then
      .eval (wrapBinders (φ.captured x - φ.depth) body) arg
    else .eval body arg
  | _ =>
    applyInside
      (nodeCount body) body arg

def Applications.formal (φ : Applications) (x : String) (args : List Pattern) : Except String Pattern := do
  if φ.body x && !args.isEmpty then throw s!"{x} requires an arrow sort for explicit application"
  return .apply Pattern.evalHead (.fvar x :: args)

def Applications.shadow (φ : Applications) (x : String) : Applications :=
  {φ with bodies := φ.bodies.filter (· != x)}

def Applications.under (φ : Applications) (k : Nat) (names : List String := []) : Applications :=
  {φ with depth := φ.depth + k, bodies := φ.bodies.filter (fun y => !names.contains y)}

/-- Omitted binders in a constructor slot are supplied by the actual
declaration. Every other argument keeps its spelling. -/
def Applications.object (φ : Applications) (label : String) (args : List Pattern) : Pattern :=
  match φ.slots.lookup label with
  | none => .apply label args
  | some depths => .apply label (args.zipIdx.map fun (p,i) =>
    match p with
    | .fvar _ => wrapBinders (depths[i]?.getD 0) p
    | _ => p)

/-- A lexical occurrence bound by a local lambda is independent of
the identically spelled parameter. Application heads consume a value
and cannot supply a new binding site. -/
def applicationDepths (x : String) (p : Pattern) : List Nat :=
  let t := bindNames [] p
  (sites .left [] [] t).filterMap fun o =>
    if o.name = x && !applicationAt t o.path then some o.names.length else none

def bodyNames (context : List (String × TypeExpr)) : List String :=
  context.filterMap fun (x,t) =>
    match t with | .arrow .. => none | _ => some x

def Applications.ofPatterns (context : List (String × TypeExpr)) (sources : List Pattern) :
    Applications :=
  {bodies := bodyNames context, captured := fun name =>
    (sources.flatMap (applicationDepths name)).min?.getD 0}

theorem Applications.applied (φ : Applications) {x : String} (member : x ∈ φ.bodies)
    (argument : Pattern) : φ.apply (.fvar x) argument =
      .eval (wrapBinders (φ.captured x - φ.depth) (.fvar x)) argument := by
  simp [Applications.apply,Applications.body,member]

theorem Applications.remaining (φ : Applications) (k : Nat) (names : List String)
    {x : String} (member : x ∈ φ.bodies) (free : x ∉ names) (argument : Pattern) :
    (φ.under k names).apply (.fvar x) argument =
      .eval (wrapBinders (φ.captured x - (φ.depth + k)) (.fvar x)) argument := by
  exact (φ.under k names).applied (by simp [under,member,free]) _

theorem Applications.exchange (context : List (String × TypeExpr)) (l r : Pattern) (name : String) :
    (ofPatterns context [l,r]).captured name = (ofPatterns context [r,l]).captured name := by
  simp only [ofPatterns,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  congr 1
  apply Option.ext
  intro i
  simp only [List.min?_eq_some_iff,List.mem_append,or_comm]

#print axioms Applications.remaining
#print axioms Applications.exchange

end Mettapedia.OSLF.MeTTaIL.CoreReduction
