module

public import Lean.CoreM
public import Lean.Util.Recognizers
public import Mettapedia.Languages.MeTTa.Relay.InductionPrinciple

/-!
# Constructor fields containing dependent pairs

The source binds a single field even when a request returns several
children. The target may instead take one function per component.
Keep every intervening function binder and substitute the assembled
first projection into the type of the second.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.PairedFields

open _root_.Lean
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths

abbrev Result := Except String

structure Binder where
  var : Expr
  type : Expr

abbrev Context := Array Binder

def fresh (label : Name) (xs : Context) (T : Expr) : Binder :=
  ⟨mkFVar ⟨.num label xs.size⟩,T⟩

def close (xs : Context) (body : Expr) (lambda : Bool) : Expr :=
  xs.foldr (fun b t =>
    let abstracted := t.abstract #[b.var]
    if lambda then mkLambda `x .default b.type abstracted
    else mkForall `x .default b.type abstracted) body

def pi (T : Expr) : Result (Expr × Expr) := do
  let .forallE _ A B _ := T.headBeta | throw "binder expected"
  return (A,B)

def components (T : Expr) : Result (Expr × Expr × List Level) := do
  let t := T.headBeta
  let some (A,B) := t.app2? `SumPair | throw "pair expected in constructor"
  return (A,B,t.getAppFn.constLevels!)

def project : Shape → Expr → Expr → Result (Array Expr)
  | .data,_,x | .child,_,x => .ok #[x]
  | .each q,T,x => do
    let (A,B) ← pi T
    let y := mkApp (x.liftLooseBVars 0 1) (mkBVar 0)
    return (← project q B y).map (mkLambda `i .default A)
  | .split l r,T,x => do
    let (A,B,_) ← components T
    let a := Expr.proj `SumPair 0 x
    return (← project l A a) ++ (← project r (mkApp B a) (.proj `SumPair 1 x))

/-- Traverse a field in dependency order. A target declaration calls
this with fresh field binders. A method calls it with the very fields
given by the recursor. -/
def assemble {S : Type} (take : S → Expr → Result (S × Expr)) :
    Shape → Context → S → Expr → Result (S × Expr)
  | .data,ds,s,A | .child,ds,s,A => do
    let (t,f) ← take s (close ds A false)
    return (t,mkAppN f (ds.map Binder.var))
  | .each q,ds,s,T => do
    let (A,B) ← pi T
    let i := fresh `arg ds A
    let (t,x) ← assemble take q (ds.push i) s (B.instantiate1 i.var)
    return (t,close #[i] x true)
  | .split l r,ds,s,T => do
    let (A,B,ls) ← components T
    let (t,x) ← assemble take l ds s A
    let (u,y) ← assemble take r ds t (mkApp B x)
    return (u,mkApp4 (mkConst `SumPair.mk ls) A B x y)

def introduce (xs : Context) (A : Expr) : Result (Context × Expr) :=
  let v := fresh `field xs A
  .ok (xs.push v,v.var)

def takeOne (xs : List Expr) (_ : Expr) : Result (List Expr × Expr) :=
  match xs with
  | [] => .error "not enough field components"
  | x :: rest => .ok (rest,x)

/-- A method receives hypotheses only for recursive subfields. -/
def hypotheses : Shape → Option Shape
  | .data => none
  | .child => some .child
  | .each q => (hypotheses q).map .each
  | .split l r => match hypotheses l,hypotheses r with
    | some a,some b => some (.split a b)
    | some a,none | none,some a => some a
    | none,none => none

def hasPair : Shape → Bool
  | .data | .child => false
  | .each q => hasPair q
  | .split .. => true

/-- Reduce projections exposed by repacking a field. Otherwise even a
nonrecursive index such as the first component of a pair would contain
the family in the annotation on the newly introduced pair. The original
type is checked independently on the public constructor definition. -/
def projectPair (e : Expr) : Expr :=
  e.replace fun t => do
    let .proj `SumPair i x := t | none
    let v := x.headBeta
    guard (v.isAppOfArity `SumPair.mk 4 && i < 2)
    v.getAppArgs[2 + i]?

def constructor (shape : List Shape) (T : Expr) : Result Expr := do
  let mut fields := #[]
  let mut target := T
  for q in shape do
    let (A,B) ← pi target
    let (more,value) ← assemble introduce q #[] fields A
    fields := more
    target := B.instantiate1 value
  return projectPair (close fields target false)

/-- The target's own checker verifies the adapter at the original,
unsplit constructor type. -/
def constructorBody (shape : List Shape) (T : Expr) (name : Name) : Result Expr := do
  let mut fields := #[]
  let mut target := T
  let mut result := mkConst name
  for q in shape do
    let (A,B) ← pi target
    let x := fresh `pack fields A
    fields := fields.push x
    result := mkAppN result (← project q A x.var)
    target := B.instantiate1 x.var
  return close fields result true

/-- Reassemble both the constructor fields and the corresponding
recursive hypotheses, in the order of the source method. -/
def minor (qs : List Shape) (method : Binder) (target : Expr) : Result Expr := do
  let mut fields := #[]
  let mut rest := target
  for _ in [:target.getForallArity] do
    let (A,B) ← pi rest
    let x := fresh `minor fields A
    fields := fields.push x
    rest := B.instantiate1 x.var
  let mut xs := (fields.map Binder.var).toList
  let mut ty := method.type
  let mut term := method.var
  for q in qs ++ qs.filterMap hypotheses do
    let (A,B) ← pi ty
    let (tail,x) ← assemble takeOne q #[] xs A
    term := mkApp term x
    ty := B.instantiate1 x
    xs := tail
  if !xs.isEmpty then throw "extra induction argument"
  return close fields term true

def adapter (params : Nat) (plans : List (List Shape)) (original recType recursor : Expr) :
    Result Expr := do
  let mut inputs := #[]
  let mut given := original
  let mut need := recType
  let mut result := recursor
  for _ in [:params+1] do
    let (A,B) ← pi given
    let (_,V) ← pi need
    let x := fresh `input inputs A
    inputs := inputs.push x
    given := B.instantiate1 x.var
    need := V.instantiate1 x.var
    result := mkApp result x.var
  for qs in plans do
    let (A,B) ← pi given
    let (U,V) ← pi need
    let m := fresh `input inputs A
    let compiled ← minor qs m U
    inputs := inputs.push m
    given := B.instantiate1 m.var
    need := V.instantiate1 compiled
    result := mkApp result compiled
  return close inputs result true

end Mettapedia.Validation.MeTTa.Relay.PairedFields
