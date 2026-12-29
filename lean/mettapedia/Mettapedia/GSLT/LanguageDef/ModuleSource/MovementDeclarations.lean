module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.TheorySelection
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricEquality

/-!
# Equations, steps and judgment blocks under one signature action

The ordinary declaration algebra evaluates sort and operation blocks.
The accompanying family carries inference rules and movement schemas
at their original declaration positions. In particular a path in a
conditional equation is retained with its own local telescope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Movements

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr Pattern)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token bindings pattern typeExpr)
open ParametricDecode (Hypothesis Goal)

structure Movement where
  label : String
  context : List (String × TypeExpr)
  premises : List (Hypothesis TypeExpr)
  producesEquation : Bool
  left : Pattern
  right : Pattern
  deriving DecidableEq

def Movement.rule (m : Movement) : ParametricDecode.Rule TypeExpr :=
  { label := m.label, context := m.context, hypotheses := m.premises
    goal := if m.producesEquation then .equation m.left m.right else .rewriting m.left m.right }

def move (f : Change) : Hypothesis TypeExpr → Hypothesis TypeExpr
  | .call c => .call (f.call c)
  | .fresh x a body => .fresh x (f.sort a) (body.map (move f))
  | .assuming h body => .assuming (f.call h) (body.map (move f))
  | .proving k ds ends x y => .proving k (ds.map f.sort) (ends.map (Prod.map f.sort f.sort))
    (f.term x) (f.term y)
  | .absent x t => .absent x (f.term t)
  | .each xs name p => .each xs name (move f p)

theorem identity (p : Hypothesis TypeExpr) : move .identity p = p := by
  induction p using move.induct with
  | case1 => simp [move,Change.call,Change.identity]
  | case2 _ _ body ih | case3 _ body ih =>
    have same := List.map_congr_left ih
    simp only [move,same]
    simp [Change.call,Change.identity]
  | case4 => simp [move,Change.identity]
  | case5 => simp [move,Change.identity]
  | case6 _ _ _ ih => rw [move,ih]

theorem composition (f g : Change) (p : Hypothesis TypeExpr) :
    move (f.thenDo g) p = move g (move f p) := by
  induction p using move.induct with
  | case1 => simp [move,Change.call_comp]
  | case2 _ _ body ih | case3 _ body ih =>
    have same : body.map (move (f.thenDo g)) = body.map (move g ∘ move f) :=
      List.map_congr_left ih
    have ty (a : TypeExpr) : (f.thenDo g).sort a = g.sort (f.sort a) := rfl
    simp only [move,same,Change.call_comp,List.map_map,ty]
  | case4 => simp [move,Change.thenDo,Option.map_map]; rfl
  | case5 => simp [move,Change.thenDo]
  | case6 _ _ _ ih => simp only [move,ih]

def change (f : Change) (r : Movement) : Movement :=
  {r with context := r.context.map (Prod.map id f.sort),premises := r.premises.map (move f)
          left := f.term r.left,right := f.term r.right}

theorem unchanged (r : Movement) : change .identity r = r := by
  have fixed : move .identity = id := funext identity
  simp only [change,fixed,List.map_id]
  simp [Change.identity]

theorem successive (f g : Change) (r : Movement) :
    change (f.thenDo g) r = change g (change f r) := by
  have same : move (f.thenDo g) = move g ∘ move f := funext (composition f g)
  simp only [change,same,List.map_map]
  rfl

inductive Section where
  | judgments (data : Judgments.Blocks)
  | movement (data : Movement)
  deriving DecidableEq

def action (f : Change) : Section → Section
  | .judgments b => .judgments (f.statements b)
  | .movement r => .movement (change f r)

def resolvePremise {S : Type} (visible bound : List String) : Hypothesis S → Hypothesis S
  | .call c => .call (Lexical.call visible bound c)
  | .fresh x a body => .fresh x a (body.map (resolvePremise visible (x :: bound)))
  | .assuming h body => .assuming (Lexical.call visible bound h)
    (body.map (resolvePremise visible bound))
  | .proving k ds ends x y => .proving k ds ends (Lexical.term visible bound x)
    (Lexical.term visible bound y)
  -- The excluded name can denote a binder with the same spelling as
  -- a constant. Keep the name until the scope check, including in a
  -- joined theory. Explicit constructor applications are unambiguous.
  | .absent x t => .absent x (Lexical.term visible (x :: bound) t)
  | .each xs name p => .each xs name (resolvePremise visible (name :: bound) p)

example : resolvePremise (S := TypeExpr) ["A","B"] []
    (.absent "A" (.apply "Pair" [.fvar "A",.fvar "B"])) =
    .absent "A" (.apply "Pair" [.fvar "A",.apply "B" []]) := by
  rw [resolvePremise]
  exact congrArg (Hypothesis.absent "A") (Lexical.term_eq _ _ _)

example : resolvePremise (S := TypeExpr) ["A"] []
    (.absent "A" (.apply "A" [])) = .absent "A" (.apply "A" []) := by
  rw [resolvePremise]
  exact congrArg (Hypothesis.absent "A") (Lexical.term_eq _ _ _)

def resolve (visible : List String) : Section → Section
  | .judgments b => .judgments (Lexical.statements visible b)
  | .movement r =>
    let bound := r.context.map Prod.fst
    .movement {r with
      premises := r.premises.map (resolvePremise visible bound)
      left := Lexical.term visible bound r.left
      right := Lexical.term visible bound r.right}

def references : Hypothesis TypeExpr → ConstructorOccurrences.Uses
  | .call c => Lexical.references c
  | .fresh _ _ body => body.flatMap references
  | .assuming h body => Lexical.references h ++ body.flatMap references
  | .proving _ _ _ a b => a.constructorRefs ++ b.constructorRefs
  | .absent _ t => t.constructorRefs
  | .each _ _ p => references p

def occurrences : Section → ConstructorOccurrences.Uses
  | .judgments b => Lexical.occurrences b
  | .movement r => r.left.constructorRefs ++ r.premises.flatMap references ++ r.right.constructorRefs

instance : Owned.Action Section where
  resolve := resolve
  occurrences := occurrences
  onChange := action
  unchanged x := by cases x <;> simp [action,Change.identity_action,unchanged]
  successive f g x := by cases x <;> simp [action,Change.composition,successive]

/-- Every equation or step retains its own label and its premise
count when its surrounding signature changes. -/
theorem occurrence {r s : Movement} {f : Change}
    (seen : action f (.movement r) = .movement s) :
    s.label = r.label ∧ s.premises.length = r.premises.length ∧
      s.producesEquation = r.producesEquation := by
  obtain rfl := Section.movement.inj seen
  simp [change]

def premise (field : Atom) : Decode (Hypothesis TypeExpr) := do
  let (tag,children) ← LbnfDecode.subterms field
  match tag,children with
  | "PrFresh",[name,term] => return .absent (← token name) (← pattern term)
  | "PrAbsent",[word,name,args] =>
    return .call (← Judgments.Notation.absence word ⟨← token name,← pattern.callArguments args⟩)
  | "PrEquation",[s,x,y] | "PrApart",[s,x,y] =>
    let t ← typeExpr s
    return .proving (if tag == "PrApart" then .apart else .holds .equation)
      [] (some (t,t)) (← pattern x) (← pattern y)
  | "PrStep",[x,y] | "PrPath",[x,y] =>
    return .proving (if tag == "PrStep" then .holds .step else .path)
      [] none (← pattern x) (← pattern y)
  | "PrScopedStep",[ds,a,x,y] | "PrScopedPath",[ds,a,x,y] =>
    let t ← typeExpr a
    return .proving (if tag == "PrScopedStep" then .holds .step else .path)
      (← (← list ds).mapM typeExpr) (some (t,t)) (← pattern x) (← pattern y)
  | "PrScopedPathBetween",[ds,a,b,x,y] =>
    return .proving .path (← (← list ds).mapM typeExpr) (some (← typeExpr a,← typeExpr b))
      (← pattern x) (← pattern y)
  | "PrQuery",[name,args] | "PrNamedQuery",[name,args] =>
    return .call ⟨← token name,← pattern.callArguments args⟩
  | "PrForAll",[xs,x,p] => return .each (← token xs) (← token x) (← premise p)
  | _,_ => throw s!"unsupported movement condition {tag}"
termination_by sizeOf field

def conditions (item : Atom) : Decode (List (Hypothesis TypeExpr)) := do
  (← list item).mapM premise

def movement (owner : String) (index : Nat) (item : Atom) : Decode Movement := do
  let (tag,fields) ← node item
  match tag,fields with
  | "EqPlain",[x,y] =>
    return ⟨s!"{owner}:equation:{index}",[],[],true,← pattern x,← pattern y⟩
  | "EqIf",[ps,x,y] =>
    return ⟨s!"{owner}:equation:{index}",[],← conditions ps,true,← pattern x,← pattern y⟩
  | "RwPlain",[id,x,y] => return ⟨← token id,[],[],false,← pattern x,← pattern y⟩
  | "RwIf",[id,ps,x,y] => return ⟨← token id,[],← conditions ps,false,← pattern x,← pattern y⟩
  | "RwLet",[id,l,r,x,y] =>
    return ⟨← token id,[],[.proving (.holds .step) [] none (← pattern l) (← pattern r)],false,
      ← pattern x,← pattern y⟩
  | "EqCore",[id,c,x,y] | "EqNamedCore",[id,c,x,y]
  | "RwCore",[id,c,x,y] | "RwNamedCore",[id,c,x,y] =>
    return ⟨← token id,← bindings c,[],tag.startsWith "Eq",← pattern x,← pattern y⟩
  | "EqCoreIf",[id,c,ps,x,y] | "EqNamedCoreIf",[id,c,ps,x,y]
  | "RwCoreIf",[id,c,ps,x,y] | "RwNamedCoreIf",[id,c,ps,x,y] =>
    return ⟨← token id,← bindings c,← conditions ps,tag.startsWith "Eq",← pattern x,← pattern y⟩
  | _,_ => throw s!"unsupported movement declaration {tag}"

/-- Replacing a binary operation by a collection can use only laws
that were unconditional in the source. These equations must also be
available to the ordinary object algebra during the application. The
mixed presentation still emits each statement exactly once. -/
def structural (m : Movement) : Option Mettapedia.OSLF.MeTTaIL.Syntax.Equation :=
  if m.producesEquation && m.premises.isEmpty then
    some {name := m.label,typeContext := m.context,premises := [],left := m.left,right := m.right}
  else none

theorem structural_iff (m : Movement) :
    (structural m).isSome ↔ m.producesEquation ∧ m.premises = [] := by
  simp [structural]

/-- Attach each declaration where its dependencies were in scope.
Clients choose when to resolve the object blocks. Both readings keep
the same ordering, unconditional laws and movement ordinals. -/
def layout {B : Type} (owner : String) (blocks : List Atom)
    (inject : Block → B) (readObject : Atom → Decode B) :
    Decode (List B × List (Owned.Placement Section)) := do
  let mut objects : Array B := #[]
  let mut sections := #[]
  for block in blocks do
    let (tag,fields) ← node block
    match tag,fields with
    | "BJudgments",_ | "BInferences",_ | "BFormation",_ =>
      let (claims,_) ← Judgments.Decode.splitBlocks [block]
      sections := sections.push (Owned.Placement.mk objects.size (Section.judgments claims))
    | "BRewrites",[items] | "BEquations",[items] =>
      let mut laws := #[]
      for field in ← list items do
        let r ← movement owner sections.size field
        sections := sections.push (Owned.Placement.mk objects.size (Section.movement r))
        if let some plain := structural r then laws := laws.push plain
      if !laws.isEmpty then objects := objects.push (inject (.equations laws.toList))
    | _,_ => objects := objects.push (← readObject block)
  return (objects.toList,sections.toList)

def layers (item : Atom) : Decode (Theory × List (Owned.Placement Section)) := do
  let (t,blocks) ← ParametricAssembly.theory item
  let (objects,sections) ← layout t.name blocks id fun b => (LbnfDecode.block b).run' (t.name,0)
  let entry := if objects.isEmpty then t else {t with body := .extend (some t.body) objects}
  return (entry,sections)

def read (tree : Atom) (path : Path) (args : List Expr := []) : Decode (Owned.Source Section) := do
  let nodeTree ← TheorySelection.retain tree path args
  let (im,name,items,strategies,_) ← LbnfDecode.checkedFields nodeTree
  let imports ← (← list im).mapM fun i => do
    let ("MImport",[f,q]) ← node i | throw "missing import"
    return Import.mk (← token f) (← token q)
  let parts ← (← list items).mapM layers
  let m := Module.mk imports (← token name) (parts.map Prod.fst) (some (path,args))
  return ⟨⟨m,strategies⟩,parts.map fun p => (p.1.name,p.2)⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.Movements

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.Movements.composition
#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.Movements.occurrence
