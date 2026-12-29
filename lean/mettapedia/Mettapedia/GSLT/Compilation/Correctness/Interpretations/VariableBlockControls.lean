module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualSources
public import Mettapedia.OSLF.MeTTaIL.Substitution
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
public meta import Mettapedia.GSLT.Compilation.Correctness.ContextualSources
public meta import Mettapedia.GSLT.Compilation.Correctness.ContextualBlocks

/-!
# Whole blocks and concrete widths in a single declaration

A block variable ranges over abstractions with the declared domain and
codomain. The constructor also takes a concrete abstraction in the
same clause. Its width determines how far to lift an argument arriving
from an enclosing scope. Both readings use one constructor label.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.VariableBlockControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.GSLT.LanguageDef.ModuleSource
open IndCompiler.Contextual
open DependentJudgments
open Blocks

def instantiate (depth : Nat) (arg : Pattern) (p : Blocks.Profile) : Blocks.Profile :=
  ⟨instantiateBVarAt depth arg p.domain,instantiateBVarAt depth arg p.body,p.count⟩

theorem packed_instantiation (p : Blocks.Profile) (depth : Nat)
    (xs : List String) (body arg : Pattern) :
    instantiateBVarAt depth arg (Blocks.packed p (.multiLambda p.count xs body)) =
      Blocks.packed (instantiate depth arg p)
        (.multiLambda p.count xs (instantiateBVarAt (depth+p.count) arg body)) := by
  obtain ⟨a,b,k⟩ := p
  cases k <;> cases xs <;> simp [instantiate,Blocks.packed,openEmpty,instantiateBVarAt]

theorem packed_scope (p : Blocks.Profile) (depth : Nat) (xs : List String) (arg : Pattern) :
    instantiateBVarAt depth arg (Blocks.packed p (.multiLambda p.count xs (.bvar (depth+p.count)))) =
      Blocks.packed (instantiate depth arg p)
        (.multiLambda p.count xs (liftBVars 0 (depth+p.count) arg)) := by
  rw [packed_instantiation]
  simp [instantiateBVarAt]

/-- Substituting for the sort parameter of a scheme commutes with
introducing a block. This holds whether the abstraction uses that same
formal, several other formals, or only its own bound variables. -/
theorem packed_substitution (env : SubstEnv) (a b : Pattern) (k : Nat)
    (xs : List String) (body : Pattern) :
    applySubst env (Blocks.packed ⟨a,b,k⟩ (.multiLambda k xs body)) =
      Blocks.packed ⟨applySubst env a,applySubst env b,k⟩
        (.multiLambda k xs (applySubst env body)) := by
  cases k <;> cases xs <;> simp [Blocks.packed,openEmpty,applySubst]

theorem packing_faithful {p q : Blocks.Profile} {x y : Pattern} :
    Blocks.packed p x = Blocks.packed q y ↔
      p = q ∧ openEmpty (some p.count,x) = openEmpty (some q.count,y) := by
  cases p
  cases q
  simp [Blocks.packed,Blocks.packing_unique,and_assoc,and_left_comm,and_comm]

/-- At an operation with a fixed number of binders the sort solver
uses the corresponding product slots. The original abstraction reads
as exactly the same dependent term. -/
theorem fixed_group {n : Nat} (e : Entry) (scope : Names n) (depth k : Nat) (xs : List String)
    (p : Pattern) :
    expression e scope (ParametricInputs.fixed depth (.multiLambda k xs p)) =
      expression e scope (.multiLambda k xs p) := by
  by_cases enabled : k = depth ∧ 0 < k
  · obtain ⟨rfl,pos⟩ := enabled
    by_cases empty : xs = []
    · subst xs
      simpa [ParametricInputs.fixed,pos] using (anonymous_group e scope k pos p).symm
    · by_cases good : xs.length = k ∧ xs.Nodup
      · obtain ⟨rfl,distinct⟩ := good
        simpa [ParametricInputs.fixed,pos,empty,distinct] using (named_group e scope xs empty p).symm
      · simp [ParametricInputs.fixed,pos,empty,good]
  · simp [ParametricInputs.fixed,enabled]

def many (sort : String) : TypeExpr := .arrow (.multiBinder (.base sort)) (.base "Proc")

def anyBlock : GrammarRule :=
  {label := "Any", category := "Proc", syntaxPattern := [],
   params := [.multiAbstractionNamed ["xs"] "body" (many "Atom")]}

def emit : GrammarRule :=
  {label := "Emit", category := "Proc", syntaxPattern := [],
   params := [.simple "value" (.base "Atom")]}

def useBoth (sort : String) (arg : Pattern) : MovementTelescopes.Selection where
  target := ["Blocks"]
  parts := [.objects (.types [.plain "Atom",.plain "Name",.plain "Proc"]),
    .objects (.terms [emit,anyBlock] [])]
  sites := [⟨⟨[],0,"Blocks",2,0,0⟩,.movement ⟨"Choose",[("f",.inl (many sort))],[],false,
    .apply "Any" [.fvar "f"],.apply "Any" [arg],[]⟩,2⟩]
  distinct := by simp

def formed (raw : MovementTelescopes.Selection) : Bool :=
  let check : LbnfDecode.Decode Bool := do
    let src ← prepare raw
    let p ← IndCompiler.Contextual.compile src [] Motion.Binders.advise
    let t := p.root
    let some proof := propose t.entry (Motion.allowanceFor t.entry t.declarations) t.declarations
      | return false
    return p.accepts proof
  check.toOption.getD false

def accepted (sort : String) (arg : Pattern) := formed (useBoth sort arg)

def body (ix : Nat) := Pattern.apply "Emit" [.bvar ix]

#guard accepted "Atom" (.multiLambda 2 ["x","y"] (body 0))
#guard accepted "Atom" (.multiLambda 2 ["x","y"] (body 1))
#guard !accepted "Name" (.multiLambda 2 ["x","y"] (body 0))
#guard !accepted "Atom" (.multiLambda 2 ["x","y"] (body 2))
#guard !accepted "Atom" (.multiLambda 2 ["x","x"] (body 0))
#guard !accepted "Atom" (.multiLambda 2 ["x"] (body 0))
#guard !accepted "Atom" (.lambda "x" (body 0))

def aliasBlock (sort : String) : GrammarRule :=
  {anyBlock with
    label := "Send"
    params := [.multiAbstractionNamed ["other"] "payload" (many sort)]}

def transport (sort : String) : MovementTelescopes.Site :=
  ⟨⟨[],0,"Blocks",3,0,0⟩,.movement ⟨"Move",[("f",.inl (many sort))],[],false,
    .apply "Any" [.fvar "f"],.apply "Send" [.fvar "f"],[]⟩,3⟩

def concreteBody := Pattern.multiLambda 2 ["x","y"] (body 0)

def concrete : MovementTelescopes.Site :=
  ⟨⟨[],0,"Blocks",3,1,0⟩,.movement ⟨"Give",[],[],false,
    .apply "Any" [concreteBody],.apply "Send" [concreteBody],[]⟩,3⟩

def exchange (sort : String) (extra : Bool) : MovementTelescopes.Selection where
  target := ["Blocks"]
  parts := [.objects (.types [.plain "Atom",.plain "Name",.plain "Proc"]),
    .objects (.terms [emit,anyBlock] []),.objects (.terms [aliasBlock sort] [])]
  sites := transport "Atom" :: if extra then [concrete] else []
  distinct := by cases extra <;> decide +kernel

/-- Two separate object sections introduce the same block profile.
The second section adds no new packing operation. -/
def shared : Bool := Id.run do
  let .ok src := prepare (exchange "Atom" true) | return false
  let [_,s] := src.sites | return false
  let .movement m := s.statement | return false
  let (.apply "Any" [x],.apply "Send" [y]) := (m.left,m.right) | return false
  return src.parts.length == 5 && s.afterObjects == 5 && x == y

#guard shared
#guard formed (exchange "Atom" true)
#guard formed (exchange "Atom" false)
#guard !formed (exchange "Name" false)

def receiving : GrammarRule :=
  {label := "Hold",category := "Proc",syntaxPattern := [],
   params := [.abstractionNamed (some "y") "p" (.arrow (.base "Atom") (.base "Proc"))]}

def halfOpen (input : String) (payload : Pattern) : MovementTelescopes.Selection where
  target := ["Partial"]
  parts := [.objects (.types [.plain "Atom",.plain "Name",.plain "Proc"]),
    .objects (.terms [emit,receiving] [])]
  sites :=
    let x := Pattern.fvar "x"
    let f := Pattern.lambda (some "a") (.lambda (some "b") payload)
    let query := Pattern.apply "Hold" [.apply Pattern.evalHead [f,x]]
    let boxed := Pattern.apply "Hold" [.lambda (some "z") (body 0)]
    [⟨⟨[],0,"Partial",2,0,0⟩,.movement ⟨"Open",[("x",.inl (.base input)),("n",.inl (.base "Name"))],
      [.absent "n" query],false,boxed,boxed,[]⟩,2⟩]
  distinct := by simp

#guard formed (halfOpen "Atom" (body 1))
#guard formed (halfOpen "Name" (body 0))
#guard !formed (halfOpen "Name" (body 1))
#guard !formed (halfOpen "Atom" (.bvar 1))
#guard !formed (halfOpen "Atom" (body 2))

namespace Grammar

open Judgments.Decode.Controls
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode)

def sorts := nodeOf "BTypes" [listOf [nodeOf "SRow" [ident "Atom"],nodeOf "SRow" [ident "Other"],
  nodeOf "SFamily" [ident "Pair",listOf [ident "T"]]]]

def block (t : String) := nodeOf "TyMultiArrow" [ident t,base t]
def pair (t : String) := nodeOf "TyColl" [ident "Pair",base t]
def formal := listOf [ident "T"]

/-- `Pick[T] . ^[xs].p:[T* -> T] |- "pick" p : Pair(T)`. -/
def pick := nodeOf "TPoly" [ident "Pick",formal,
  listOf [nodeOf "TPMulti" [listOf [ident "xs"],ident "p",block "T"]],
  listOf [nodeOf "SITerminal" [tokenOf "String" "pick"],nodeOf "SIVariable" [ident "p"]],pair "T"]

def two := nodeOf "TDecl" [ident "Two",listOf [
  nodeOf "TPMulti" [listOf [ident "a",ident "b"],ident "p",
    nodeOf "TyArrow" [base "Atom",nodeOf "TyArrow" [base "Other",base "Atom"]]]],
  listOf [nodeOf "SITerminal" [tokenOf "String" "two"],nodeOf "SIVariable" [ident "p"]],ident "Atom"]

def same := nodeOf "JPlain" [nodeOf "JInputsPoly" [ident "same",formal,
  listOf [nodeOf "JSort" [pair "T"],nodeOf "JSort" [pair "T"]]]]
def localCall := nodeOf "JPlain" [nodeOf "JInputs" [ident "local",listOf [nodeOf "JSort" [base "Atom"]]]]

def file (row : Atom) :=
  let decl := nodeOf "MBlocks" [sorts,listOf [
    nodeOf "BTerms" [listOf [pick,two]],nodeOf "BJudgments" [listOf [same,localCall]],
    nodeOf "BInferences" [listOf [row]]]]
  let owner := nodeOf "MTheory" [ident "Terms",listOf [],decl]
  nodeOf "MFile" [listOf [],ident "M",listOf [owner],nodeOf "MChosen" [nodeOf "MPathOne" [ident "Terms"]]]

def phrase (x : String) := nodeOf "PMulti" [listOf [ident "a",ident "b"],var x]

def compare (generic : Bool) (x : String) :=
  let t := if generic then "T" else "Atom"
  let ctx := context [("f",block t),("x",base x)]
  let goal := judgment "same" [constant "Pick" [var "f"],constant "Pick" [phrase "x"]]
  if generic then nodeOf "IConclusionPoly" [ident "Compare",formal,ctx,goal]
  else nodeOf "IConclusion" [ident "Compare",ctx,goal]

def fixed (x : String) :=
  nodeOf "IConclusion" [ident "Bound",context [],judgment "local" [constant "Two" [phrase x]]]

def admits (row : Atom) : Bool :=
  let read : Decode Bool := do
    let s : Selection := {name := some "Terms", advice := Motion.Binders.advise, providers := fun _ => pure []}
    let p ← s.read ⟨[],file row⟩
    let t := p.root
    let some proof := propose t.entry (Motion.allowanceFor t.entry t.declarations) t.declarations
      | return false
    return p.source.sites.length == 1 && p.accepts proof
  read.toOption.getD false

#guard admits (compare true "T")
#guard admits (compare false "Atom")
#guard !admits (compare true "Other")
#guard !admits (compare false "Other")
#guard admits (fixed "a")
#guard !admits (fixed "b")

end Grammar

#print axioms packed_scope
#print axioms packed_substitution
#print axioms packing_faithful
#print axioms fixed_group
#print axioms JudgmentTelescopes.blockType_injective

end Mettapedia.GSLT.Compilation.Correctness.VariableBlockControls
