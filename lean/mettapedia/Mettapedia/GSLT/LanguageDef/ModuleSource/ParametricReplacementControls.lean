module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricReplacementOrigins
meta import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricReplacementOrigins
meta import Mettapedia.GSLT.Compilation.Correctness.ParametricVisits

/-!
# Replacing constructors in an applied signature

Both readers use the same local operator action. A replacement keeps
the inherited constructor and rule origins, even through the operands
of a path under a binder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricReplacements.Controls

open Parametric
open ParametricDecode (Rule Hypothesis Goal)
open ParametricDeclarations (Written)
open Mettapedia.OSLF.MeTTaIL Syntax

def sort : SortExpr (Parameter []) := .con "Term" []

def operation (name : String) (fields : List String) : Written Constructor :=
  ⟨[],.nil,⟨name,fields.map fun x => ⟨x,[],sort⟩,sort,[]⟩⟩

def box : Written Constructor :=
  ⟨[],.nil,⟨"Box",[⟨"body",[(some "x",sort)],sort⟩],sort,[]⟩⟩

def a := Pattern.apply "A" []
def b := Pattern.apply "B" []

def pair (x y : Pattern) := Pattern.apply "Pair" [x,y]
def rev (x y : Pattern) := Pattern.apply "Rev" [x,y]

def ruleAt (l r : Pattern) : Written Rule :=
  ⟨[],.nil,{label := "Step",context := [],hypotheses := [],goal := .rewriting l r}⟩

def source (swap : Bool) : Scope where
  sorts := [⟨.plain "Term",[]⟩]
  constructors := [operation "A" [],operation "Pair"
    (if swap then ["right","left"] else ["left","right"]),operation "B" [],box]
  rules := [ruleAt (pair a b) a]
  judgments := []

def replacement (names : List String) : Replacement :=
  ⟨"Pair", {label := "Rev", category := "Term", syntaxPattern := [],
            params := names.map fun x => .simple x (.base "Term")}⟩

def row := replacement ["right","left"]

def projected (s : Scope) := (apply s row).toOption.bind fun out =>
  ParametricBodies.rewrites? out.rules

def original (swap : Bool) : Checked (source swap) row :=
  (prepare (source swap) row).toOption.get (by cases swap <;> decide +kernel)

def body (swap : Bool) :=
  InterpretationAgreement.specPattern (original swap).plan

theorem form (swap : Bool) :
    projected (source swap) = some [⟨"Step",[],[],body swap (pair a b),body swap a,none⟩] := by
  cases swap <;> rfl

theorem different :
    projected (source false) ≠ projected (source true) := by
  rw [form,form]
  intro eq
  have lhs := congrArg (fun r : RewriteRule => r.left) (List.cons.inj (Option.some.inj eq)).1
  change body false (pair a b) = body true (pair a b) at lhs
  simp only [body,pair,a,b,InterpretationAgreement.specPattern,List.map_cons,List.map_nil] at lhs
  exact (by decide +kernel : rev b a ≠ rev a b) lhs

/-- The two parent theories have the same untyped rewrite body.
Their parameter declarations differ, so the very same replacement
requires different orders. An isolated list of bodies is insufficient. -/
theorem needs_declarations :
    ¬ ∃ f : Option (List RewriteRule) → Replacement → Option (List RewriteRule),
      ∀ s : Scope, f (ParametricBodies.rewrites? s.rules) row = projected s := by
  rintro ⟨f,works⟩
  exact different ((works (source false)).symm.trans (works (source true)))

def inside (x : Pattern) := Pattern.apply "Box" [.lambda (some "keep") x]

def guarded (claim : Judgments.Claim) (x y : Pattern) : Written Rule :=
  Written.mk [] .nil
    {label := "Step", context := [],
     hypotheses := [.proving claim [sort] (some (sort,sort)) x y],
     goal := .rewriting (inside x) (inside y)}

def program (claim : Judgments.Claim) (change : Replacement)
    (x : Pattern := pair (.bvar 0) a) : ParametricDeclarations.Source :=
  let sig := source false
  let input : Theory := ⟨"Base",[],.extend none []⟩
  let extend : Theory := ⟨"Change",[⟨"arg",["Base"]⟩],.ref "arg"⟩
  let goal : Theory := ⟨"Use",[],.apply ["Change"] [.apply ["Base"] []]⟩
  ParametricAssembly.Source.mk ⟨[],"Application",[input,extend,goal],some (["Use"],[])⟩
    [("Base",[.types sig.sorts,.terms sig.constructors,.rewrites [guarded claim x (pair a (.bvar 0))]]),
     ("Change",[.replacements [change]]),("Use",[])]

def assembled (s : ParametricDeclarations.Source) := do
  ParametricDeclarations.read [] (← ParametricDeclarations.assemble s)

def test (claim : Judgments.Claim) : Option (ParametricDecode.Context × Bool) := do
  let input := program claim row
  let entry ← (ParametricDeclarations.assemble input).toOption
  let parts ← (entry.inputs.mapM (ParametricAssembly.provide (fun _ => none) Except.ok)).toOption
  let linked ← (ParametricAssembly.assemble entry.checks [] entry.links parts).toOption
  let selected ← (assembled input).toOption
  let c ← (ParametricRelations.supply selected.declarations).toOption
  let [actual] := linked.spelling.rules | none
  let labels := linked.constructors.map (fun d => (d.origin.application,d.origin.position,d.label))
  return (c,labels == [(1,0,"A"),(1,1,"Rev"),(1,2,"B"),(1,3,"Box")] &&
    decide (actual = guarded claim (rev a (.bvar 0)) (rev (.bvar 0) a)))

#guard [Judgments.Claim.path,.holds .step].all fun k =>
  (test k).any fun (c,ok) =>
    ok && Mettapedia.GSLT.Compilation.Correctness.ParametricVisits.complete c.families c.signature 0
#guard !(assembled (program .path (replacement ["left"]))).isOk
#guard !(assembled (program .path row (.apply "Pair" [a]))).isOk

def wrongSort : Replacement :=
  {row with rule := {row.rule with params :=
    [.simple "right" (.base "Box"),.simple "left" (.base "Term")]}}

def wrongBinder : Replacement :=
  ⟨"Box",{label := "Container",category := "Term",syntaxPattern := [],
           params := [.simple "body" (.arrow (.base "Term") (.base "Term"))]}⟩

#guard !(assembled (program .path wrongSort)).isOk
#guard !(assembled (program .path wrongBinder)).isOk

#print axioms needs_declarations

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricReplacements.Controls
