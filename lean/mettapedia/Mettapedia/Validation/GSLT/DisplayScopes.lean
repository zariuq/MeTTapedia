module

public import Mettapedia.GSLT.Compilation.Correctness.EntryPresentation
public import Mettapedia.Validation.GSLT.AuthoredSteps
public import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees

/-!
# Constructor labels, lexical binders and local freshness in one source

A and B denote both constants and the two binders of a constructor.
The guard A # p leaves B available to p. Swapping the two binders
changes the occurrence arguments in the source. It leaves the result
and the availability of the following premise unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.DisplayScopes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar (Entry Reader Files)
open AuthoredSteps (Sample proposal steps atom)

def text := include_str "../../../../../metta/gslt/examples/DisplayScopes.module"

def source (swap : Bool) :=
  if swap then text.replace "^[A,B].\"Pair\"(p,\"Pair\"(A,B))"
    "^[B,A].\"Pair\"(p,\"Pair\"(A,B))" else text

def pair (x y : Pattern) := Pattern.apply "Pair" [x,y]
def keep (p : Pattern) := Pattern.apply "Keep" [.lambda (some "B") p]
def sort := TypeExpr.base "T"

def subject (outer inner : String) (p a b : Pattern) :=
  Pattern.lambda (some outer) (.lambda (some inner) (pair p (pair a b)))

def test (swap nested : Bool) (p answer : Pattern) : Sample :=
  let (a,b) := if swap then (Pattern.bvar 0,Pattern.bvar 1) else (.bvar 1,.bvar 0)
  let inputs := [("p",p)]
  let calls := if nested then
    [Witness.premiseStep (.rule 2 [] []) (keep (pair (.bvar 0) (atom "B"))) [] inputs] else []
  let before := Pattern.apply (if nested then "Probe" else "Guard") [subject "x" "y" p a b]
  Sample.mk [] sort before (.rule (if nested then 1 else 0) inputs calls)
    (keep answer) (if nested then [1,2] else [0]) true

def inspect (swap : Bool) (e : Entry) : Decode Nat := do
  let .ok resolved := ModuleGrammar.Resolution.read e | throw "no checked named presentation"
  let named := resolved.named.language
  let s ← proposal e
  let c ← s.issue
  let lang := c.chosen.language
  let [decl,step,pairRule] := lang.rewrites | throw "missing rule"
  let [sourceDecl,sourceStep,_] := named.rewrites | throw "unreadable named rule"
  let [ex] := named.equations | throw "missing equation"
  let some guard := named.terms.find? (·.label == "Guard") | throw "missing constructor"
  let expected : List TermParam := [.multiAbstractionNamed ["A","B"] "body" (.arrow sort (.arrow sort sort))]
  let (a,b) := if swap then (Pattern.bvar 0,Pattern.bvar 1) else (.bvar 1,.bvar 0)
  let labels := if swap then ("B","A") else ("A","B")
  let left := Pattern.apply "Guard" [subject labels.1 labels.2 (.fvar "p") a b]
  let fresh := Premise.freshness ⟨"A",.fvar "p"⟩
  let given := Pattern.apply "Keep" [.lambda (some "B") (pair (.bvar 0) (atom "A"))]
  let first := Pattern.apply "Keep" [.lambda (some "A") (pair (.bvar 0) (atom "A"))]
  let last := keep (pair (.bvar 0) (atom "B"))
  let names := lang.rewrites.map (·.name)
  let spine := fun (r : RewriteRule) => r.bindings.any fun d =>
    d.dependencies == [("p",[sort])] && d.occurrences.map (·.arguments) == [[b],[.bvar 0]]
  let accepted := fun (q : Sample) =>
    AuthoredFormation.execute .empty .empty [] sort sort q.argument q.proof q.expected
      s (steps sort q.sites) 0
  let agrees := fun (q : Sample) (result : Pattern) =>
    AuthoredFormation.compareResult .empty .empty [] sort sort q.argument q.proof result
      s (steps sort q.sites) 0
  let one := test swap false b (.bvar 0)
  let more := test swap true b (.bvar 0)
  let checks := [
    ("group declaration",guard.params == expected),
    ("concrete notation",guard.syntaxPattern == [.terminal "guard",.nonTerminal "body"]),
    ("named rule",sourceDecl.left == left && decl.left == left),
    ("local guard",e.language.rewrites.head?.any (fun r => r.premises == [fresh])),
    ("remaining premises",sourceDecl.premises.isEmpty && decl.premises.isEmpty),
    ("retained argument",spine sourceDecl && spine decl && spine step),
    ("scoped request",sourceStep.premises == [.congruence given last] &&
      step.premises == [.congruence given last]),
    ("bound A and constructor A",pairRule.left == first && pairRule.right == last),
    ("law retains binders",LanguageDef.Source.patternBinderNames ex.left == ["A","B"] &&
      LanguageDef.Source.patternBinderNames ex.right == ["B","A"]),
    ("ordered rules",names == ["Without","Inspect","Witness"]),
    ("retained B",accepted one),
    ("repeated B",accepted (test swap false (pair b b) (pair (.bvar 0) (.bvar 0)))),
    ("excluded A",!accepted (test swap false a (.bvar 0))),
    ("constant A",accepted (test swap false (atom "A") (atom "A"))),
    ("constant B",accepted (test swap false (atom "B") (atom "B"))),
    ("wrong result",!accepted (test swap false b (atom "B"))),
    ("renamed result",agrees one (.apply "Keep" [.lambda (some "z") (.bvar 0)])),
    ("renaming cannot change the variable",!agrees one (.apply "Keep" [.lambda (some "z") (.bvar 1)])),
    ("subsequent premise",accepted more),
    ("subsequent premise with A",!accepted (test swap true a (.bvar 0))),
    ("missing premise",!accepted {more with proof := .rule 1 [("p",b)] []}),
    ("wrong ordinal",!accepted {one with proof := .rule 1 [("p",b)] []})]
  let bad := (checks.filter (!·.2)).map Prod.fst
  unless bad.isEmpty do throw s!"failed {bad}"
  return checks.length

def parsed (swap : Bool) (files : Files Atom) : Decode Nat := do
  let some entry := Reader.ordinary .nominal files | throw "no ordinary presentation"
  inspect swap entry

def chart (swap : Bool) : Decode Nat := do
  let some reader := ModuleGrammar.Notation.moduleReader | throw "missing grammar"
  let some answers := reader.entries 4096 ⟨[],source swap⟩ .nominal
    | throw "incomplete chart"
  if answers.isEmpty then throw "missing entry"
  return (← answers.mapM (inspect swap ·.2)).sum

end Mettapedia.Validation.GSLT.DisplayScopes
