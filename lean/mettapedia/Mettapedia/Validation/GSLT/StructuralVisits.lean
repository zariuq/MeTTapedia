module

public import Mettapedia.Validation.GSLT.AuthoredSteps
public import Mettapedia.Validation.GSLT.DependentJudgments
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapExamples
public import Mettapedia.GSLT.Compilation.Correctness.VisitChoices

/-!
# Repeated scoped calls across an interpretation

A rule visits a scoped redex once per member of a bag. Two equal
members require two separate visits. Target positions are reversed,
the two constants merge and the sort name changes. The interpreter
has to recover all receiving sites from the two declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.StructuralVisits

open Mettapedia.OSLF.MeTTaIL Syntax Match Engine ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open AuthoredStages (Stage SymbolMap)
open AuthoredStages.Structural (Table)
open AuthoredStages.Structural.Examples (read)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.Validation.GSLT.DependentJudgments (report)

def first :=
  "Module Earlier {
     Theory Calls() {
       Types { T; }
       Terms {
         A . |- \"letter\" : T;
         B . |- \"letter\" : T;
         Same . x:T, y:T |- \"same\" x y : T;
         Send . xs:HashBag(T), ^x.p:[T -> T -> T] |- \"send\" xs p : T;
       }
       Rewrites {
         Agree . t:T |- (Same t t) ~> t;
         Exchange . xs:HashBag(T), f:T -> T -> T |
           forAll(xs,m,scopedStep([T,T],T,(Same ?f[#1,#0] #1),#1))
           |- (Send {...xs} ^x.^y.?f[y,x]) ~> A;
       }
     }
     theory Calls()
   }"

def second :=
  "Module Later {
     Theory Images() {
       Types { V; }
       Terms {
         C . |- \"letter\" : V;
         Test . x:V, y:V |- \"same\" x y : V;
         Give . xs:HashBag(V), ^x.p:[V -> V -> V] |- \"send\" xs p : V;
       }
       Rewrites {
         Forward . xs:HashBag(V), f:V -> V -> V |
           forAll(xs,m,scopedStep([V,V],V,(Test ?f[#1,#0] #1),#1))
           |- (Give {...xs} ^x.^y.?f[y,x]) ~> C;
         Agree . t:V |- (Test t t) ~> t;
       }
     }
     theory Images()
   }"

def change : Table where
  sorts := [("T","V")]
  constructors := [("Same","Test"),("Send","Give"),("A","C"),("B","C")]
  rewrites := [("Exchange","Forward")]
  positions := [1,0]

def caller (A : Stage) (elements : List Pattern) (index : Nat := 1) :
    Decode A.Visit := do
  let t := TypeExpr.base "T"
  let xs := Pattern.collection .hashBag elements none
  let before := Pattern.apply "Send" [xs,.lambda (some "z") (.lambda (some "w") (.bvar 0))]
  let some root := A.definition.rewrites[1]? | throw "no sender"
  let some bs := (Inputs.schematic.matchLeft root before).find? fun found =>
      found.lookup "xs" == some xs && found.lookup "f" == some (.bvar 0)
    | throw "missing collection or body"
  let value := Pattern.bvar index
  let calls := elements.map fun el =>
    Witness.premiseStep (.rule 0 [("t",value)] []) value [] (bindParameter bs "m" el)
  let positions := 1 :: List.replicate elements.length 0
  return ⟨⟨.empty,[t],t,t⟩,before,.rule 1 bs [.forAll calls],.apply "A" [],
    AuthoredSteps.steps t positions A.entry.installation⟩

def run : Decode Nat := do
  let some early := read first | throw "source failed"
  let some later := read second | throw "receiver failed"
  let some f := change.interpret early later | throw "map failed"
  let A := Table.unrestricted early
  let elements := [Pattern.bvar 0,.bvar 0,.apply "B" []]
  let p ← caller A elements
  let bad ← caller A elements 0
  let options := f.choices p.sites 0
  let some ys := options.head? | throw "no receiving choices"
  let q := f.send p ys
  let wrong := {q with question := {q.question with ambient := []}}
  let wrongSort := {q with question := p.question}
  let moved := f.send bad ys
  report "structural interpretation" [
    ("raw", checkStep A.provider A.definition p.before p.proof == some p.after),
    ("source", p.verify 0),
    ("scoped request", !bad.verify 0),
    ("all receiving sites", options.all fun zs => f.sends p.sites zs && (f.send p zs).verify 0),
    ("position permutation", ys.map (·.position) == [0,1,1,1]),
    ("retained multiplicity", !f.sends p.sites (ys.take 3)),
    ("reordered positions", !f.sends p.sites ys.reverse),
    ("translated ambient scope", q.question.ambient == [.base "V"]),
    ("merged conclusion", q.after == .apply "C" []),
    ("translated proof", q.verify 0),
    ("empty scope", !wrong.verify 0),
    ("wrong sort", !wrongSort.verify 0),
    ("changed child", !moved.verify 0)]

end Mettapedia.Validation.GSLT.StructuralVisits
