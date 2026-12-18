module

public import Mettapedia.GSLT.Compilation.Correctness.EndpointReader
public import Mettapedia.Validation.GSLT.DependentJudgments

/-!
# Changing vocabularies in a filtered diagram

Two paths turn Pair(x,y) into Keep(Wrap(y),x). One first exchanges
the fields. At the common stage the two paths agree on every term
and choose different declarations with the same conclusion. A later
map merges the old constants. An altered template still proves the
rule but no longer respects the path equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.InterpretedDiagram

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.Control.OperatorTemplates (Rule)
open AuthoredStages.Structural (Event)
open AuthoredStages.Endpoint (Label equality Object)
open AuthoredStages.RuleObservations (File)
open PresentedRoutes (Scheme Words)
open DependentJudgments (report)

def first :=
  "Module Ordered {
     Theory Initial() {
       Types { T; }
       Terms {
         A . |- \"letter\" : T;
         B . |- \"letter\" : T;
         Pair . first:T, second:T |- \"pair\" first second : T;
       }
       Rewrites { Choose : (Pair x y) ~> x; }
     }
     Theory Switch(b:Initial) {
       b Replacements { Pair => View . second:T, first:T |- \"view\" second first : T; }
     }
     theory "

def wide :=
  "Module Wider {
     Theory Result() {
       Types { T; }
       Terms {
         A . |- \"letter\" : T;
         B . |- \"letter\" : T;
         Wrap . x:T |- \"wrap\" x : T;
         Keep . u:T, v:T |- \"keep\" u v : T;
       }
       Rewrites {
         Here . u:T, v:T |- (Keep u v) ~> v;
         Again . u:T, v:T |- (Keep u v) ~> v;
       }
     }
     theory Result()
   }"

def merged := wide.replace "A . |- \"letter\" : T;\n         B ." "C ."

def document (i : Fin 4) : File Nat := {
  input := ⟨[],match i.val with
    | 0 => first ++ "Initial() }"
    | 1 => first ++ "Switch(Initial()) }"
    | 2 => wide
    | _ => merged⟩
  table := .positions (if i.val < 2 then [some 1] else [some 1,some 2]) }

def expanded : Rule :=
  ⟨"View",2,.apply "Keep" [.apply "Wrap" [.bvar 0],.bvar 1],rfl⟩
def direct : Rule :=
  ⟨"Pair",2,.apply "Keep" [.apply "Wrap" [.bvar 1],.bvar 0],rfl⟩
def changed : Rule :=
  ⟨"Pair",2,.apply "Keep" [.apply "Wrap" [.apply "Wrap" [.bvar 1]],.bvar 0],rfl⟩

def diagram (ops : List Rule) : Scheme 3 Label :=
  ⟨[⟨0,1,.permutation "Pair" "View"⟩,
    ⟨1,2,.expression ⟨[expanded],[0],[]⟩⟩,
    ⟨0,2,.expression ⟨ops,[1],[]⟩⟩,
    ⟨2,3,.symbols {constructors := [("A","C"),("B","C")]}⟩],
    [⟨0,2,[0,1],[2]⟩]⟩

/-- The raw carrier includes undeclared uses of View. The restricted
source signature will only require the rule for Pair. -/
def graph (op : Rule) := diagram [op,expanded]

def D := graph direct

def cone (op : Rule) : Words (graph op).graph.Index (graph op).edges where
  path i := match ((graph op).graph.name i).val with
    | 0 => [0,1,3]
    | 1 => [1,3]
    | 2 => [3]
    | _ => []
  proof i := if i.val = 2 then [(0,[],[3])] else []

def a := Pattern.apply "A" []
def b := Pattern.apply "B" []
def c := Pattern.apply "C" []
def source := Pattern.apply "Pair" [a,b]
def target := Pattern.apply "Keep" [.apply "Wrap" [b],a]
def finalTerm := Pattern.apply "Keep" [.apply "Wrap" [c],c]
def event : Event :=
  ⟨source,source,[],⟨[],source,.rule 0 [("y",b),("x",a)] [],a⟩,a,a,0,0⟩

def cached := AuthoredStages.Endpoint.reader (fun p : AuthoredStages.Stage => fun _ => some p)

def ask (objects : Fin 4 → Object) (value : Pattern) : Bool :=
  let s : D.graph.Selection cached := ⟨objects,fun _ => 0,fun _ => 0⟩
  let origin : Bool → D.graph.Index := fun z => D.graph.point (if z then 3 else 0)
  (AuthoredStages.Endpoint.submit s D.objects D.nonempty D.edges origin (fun _ => D.member _)
    (fun z => if z then value else source) (fun _ : Fin 1 => false)
    (fun _ => true) (fun _ => .same) (cone direct) 0).isSome

def run : Decode Nat := do
  let some q := AuthoredStages.Endpoint.Finite.direct D document 4096 (cone direct)
    | throw "the four modules, their interpretations or the cone did not check"
  let p := (q.arrows ⟨0,by decide +kernel⟩).2
  let v := (q.arrows ⟨1,by decide +kernel⟩).2
  let immediate := (q.arrows ⟨2,by decide +kernel⟩).2
  let collapse := (q.arrows ⟨3,by decide +kernel⟩).2
  let through := p.compose v
  let some e := through.proof.val.event event | throw "no composite proof"
  let some f := immediate.proof.val.event event | throw "no direct proof"
  let some g := collapse.proof.val.event e | throw "no final proof"
  let checkAt := fun (i : Fin 4) (x : Event) =>
    checkStep .empty (AuthoredStages.Endpoint.here (q.objects i)).definition
      x.focus.first x.focus.proof == some x.focus.last
  let different := graph changed
  let some altered := different.connections cached q.objects (fun _ => 0)
    | throw "the altered operator is itself a legal interpretation"
  let wrong : different.Reading equality := ⟨q.objects,altered⟩
  let plain := diagram [direct]
  let some ordinary := plain.connections cached q.objects (fun _ => 0)
    | throw "the direct operator is itself a legal interpretation"
  let foreign : plain.Reading equality := ⟨q.objects,ordinary⟩
  let firstOnly := (ordinary ⟨2,by decide +kernel⟩).2
  let dormant := Pattern.apply "View" [a,b]
  let noEdit : Words D.graph.Index D.edges := { cone direct with proof := fun _ => [] }
  report "changing interpretation diagram" [
    ("first visit",checkAt 0 event),
    ("same operation on all terms",through.compare immediate),
    ("moved term",e.before == target && f.before == target),
    ("both receiving proofs",checkAt 2 e && checkAt 2 f),
    ("separate occurrences",match e.focus.proof,f.focus.proof with
      | .rule 0 ..,.rule 1 .. => true | _,_ => false),
    ("merged constants",collapse.proof.val.term a == c && collapse.proof.val.term b == c),
    ("mapped proof",checkAt 3 g && g.before == finalTerm && g.finish == c),
    ("after composition",(through.compose collapse).compare (immediate.compose collapse)),
    ("different wrapping",!different.agrees wrong.interpreted),
    ("foreign head",!plain.agrees foreign.interpreted &&
      through.proof.val.term dormant != firstOnly.proof.val.term dormant &&
      through.proof.val.term source == firstOnly.proof.val.term source),
    ("required equation",(D.index.explicitCone D.objects D.nonempty noEdit).isNone),
    ("search at selected paths",ask q.objects finalTerm),
    ("unmerged literal", !ask q.objects target)]

end Mettapedia.Validation.GSLT.InterpretedDiagram
