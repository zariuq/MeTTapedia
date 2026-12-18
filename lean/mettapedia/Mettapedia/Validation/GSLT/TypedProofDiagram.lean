module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofRequests
public import Mettapedia.Validation.GSLT.InterpretedDiagram

/-!
# An equation on proofs that first holds at a later stage

The two paths into stage two have identical actions on the selected
terms. One occurrence uses Here and the other uses Again. Their images
at stage three use the same declaration after a merge. The comparison
is checked on both a closed proof and an open one with a local binder
and a free parameter.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TypedProofDiagram

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.Control.OperatorTemplates (Rule term)
open AuthoredStages.Roots (Record)
open Mettapedia.GSLT.IndexedOperational.EventSpan (Test)
open AuthoredStages.Roots.Table (Specification Object equality reader value)
open PresentedRoutes (Scheme Words)
open DependentJudgments (report)
open InterpretedDiagram (document direct expanded a b c)

def swap : Rule := ⟨"Pair",2,.apply "View" [.bvar 1,.bvar 0],rfl⟩
def letters : List Rule := [⟨"A",0,c,rfl⟩,⟨"B",0,c,rfl⟩]

def rules (i : Fin 4) :=
  let written := document i
  let body := written.input.main.replace "u:T, v:T |- (Keep u v) ~> v"
    "x:T, y:T |- (Keep (Wrap y) x) ~> x"
  let final := if i.val = 3 then body.replace
    "Again . x:T, y:T |- (Keep (Wrap y) x) ~> x;" "" else body
  {written with input := ⟨[],final⟩}

def typ := TypeExpr.base "T"

def subject (i : Fin 4) (x y : Pattern) : Pattern := match i.val with
  | 0 => .apply "Pair" [x,y]
  | 1 => .apply "View" [y,x]
  | _ => .apply "Keep" [.apply "Wrap" [y],x]

def sample (i : Fin 4) (j : Nat) (isOpen : Bool) : Record.Request :=
  let x := if isOpen then Pattern.bvar 0 else if i.val = 3 then c else a
  let y := if isOpen then Pattern.fvar "parameter" else if i.val = 3 then c else b
  let bindings := if i.val = 0 then [("y",y),("x",x)] else [("x",x),("y",y)]
  Record.Request.mk (if isOpen then [("parameter",typ)] else []) (if isOpen then [typ] else [])
    typ typ (subject i x y) (.rule j bindings []) x

def file (i : Fin 4) : AuthoredStages.Roots.Table.File Nat :=
  let rows := [sample i 0 false,sample i 0 true]
  AuthoredStages.Roots.Table.File.mk (rules i)
    (if i.val = 2 then rows ++ [sample i 1 false,sample i 1 true] else rows)

def first : Specification := ⟨⟨[swap],id,id⟩,[0,1]⟩
def next : Specification := ⟨⟨[expanded],id,id⟩,[0,1]⟩
def middle : Specification := ⟨⟨[direct],id,fun _ => 1⟩,[2,3]⟩
def collapse : Specification := ⟨⟨letters,id,fun _ => 0⟩,[0,1,0,1]⟩

def diagram (early : Bool) : Scheme 3 Specification :=
  ⟨[⟨0,1,first⟩,⟨1,2,next⟩,⟨0,2,middle⟩,⟨2,3,collapse⟩],
    if early then [⟨0,2,[0,1],[2]⟩] else [⟨0,3,[0,1,3],[2,3]⟩]⟩

def D := diagram false
def cone : Words D.graph.Index D.edges where
  path i := match (D.graph.name i).val with
    | 0 => [0,1,3]
    | 1 => [1,3]
    | 2 => [3]
    | _ => []
  proof i := if i.val = 2 then [(0,[],[])] else []

def candidate := Nat.pair (AuthoredStages.RuleObservations.File.direct 4096) 0

def cached : PresentedRoutes.DiagramReader Object Specification equality :=
  ⟨fun table _ => some table,AuthoredStages.Roots.Table.read⟩

def ask (objects : Fin 4 → Object) (i j : Nat) (test : Test) : Bool :=
  let selection : D.graph.Selection cached := ⟨objects,fun _ => 0,fun _ => 0⟩
  let origin : Bool → D.graph.Index := fun z => D.graph.point (if z then 2 else 0)
  (AuthoredStages.Roots.Table.submit selection D.objects D.nonempty D.edges origin (fun _ => D.member _)
    (fun z => if z then j else i) (fun _ : Fin 1 => false)
    (fun _ => true) (fun _ => test) cone 0).isSome

def slots {A B : Object} (f : A ⟶ B) :=
  (List.finRange A.size).map (fun i => (value f i).val)

/-- Read the position vectors from the checked arrows, including the
two composites on either side of the final identification. -/
def inspect : Decode (Nat × List (List Nat)) := do
  let some q := D.inspectCone (reader Nat) file (fun _ => candidate,fun _ => 0) cone
    | throw "the later equation did not hold"
  let p := (q.arrows ⟨0,by decide +kernel⟩).2
  let v := (q.arrows ⟨1,by decide +kernel⟩).2
  let d := (q.arrows ⟨2,by decide +kernel⟩).2
  let u := (q.arrows ⟨3,by decide +kernel⟩).2
  let long := equality.combine p v
  let before := q.objects 0
  let atWide := q.objects 2
  let wrong : Specification := {middle with slots := [0,1]}
  let absent : Specification := {middle with slots := [2]}
  let permuted : Specification := {middle with slots := [3,2]}
  let leg := fun spec => (AuthoredStages.Roots.Table.read before atWide spec 0).isSome
  let free := [("x",typ),("w",typ)]
  let shadow := ("x",TypeExpr.base "Other") :: free
  let same := Record.same middle.syntaxMap
  let missing := {(sample 0 0 true) with ambient := []}
  let some rows := (diagram true).connections (reader Nat) q.objects (fun _ => 0)
    | throw "unchanged local maps failed"
  let early : (diagram true).Reading equality := ⟨q.objects,rows⟩
  let count ← report "typed support" [
    ("all support slots",before.size == 2 && atWide.size == 4 && (q.objects 3).size == 2),
    ("same observations of terms",(List.finRange before.size).all fun i =>
      let source := (before.rows i).data.before
      term long.val.images source == term d.val.images source),
    ("different declarations",!equality.compare long d),
    ("different observations before the merge",!(diagram true).agrees early.interpreted),
    ("same observations later",equality.compare (equality.combine long u) (equality.combine d u)),
    ("missing application",!leg absent),
    ("wrong slot",!leg permuted),
    ("wrong rule",!leg wrong),
    ("open context",same free free.reverse),
    ("shadowed sort",!same free shadow),
    ("extra binding",!same free (("other",typ)::free)),
    ("no ambient context",(missing.issue before.stage 0).isEmpty),
    ("proofs agree after merge",ask q.objects 0 2 .same),
    ("same open input",ask q.objects 1 3 (.meet .source .source)),
    ("same open output",ask q.objects 1 3 (.meet .target .target)),
    ("distinct endpoints",!ask q.objects 1 3 (.meet .target .source)),
    ("open and closed differ",!ask q.objects 0 3 (.meet .source .source)),
    ("position absent",!ask q.objects 1 4 .same)]
  let a := (q.arrows ⟨0,by decide +kernel⟩).1
  let b := (q.arrows ⟨1,by decide +kernel⟩).1
  let c := (q.arrows ⟨2,by decide +kernel⟩).1
  let last := (q.arrows ⟨3,by decide +kernel⟩).1
  return (count,[slots a,slots b,slots c,slots last,slots (a ≫ b),slots (a ≫ b ≫ last),slots (c ≫ last)])

def run : Decode Nat := inspect.map Prod.fst

end Mettapedia.Validation.GSLT.TypedProofDiagram
