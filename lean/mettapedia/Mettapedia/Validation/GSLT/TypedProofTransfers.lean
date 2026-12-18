module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofAgreement
public import Mettapedia.Validation.GSLT.TypedProofDiagram

/-!
# Proof transfer through different index categories

An interpretation sends both ends of a two-stage presentation to the
same intermediate vocabulary. The two legs initially choose different
proofs. The four-stage language identifies these proofs later. Sending
the resulting family to a one-stage language also identifies the letters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TypedProofTransfers

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.IndexedOperational.EventSpan (Test)
open AuthoredStages.Roots (Interpretation)
open AuthoredStages.Roots.Table (Specification Object equality reader present transfer transferAll forward)
open AuthoredStages.Roots.Table.Agreement (compareTable)
open PresentedRoutes (Scheme Words)
open PresentedRoutes.NamedGraph.Selection (Translation LocalMaps)
open DependentJudgments (report)
open TypedProofDiagram (first next middle collapse D cone candidate cached file)

def pair : Scheme 1 Specification := ⟨[⟨0,1,first⟩],[]⟩
def point : Scheme 0 Specification := ⟨[],[]⟩

def through (spec : Specification) : Translation (Fin 2) (Fin 4) Specification where
  destination _ := 2
  declaration i := if i.val = 0 then spec else next
  choice _ := 0

def merged (spec : Specification) : Specification :=
  ⟨spec.syntaxMap.comp collapse.syntaxMap,[0,1]⟩

def merge : Translation (Fin 4) (Fin 1) Specification where
  destination _ := 0
  declaration i := match i.val with
    | 0 => merged middle
    | 1 => merged next
    | 2 => collapse
    | _ => ⟨Interpretation.identity,[0,1]⟩
  choice _ := 0

def direct : Translation (Fin 2) (Fin 1) Specification where
  destination _ := 0
  declaration i := merged (if i.val = 0 then middle else next)
  choice _ := 0

def run : Decode Nat := do
  let some q := D.inspectCone (reader Nat) file (fun _ => candidate,fun _ => 0) cone
    | throw "the typed stages did not check"
  let early : pair.graph.Selection cached :=
    ⟨fun i => q.objects i.castSucc.castSucc,fun _ => 0,fun _ => 0⟩
  let wide : D.graph.Selection cached := ⟨q.objects,fun _ => 0,fun _ => 0⟩
  let late : point.graph.Selection cached := ⟨fun _ => q.objects 3,fun _ => 0,fun _ => 0⟩
  let a := LocalMaps.read early wide (through middle) cached
  let b := LocalMaps.read wide late merge cached
  let c := LocalMaps.read early late direct cached
  let wrong := LocalMaps.read early wide (through {middle with slots := [0,1]}) cached
  let src : Fin 3 → pair.graph.Index := fun i => pair.graph.point (if i.val = 1 then 1 else 0)
  let begin : Fin 3 → Nat := fun _ => 1
  let check := fun goal => (present a src begin D.objects D.nonempty D.edges (fun _ => D.member _)
    (fun _ : Fin 2 => 0) (fun i => i.succ) (fun _ => goal) cone).isSome
  let sites := fun _ : Fin 3 => point.graph.point 0
  let ranked := fun asks => (forward (a.comp b) src asks point.objects point.nonempty point.edges
    (fun _ => point.member _) (fun _ : Fin 2 => 0) (fun i => i.succ) (fun _ => .same) 0).isSome
  let same := fun i j => transfer a i j == transfer c i j
  let some reported := transferAll a src begin | throw "one initial position was missing"
  let some left := transferAll (a.comp b) src begin | throw "the merged positions were missing"
  let some right := transferAll c src begin | throw "the direct positions were missing"
  let base := q.objects 0
  let some i := (List.finRange base.size).head? | throw "no proof to repeat"
  let copies : Object := ⟨base.stage,2,fun _ => base.rows i⟩
  let two : point.graph.Selection cached := ⟨fun _ => copies,fun _ => 0,fun _ => 0⟩
  let action := fun slots => LocalMaps.read two two
    (⟨id,fun _ => ⟨Interpretation.identity,slots⟩,fun _ => 0⟩ :
      Translation (Fin 1) (Fin 1) Specification) cached
  let fixed := LocalMaps.identity two
  let transposed := action [1,0]
  let joined := action [0,0]
  let agrees := fun x y => (compareTable x y (point.graph.point 0) 2 0).isSome
  report "transfer of typed proofs" [
    ("duplicate proof slots stay distinct",!agrees fixed transposed && !agrees fixed joined),
    ("twice transposed",agrees (transposed.comp transposed) fixed),
    ("later identification",agrees (transposed.comp joined) joined),
    ("an invalid earlier slot cannot be identified",!agrees ((action [2,0]).comp joined) joined),
    ("comparison of a composite and a direct leg",
      (compareTable (a.comp b) c (src 0) 2 0).isSome && (compareTable (a.comp b) c (src 1) 2 0).isSome),
    ("first and third use the same leg",(List.ofFn reported) == [3,1,3]),
    ("earlier proof positions differ",reported 0 != reported 1),
    ("same after merge",List.ofFn left == [1,1,1]),
    ("direct and composite agree",List.ofFn left == List.ofFn right),
    ("identity on ordered occurrences",(transferAll (LocalMaps.identity late) sites left).any
      fun out => List.ofFn out == List.ofFn left),
    ("only one early leg changes its index",!same (src 0) 1 && same (src 1) 1),
    ("different declarations", (transferAll wrong src begin).isNone),
    ("source position absent",(transferAll a src (fun i => if i.val = 2 then 7 else 1)).isNone),
    ("coincidence after transport",check .same),
    ("same typed target",check (.meet .target .target)),
    ("target is not a request",!check (.meet .target .source)),
    ("found by rank",ranked begin),
    ("closed and open remain distinct",!ranked (fun i => if i.val = 1 then 0 else 1)),
    ("all final squares",D.edges.all fun k => merge.square cached wide late k 0 == some true),
    ("earlier square checked in the last language",direct.square cached early late 0 0 == some true)]

end Mettapedia.Validation.GSLT.TypedProofTransfers
