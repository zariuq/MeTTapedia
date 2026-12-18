module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofSeparation
public import Mettapedia.Validation.GSLT.TypedProofTransfers

/-!
# Proof identity and equality of endpoints are independent observations

Two proofs distinguished by their origins merge without creating any
new equality of endpoints. Conversely, two differently labelled
instances of one rule can retain distinct occurrences even when all
their endpoints become equal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TypedProofSeparation

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open Mettapedia.GSLT.IndexedOperational.EventSpan (Test)
open AuthoredStages.Roots (Record)
open AuthoredStages.Roots.Table (Specification Object reader transferAll beforeAt afterAt)
open PresentedRoutes.NamedGraph.Selection (Translation LocalMaps)
open DependentJudgments (report)
open TypedProofDiagram (D cone candidate cached file sample subject collapse)
open TypedProofTransfers (point)
open InterpretedDiagram (a b)

def pair (A : AuthoredStages.Stage) (x y : Record A) : Object :=
  ⟨A,2,fun i => if i.val = 0 then x else y⟩

def push (s : Specification) : Translation (Fin 1) (Fin 1) Specification where
  destination _ := 0
  declaration _ := s
  choice _ := 0

def run : Decode Nat := do
  let some q := D.inspectCone (reader Nat) file (fun _ => candidate,fun _ => 0) cone
    | throw "the typed stages did not check"
  let input := q.objects 2
  let output := q.objects 3
  let first := sample 2 0 false
  let repeated := sample 2 1 false
  let swapped := {first with before := subject 2 b a, proof := .rule 0 [("x",b),("y",a)] [], after := b}
  let some x := (first.issue input.stage 0).head? | throw "first occurrence"
  let some y := (repeated.issue input.stage 0).head? | throw "alternative origin"
  let some z := (swapped.issue input.stage 0).head? | throw "exchanged variables"
  let some e := ((sample 3 0 false).issue output.stage 0).head? | throw "receiving proof"
  let left : point.graph.Selection cached := ⟨fun _ => pair input.stage x y,fun _ => 0,fun _ => 0⟩
  let right : point.graph.Selection cached := ⟨fun _ => pair input.stage x z,fun _ => 0,fun _ => 0⟩
  let receiver : point.graph.Selection cached := ⟨fun _ => pair output.stage e e,fun _ => 0,fun _ => 0⟩
  let fuse := LocalMaps.read left receiver (push {collapse with slots := [0,0]}) cached
  let keep := LocalMaps.read right receiver (push {collapse with slots := [0,1]}) cached
  let src : Fin 2 → point.graph.Index := fun _ => point.graph.point 0
  let positions := fun i : Fin 2 => i.val
  let before := fun s query => (beforeAt src positions query s 0).isSome
  let sameSource := Test.meet .source .source
  let sameTarget := Test.meet .target .target
  report "independent observations" [
    ("two declared proofs",!before left .same),
    ("same request",before left sameSource),
    ("same result",before left sameTarget),
    ("origins merge",(afterAt fuse src positions .same 0).isSome),
    ("separate input states",!before right sameSource),
    ("separate results",!before right sameTarget),
    ("occurrences stay distinct",!(afterAt keep src positions .same 0).isSome),
    ("inputs merge",(afterAt keep src positions sameSource 0).isSome),
    ("results merge",(afterAt keep src positions sameTarget 0).isSome),
    ("positions remain ordered",(transferAll keep src positions).any (fun out => List.ofFn out == [0,1]))]

end Mettapedia.Validation.GSLT.TypedProofSeparation
