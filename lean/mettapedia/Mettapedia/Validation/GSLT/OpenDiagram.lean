module

public import Mettapedia.GSLT.Compilation.Correctness.OpenDiagramSearch
public import Mettapedia.GSLT.Compilation.Correctness.ParallelTower
public import Mettapedia.GSLT.Compilation.Correctness.SharedReadings
public import Mettapedia.GSLT.Compilation.Correctness.DelayedTransfers
public import Mettapedia.Validation.GSLT.FilteredTransfers

/-!
# Reading a finite question from a growing sequence of files

The initial interpretation changes the judgment and its argument
expressions. Each later extension adds a fresh unary predicate. The two
generators at each height have separate names and share one interpretation.
The question compares maps into the first two vertices. A later request
checks the transition between two larger, different signatures.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.OpenDiagram

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open PresentedRoutes
open PresentedRoutes.NamedGraph.Selection (vertex)
open DependentJudgments.Public (Vertex ChannelMap Probe)
open DependentJudgments.Public.ChannelMap (Support)
open Mettapedia.Validation.GSLT.DependentJudgments (report)
open DependentDiagram (files first view)
open FilteredTransfers (identityView)

def name (i : Nat) := s!"seen{i}"

def source (n : Nat) :=
  let extra := String.join ((List.range n).map fun i => s!" {name i}[index : Nat];")
  view.replace "TagValue k];" ("TagValue k];" ++ extra)

def inputs : Nat → Vertex
  | 0 => files 0
  | n+1 => { files 1 with input := ⟨[],source n⟩ }

def labels : Nat → ChannelMap.Data
  | 0 => first
  | n+1 =>
    let images := (List.range n).map fun i => (name i,⟨name i,[ArgumentMaps.x]⟩)
    let t := identityView.templates
    { identityView with templates := {t with judgments := t.judgments ++ images} }

abbrev graph := ParallelTower.graph labels

def listing := ParallelTower.selected labels (ChannelMap.reader 1) inputs
  (fun _ => Vertex.direct 4096 64) (fun _ => Nat.pair 0 64)

def reading := listing.byVertex (listing.recorded [0,1,2,3,4])

def sites : List graph.Index := [graph.point 0,graph.point 1]

def simultaneous (p : reading.present sites.toFinset) : Decode Nat := do
  let i : sites.toFinset := ⟨graph.point 0, List.mem_toFinset.mpr List.mem_cons_self⟩
  let j : sites.toFinset := ⟨graph.point 1,
    List.mem_toFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  let A := vertex p i
  let B := vertex p j
  let some f := ChannelMap.interpret A B first (Nat.pair 0 64)
    | throw "missing arrow between the selected endpoints"
  let qs : Fin 1 → Probe.Question (vertex p) :=
    fun _ => ⟨.compare A i j (𝟙 A) f.1,Support.identity A,f.2⟩
  let some g := ChannelMap.interpret A B DependentDiagram.swapped (Nat.pair 0 64)
    | throw "missing second interpretation"
  let some h := ChannelMap.interpret B B DependentGrowth.identify (Nat.pair 0 64)
    | throw "missing later identification"
  let t := ChannelMap.equality 1
  let unit : t.Arrow B B := ⟨𝟙 B,t.ident _⟩
  report "supported comparisons" [
    ("shared receiving stage",
      DependentJudgments.Public.OpenDiagram.check sites (by simp [sites]) [0,1] p qs 8 4 [0]),
    ("already equal",decide (t.delayed f f h [] = .yes)),
    ("may merge",decide (t.delayed f g h [false,false] = .pending)),
    ("merged",decide (t.delayed f g h [false,true] = .yes)),
    ("remain distinct",decide (t.delayed f g unit [] = .no))]

def run : Decode Nat := do
  if valid : reading.offered sites.toFinset then
    let some A := reading.object 2 | throw "second extension unreadable"
    let some B := reading.object 4 | throw "fourth extension unreadable"
    let carry := fun d => ChannelMap.interpret A B d (Nat.pair 0 64)
    let joint ← simultaneous ((reading.offered_iff _).mp valid)
    let c ← report "an open tower of dependent signatures" [
      ("first additional predicate",A.L.judgments.length == 2),
      ("three additional predicates",B.L.judgments.length == 4),
      ("typed interpretation",(carry (labels 2)).isSome),
      ("missing image",(carry identityView).isNone),
      ("parallel law at a later height",reading.law 2)]
    return c + joint
  else throw "first pair unavailable"

end Mettapedia.Validation.GSLT.OpenDiagram
