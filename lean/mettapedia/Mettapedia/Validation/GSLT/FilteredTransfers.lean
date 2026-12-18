module

public import Mettapedia.GSLT.Compilation.Correctness.DiagramMapReader
public import Mettapedia.Validation.GSLT.DependentDiagram

/-!
# Maps between differently indexed declarations

The source has a single vertex. The middle diagram has two vertices
and two parallel arrows which identify a pair of earlier channels.
The final diagram again has one vertex. Two distinct interpretations
from the source agree only after passing through the middle arrows.
Returning to a single vertex has to respect that identification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FilteredTransfers

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open PresentedRoutes (Scheme)
open DependentJudgments.Public (Vertex View)
open DependentJudgments.Public.ChannelMap (Data reader)
open Mettapedia.Validation.GSLT.DependentJudgments (report)
open DependentGrowth (shift identify)
open DependentDiagram (files first swapped)

def solo : Scheme 0 Data := ⟨[],[]⟩

def growing : Scheme 1 Data :=
  ⟨[⟨0,1,identify⟩,⟨0,1,identify⟩],[⟨0,1,[0],[1]⟩]⟩

def source (_ : Fin 1) : Vertex := files 0
def middle (_ : Fin 2) : Vertex := files 1
def target (_ : Fin 1) : Vertex := files 1

def earlier (d : Data) : Scheme.Translation 0 1 Data := ⟨fun _ => 0,fun _ => d⟩

def identityView : Data := {identify with moves := [0,1]}

def later (collapse : Bool) : Scheme.Translation 1 0 Data :=
  ⟨fun _ => 0,fun i => if i = 0 && collapse then identify else identityView⟩

def through (d : Data) : Scheme.Translation 0 0 Data := ⟨fun _ => 0,fun _ => d⟩

def destinations {A B : View 1} (f : A ⟶ B) :=
  (List.finRange (A.profile.roles .reduction).length).map fun i => (f.locate .reduction i).val

def run : Decode Nat := do
  let some X := DependentJudgments.Public.Diagram.direct 1 solo source 4096 64 0
    | throw "no source"
  let some Y := DependentJudgments.Public.Diagram.direct 1 growing middle 4096 64 8
    | throw "no growing view"
  let some Z := DependentJudgments.Public.Diagram.direct 1 solo target 4096 64 0
    | throw "no receiving view"
  let level := Nat.pair 0 64
  let load := fun d =>
    (earlier d).present (reader 1) X.checked Y.checked (fun _ => level) 8
  let leave := fun c =>
    (later c).present (reader 1) Y.checked Z.checked (fun _ => level) 0
  let route := fun d =>
    (through d).present (reader 1) X.checked Z.checked (fun _ => level) 0
  let some p := load first | throw "missing first interpretation"
  let some q := load swapped | throw "missing alternate interpretation"
  let some h := leave true | throw "missing coherent projection"
  let some direct := route (shift false [0,0]) | throw "missing composite"
  let some old := route first | throw "missing unmerged interpretation"
  let left := p.family.comp h.family
  let right := q.family.comp h.family
  report "filtering interpreted diagrams" [
    ("distinct first actions",p.family.target 0 == q.family.target 0 &&
      destinations (p.family.action 0).1 == [0,1] && destinations (q.family.action 0).1 == [1,0]),
    ("equal map after transport",p.family.same q.family 8),
    ("coherent projection",h.family.ready 0),
    ("incompatible projection",(leave false).isNone),
    ("incorrect field",(load (shift true [0,1])).isNone),
    ("composite action",left.same direct.family 0),
    ("other composite",right.same direct.family 0),
    ("unmerged action",!left.same old.family 0),
    ("left unit",((Scheme.Family.identity X.checked).comp p.family).same p.family 8),
    ("right unit",(h.family.comp (Scheme.Family.identity Z.checked)).same h.family 0)]

end Mettapedia.Validation.GSLT.FilteredTransfers
