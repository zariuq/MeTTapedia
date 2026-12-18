module

public import Mettapedia.Validation.GSLT.DependentGrowth
public import Mettapedia.GSLT.Compilation.Correctness.DependentDiagram

/-!
# Reading a dependent diagram from the module grammar

The two theories use different indexed judgments. The interpretation
of the second field ignores its value and constructs an inhabitant
over the successor of the first field. The two reduction channels
have equal endpoints but distinct positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.DependentDiagram

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open PresentedRoutes (Scheme)
open Mettapedia.Validation.GSLT.DependentJudgments (report)
open DependentGrowth (initial shift identify)
open Public (Vertex View ChannelMap Probe)
open Public.ChannelMap (Support)
open Public.Diagram (Accepted)

def data :=
  "    Inductives {
      Nat parameters () indices () : Type {
        Zero () : Nat;
        Succ (n : Nat) : Nat;
      }
      TagValue parameters () indices (n : Nat) : Type {
        Tag (n : Nat) : TagValue n;
      }
    }\n"

def mark := "Module Before { Theory Mark() {\n" ++ data ++
  "    Judgments { mark[n : Nat] -> [v : TagValue n]; }
    Inferences { Make[n : Nat] |- mark(n, \"Tag\"(n)); }
  }
  theory Mark()
}"

def view := "Module After { Theory View() {\n" ++ data ++
  "    Judgments { view[k : Nat] -> [t : TagValue k]; }
    Inferences { Show[k : Nat] |- view(k, \"Tag\"(k)); }
  }
  theory View()
}"

def files (i : Fin 2) : Vertex :=
  if i = 0 then ⟨⟨[],mark⟩,some "Mark",initial,ModuleGrammar.Notation.source⟩
  else ⟨⟨[],view⟩,some "View",DependentGrowth.next false,ModuleGrammar.Notation.source⟩

def first := shift false [0,1]
def swapped := shift false [1,0]

def pair (d : ChannelMap.Data) : Scheme 1 ChannelMap.Data :=
  ⟨[⟨0,1,first⟩,⟨0,1,d⟩],[⟨0,1,[0],[1]⟩]⟩

abbrev D := pair first

def inspect (slots : Fin 2 → View 1) (d : ChannelMap.Data) :=
  let X := pair d
  let reader := ChannelMap.reader 1
  match X.connections reader slots (fun _ => Nat.pair 0 64) with
  | none => false
  | some edges => X.agrees (Scheme.Reading.interpreted (D := X) ⟨slots,edges⟩)

def compares (p : Accepted 1 D files) : Public.Diagram.Family (q := 1) p.data :=
  let A := p.data.objects 0
  let B := p.data.objects 1
  let f : Σ a : A ⟶ B, Support a := p.data.arrows ⟨0,by decide⟩
  let i := (⟨D.graph.point 0,D.member _⟩ : ↥D.objects.toFinset)
  let j := (⟨D.graph.point 1,D.member _⟩ : ↥D.objects.toFinset)
  fun _ => ⟨.compare A i j (𝟙 A) f.1,Support.identity A,f.2⟩

def run : Decode Nat := do
  let some p := Public.Diagram.direct 1 D files 4096 64 8 | throw "no checked diagram"
  let A := p.data.objects 0
  let B := p.data.objects 1
  let f : Σ a : A ⟶ B, Support a := p.data.arrows ⟨0,by decide⟩
  let some g := ChannelMap.interpret A B swapped (Nat.pair 0 64) | throw "reordered channels unavailable"
  let some h := ChannelMap.interpret B B identify (Nat.pair 0 64) | throw "no later identification"
  let aligned := Public.Diagram.supplied p (compares p)
  let c ← report "interpreted dependent diagram" [
    ("parallel square",inspect p.data.objects first),
    ("changed action",!inspect p.data.objects swapped),
    ("bad result fibre",!inspect p.data.objects (shift true [0,1])),
    ("missing role",!inspect p.data.objects (shift false [0])),
    ("changed arrow",!ChannelMap.same f.2 g.2),
    ("common later image",ChannelMap.same (f.2.comp h.2) (g.2.comp h.2)),
    ("joint response",(aligned 8 4 [0]).isSome),
    ("wrong rank",(aligned 0 4 [0]).isNone),
    ("trailing word",(aligned 8 4 [0,0]).isNone)]
  return c + (← DependentGrowth.applications A B f.1 f.2)

end Mettapedia.Validation.GSLT.DependentDiagram
