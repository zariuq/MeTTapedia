module

public import Mettapedia.GSLT.Compilation.Correctness.OperatorActions
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapExamples

/-!
# An interpretation with no target aliases

The source chooses the left operand, while the receiver returns the
second operand. A cell becomes an envelope around a binding nest.
Accessing the body must use the extra argument position before the
port. The source equation is realized by two target declarations, or
by identification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.OperatorMaps

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness.AuthoredStages
open Mettapedia.GSLT.Control.OperatorTemplates
open Structural (Event)
open HeadRule (Specification)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Selector Address)

def earlier :=
  "Module Small {
     Theory Start() {
       Types { T; }
       Terms {
         A . |- \"letter\" : T;
         Select . x:T, y:T |- \"choose\" x y : T;
         Cell . ^x.p:[T -> T] |- \"cell\" p : T;
         Red . x:T |- \"red\" x : T;
         Blue . x:T |- \"blue\" x : T;
       }
       Equations { Change . x:T |- (Red x) = (Blue x); }
       Rewrites { Left . x:T, y:T |- (Select x y) ~> x; }
     }
     theory Start()
   }"

def later :=
  "Module Wide {
     Theory Finish() {
       Types { T; }
       Terms {
         A . |- \"letter\" : T;
         Keep . u:T, v:T |- \"keep\" u v : T;
         Wrap . x:T |- \"wrap\" x : T;
         Envelope . x:T |- \"envelope\" x : T;
         Nest . ^x.p:[T -> T] |- \"nest\" p : T;
         Warm . x:T |- \"warm\" x : T;
         Mid . x:T |- \"mid\" x : T;
         Cool . x:T |- \"cool\" x : T;
       }
       Equations {
         Enter . x:T |- (Warm x) = (Mid x);
         Exit . x:T |- (Mid x) = (Cool x);
       }
       Rewrites {
         First . u:T, v:T |- (Keep u v) ~> u;
         Second . u:T, v:T |- (Keep u v) ~> v;
       }
     }
     theory Finish()
   }"

def pick : Rule := ⟨"Select",2,.apply "Keep" [.apply "Wrap" [.bvar 1],.bvar 0],rfl⟩
def cell : Rule := ⟨"Cell",1,.apply "Envelope" [.apply "Nest" [.bvar 0]],rfl⟩
def red : Rule := ⟨"Red",1,.apply "Warm" [.bvar 0],rfl⟩
def blue (label : String) : Rule := ⟨"Blue",1,.apply label [.bvar 0],rfl⟩

def expand : Specification :=
  ⟨[pick,cell,red,blue "Cool"],[1],[([(0,.forward),(1,.forward)],[(1,.reverse),(0,.reverse)])]⟩

def merge : Specification := ⟨[pick,cell,red,blue "Warm"],[1],[([],[])]⟩

def copied : Rule := ⟨"Select",2,.apply "Keep" [.bvar 1,.apply "Keep" [.bvar 0,.bvar 0]],rfl⟩
def dropped : Rule := ⟨"Select",2,.apply "Keep" [.apply "A" [],.bvar 0],rfl⟩
def below : Rule := ⟨"Cell",1,.apply "Nest" [.lambda (some "z") (.bvar 1)],rfl⟩

def select (x y : Pattern) := Pattern.apply "Select" [x,y]
def a := Pattern.apply "A" []
def localName := Pattern.fvar "u"
def under (x : Pattern) := Pattern.apply "Cell" [.lambda (some "z") x]
def start := under (select (.bvar 0) a)
def finish := under (.bvar 0)

def located (l : LanguageDef.Source) : Option Event := do
  let root := select localName a
  let d ← HeadRule.replay l 0 root
  return ⟨start,start,[.port 0],⟨[["u"]],root,d,localName⟩,finish,finish,0,0⟩

def run : Option (List Bool) := do
  let source ← Structural.Examples.read earlier
  let target ← Structural.Examples.read later
  let e ← located source.definition
  let q ← expand.event target.definition e
  let accept := fun f : Specification => (f.inspect source target).isSome
  let short := {expand with equations := [([(0,.forward)],[(1,.reverse),(0,.reverse)])]}
  let extra := {expand with equations := [([(0,.forward),(1,.forward)],[])]}
  return [
    accept expand,
    accept merge,
    !(accept short),
    !(accept extra),
    !(accept {expand with positions := [0]}),
    !(accept {expand with images := [copied,cell,red,blue "Cool"]}),
    !(accept {expand with images := [dropped,cell,red,blue "Cool"]}),
    !(accept {expand with images := [pick,below,red,blue "Cool"]}),
    checkStep .empty source.definition e.focus.first e.focus.proof == some e.focus.last,
    checkStep .empty target.definition q.focus.first q.focus.proof == some q.focus.last,
    decide (q.place = [.argument 0,.port 0]),
    decide (q.focus.openings = [["u"]]),
    decide (q.before = .apply "Envelope" [.apply "Nest" [.lambda (some "z")
      (.apply "Keep" [.apply "Wrap" [a],.bvar 0])]]),
    decide (q.after = .apply "Envelope" [.apply "Nest" [.lambda (some "z") (.bvar 0)]]),
    decide (address expand.images (select a start) [.argument 1,.port 0] =
      [.argument 0,.argument 0,.argument 0,.port 0]),
    decide (address expand.images (select start a) [.argument 0,.port 0] =
      [.argument 1,.argument 0,.port 0])]

end Mettapedia.Validation.GSLT.OperatorMaps
