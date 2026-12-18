module

public import Mettapedia.GSLT.Compilation.Correctness.ReplacementSearch
public import Mettapedia.Validation.GSLT.AuthoredSteps
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapExamples

/-!
# Checked source modules with a permutation

Two different declarations have the same endpoints. The examples
retain both proof identities. A request can introduce a variable
absent from the head, or act under a fresh binder. The new witness
must be accepted by the independent checker at the receiving entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ReplacedPrograms

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open Mettapedia.GSLT.Compilation.Correctness
open ReplacementInterpretations
open Mettapedia.GSLT.Control.OperatorTemplates (term)

def text :=
  "Module Selections {
     Theory Source() {
       Types { T; }
       Terms {
         A . |- \"a\" : T;
         B . |- \"b\" : T;
         Pair . first:T, second:T |- \"pair\" first second : T;
         Spin . input:T |- \"spin\" input : T;
         Probe . input:T |- \"probe\" input : T;
         Ready . input:T |- \"ready\" input : T;
         Gate . input:T |- \"gate\" input : T;
         Done . input:T |- \"done\" input : T;
       }
       Rewrites {
         One . x:T, y:T |- \"Pair\"(x,y) ~> x;
         Two . x:T, y:T |- \"Pair\"(x,y) ~> x;
         Return . x:T, y:T | \"Pair\"(x,y) ~> x |- \"Spin\"(x) ~> y;
         Inspect . y:T |- \"Probe\"(\"Pair\"(\"A\",y)) ~> \"Ready\"(\"Pair\"(\"A\",y));
         Cross . x:T | scopedStep([T], T, \"Probe\"(\"Pair\"(x,#0)), \"Ready\"(\"Pair\"(x,#0)))
           |- \"Gate\"(x) ~> \"Done\"(x);
       }
       Equations {
         Seen . x:T | \"Pair\"(x,\"B\") ~> x |- \"Gate\"(x) = \"Done\"(x);
       }
     }
     Theory Target(base:Source) {
       base Replacements { Pair => View . second:T, first:T |- \"view\" second first : T; }
     }
     theory "

def source := text ++ "Source() }"
def target := text ++ "Target(Source()) }"

def named := include_str "../../../../../metta/gslt/module/NamedReplacementControl.module"

def a := Pattern.apply "A" []
def b := Pattern.apply "B" []

def project (i : Nat) (x y : Pattern) := Witness.rule i [("y",y),("x",x)] []
def spin : Witness :=
  .rule 2 [("x",a)] [.premiseStep (project 1 a b) a [("x",a)] [("y",b),("x",a)]]
def child := Pattern.apply "Ready" [.apply "Pair" [a,.bvar 0]]
def under : Witness :=
  .rule 4 [("x",a)] [.premiseStep (.rule 3 [("y",.bvar 0)] []) child [("x",a)] [("x",a)]]

def confirms {l k} (m : ReplacementMap l k) (s : Pattern) (w : Witness) (t : Pattern) :=
  checkStep .empty l.definition s w == some t &&
    (m.replay w).any fun d =>
      checkStep .empty k.definition (term m.image.action s) d == some (term m.image.action t)

def openVisits {l k} (m : ReplacementMap l k) : List Bool :=
  let ty := TypeExpr.base "A"
  let x := Pattern.bvar 0
  let y := Pattern.apply "B0" []
  let origin : l.Visit :=
    ⟨⟨.empty,[ty],ty,ty⟩,.apply "K" [x,y],project 0 x y,x,
      AuthoredSteps.steps ty [0] l.entry.installation⟩
  let qs := m.images origin 0
  [origin.verify 0,!qs.isEmpty,
    qs.all fun q => q.verify 0 && q.before == .apply "L" [y,x] && q.after == x,
    qs.all fun q => !({q with question := {q.question with ambient := []}} : k.Visit).verify 0]

def library : Option (List Bool) := do
  let l ← AuthoredStages.Structural.Examples.read
    (named.replace "theory Target(Source())" "theory Source()")
  let k ← AuthoredStages.Structural.Examples.read named
  let m ← select l k "K" "L"
  let x := Pattern.fvar "local"
  let y := Pattern.apply "B0" []
  let input := Pattern.apply "K" [x,y]
  let output := term m.image.action input
  let d := project 0 x y
  let malformed := Witness.rule 0 [("y",y),("x",x),("extra",x)] []
  return [
    output == .apply "L" [y,x],
    confirms m input d x,
    (checkStep .empty k.definition output d).isNone,
    m.rawFrames,
    (select l k "K" "B0").isNone,
    (m.certify input malformed).isNone,
    (m.certify input d).any (fun (e,t) => t == x && checkStep .empty k.definition output e == some x),
    (interpretation l k "K" "L").isSome] ++ openVisits m

def callVisits {l k} (m : ReplacementMap l k) : List Bool :=
  let ty := TypeExpr.base "T"
  let invoke : l.Visit :=
    ⟨⟨.empty,[],ty,ty⟩,.apply "Spin" [a],spin,b,
      AuthoredSteps.steps ty [2,1] l.entry.installation⟩
  let localCall : l.Visit :=
    ⟨⟨.empty,[],ty,ty⟩,.apply "Gate" [a],under,.apply "Done" [a],
      AuthoredSteps.steps ty [4,3] l.entry.installation⟩
  let childOptions := m.images invoke 0
  let scopedOptions := m.images localCall 0
  [invoke.verify 0,!childOptions.isEmpty,
    childOptions.all fun q => q.verify 0 && q.sites.map (·.position) == [2,1],
    childOptions.all fun q => !({q with sites := q.sites.reverse} : k.Visit).verify 0,
    localCall.verify 0,!scopedOptions.isEmpty,
    scopedOptions.all fun q => q.verify 0 && q.sites.map (·.position) == [4,3],
    scopedOptions.all fun q => !({q with sites := q.sites.take 1} : k.Visit).verify 0]

def run : Option (List Bool) := do
  let l ← AuthoredStages.Structural.Examples.read source
  let k ← AuthoredStages.Structural.Examples.read target
  let m ← select l k "Pair" "View"
  let first := project 0 a b
  let other := project 1 a b
  let input := Pattern.apply "Pair" [a,b]
  let moved := term m.image.action input
  let corrupt := {k.definition with equations := []}
  return [
    moved == .apply "View" [b,a],
    confirms m input first a,
    confirms m input other a,
    (checkStep .empty k.definition moved first).isNone,
    match m.replay first, m.replay other with
      | some (.rule 0 bs []),some (.rule 1 cs []) => bs == cs && bs == [("x",a),("y",b)]
      | _,_ => false,
    confirms m (.apply "Spin" [a]) spin b,
    confirms m (.apply "Gate" [a]) under (.apply "Done" [a]),
    (m.image.inspect l.definition corrupt).isNone,
    m.rawFrames,
    (m.certify (.apply "Spin" [a]) spin).any (fun (_,y) => y == b),
    (m.certify (.apply "Gate" [b]) under).isNone,
    (interpretation l k "Pair" "View").isSome] ++ callVisits m

end Mettapedia.Validation.GSLT.ReplacedPrograms
