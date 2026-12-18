module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMapReader
public import Mettapedia.GSLT.Compilation.Correctness.StageReadings
public import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource

/-!
# Maps read from authored declarations

One example merges two constructors, keeps duplicate declarations at
separate positions and moves them through a permutation. A second
example renames the syntax of conditional equations with applications
under binders. Corrupting an occurrence address or one equation operand
is detected by the declaration checks.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Structural.Examples

open Mettapedia.OSLF.MeTTaIL Syntax
open ReferenceStep (checkStep Witness)
open Mettapedia.GSLT.LanguageDef (mapPattern)
open Mettapedia.GSLT.LanguageDef.SchematicTransport (Providers Rules)
open Control (ReflectsUnit splice_iff)

def firstText :=
  "Module Earlier {
     Theory Open() {
       Types { T; }
       Terms {
         A . |- \"letter\" : T;
         B . |- \"letter\" : T;
         Same . x:T, y:T |- \"same\" x y : T;
         Bind . ^x.p:[T -> T] |- \"bind\" p : T;
         Return . x:T |- \"return\" x : T;
       }
       Rewrites {
         First . p:T |- (Return p) ~> p;
         Second . p:T |- (Return p) ~> p;
         Compare . p:T |- (Same p p) ~> p;
         Use . f:T -> T |- (Bind ^x.?f[x]) ~> (Bind ^x.?f[x]);
       }
     }
     theory Open()
   }"

def secondText :=
  "Module Later {
     Theory Other() {
       Types { V; }
       Terms {
         C . |- \"letter\" : V;
         Test . x:V, y:V |- \"same\" x y : V;
         Box . ^x.p:[V -> V] |- \"bind\" p : V;
         Give . x:V |- \"return\" x : V;
       }
       Rewrites {
         Equal . p:V |- (Test p p) ~> p;
         Second . p:V |- (Give p) ~> p;
         Use . f:V -> V |- (Box ^x.?f[x]) ~> (Box ^x.?f[x]);
         First . p:V |- (Give p) ~> p;
       }
     }
     theory Other()
   }"

def read (text : String) : Option Stage := do
  let [stage] ← Stage.inferred .empty ModuleGrammar.Notation.source ⟨[],text⟩ .nominal
    .equational (fun _ => true)
    ContextualReduction.compatible 4096 | none
  return stage

def merge : Table where
  sorts := [("T","V")]
  constructors := [("A","C"),("B","C"),("Same","Test"),("Bind","Box"),("Return","Give")]
  rewrites := [("Compare","Equal")]
  positions := [3,1,0,2]

def a := Pattern.apply "A" []
def b := Pattern.apply "B" []
def c := Pattern.apply "C" []
def repeated (x y : Pattern) := Pattern.apply "Same" [x,y]
def proof (i : Nat) (x : Pattern) := Witness.rule i [("p",x)] []

def corrupt (r : RewriteRule) : RewriteRule :=
  {r with bindings := r.bindings.map fun s =>
    {s with occurrences := s.occurrences.map fun o => {o with path := 57::o.path}}}

def run : Option (List Bool) := do
  let l ← read firstText
  let k ← read secondText
  let f ← merge.interpret l k
  let x := Pattern.apply "Return" [b]
  let i := proof 0 b
  let j := proof 1 b
  let diagonal := proof 2 a
  let reindex := {merge with positions := [1,3,0,2]}
  let broken := {k.definition with rewrites := k.definition.rewrites.map corrupt}
  return [
    checkStep .empty l.definition x i == some b,
    checkStep .empty k.definition (f.term x) (f.proof i) == some c,
    checkStep .empty k.definition (f.term x) (f.proof j) == some c,
    (match f.proof i,f.proof j with | .rule 3 _ _,.rule 1 _ _ => true | _,_ => false),
    (checkStep .empty l.definition (repeated a b) diagonal).isNone,
    checkStep .empty k.definition (f.term (repeated a b)) (f.proof diagonal) == some c,
    (reindex.interpret l k).isNone,
    (merge.read l.definition broken).isNone]

def laws := include_str "../../../../../../metta/gslt/examples/ContextualLaws.module"

def lawMap : Table where
  constructors := [("Pair","Couple"),("Guard","CheckAt"),("Result","Answer")]

def lawReading : Option (List Bool) := do
  let l ← read laws
  let text := ((laws.replace "Pair" "Couple").replace "Guard" "CheckAt").replace "Result" "Answer"
  let k ← read text
  let wrong := {k.definition with equations := k.definition.equations.map fun e =>
    {e with right := Pattern.apply "B" []}}
  return [(lawMap.interpret l k).isSome,(lawMap.read l.definition wrong).isNone]

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Structural.Examples
