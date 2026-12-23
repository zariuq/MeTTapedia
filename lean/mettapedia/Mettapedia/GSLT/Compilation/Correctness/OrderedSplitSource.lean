module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedProjection
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedLibrary
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedProjection
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedTree
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedSource
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
meta import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Literals
meta import Lean.Elab.BuiltinNotation

/-!
# A source with unequal proof obligations

Two identical external premises are used at separate positions. The
middle phase keeps one of them, as does the final phase. The Apart
test is discharged once, while the other child needs two moves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table)
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open CertifiedStages.Partitions (grammar)

def text := "Module SplitRequests {
  Theory Jobs() {
    Types { T; }
    Terms {
      A . |- \"a\" : T;
      B . |- \"b\" : T;
      Seal . x:T |- \"seal\" x : T;
      Done . |- \"done\" : T;
      Box . ^v.p:[T -> T] |- \"box\" p : T;
      Check . v:T, y:T |- \"check\" v y : T;
      Step . x:T |- \"step\" x : T;
      Return . x:T |- \"return\" x : T;
      Pair . x:T, y:T |- \"pair\" x y : T;
      Mid . x:T |- \"mid\" x : T;
      Result . x:T |- \"result\" x : T;
      Run . v:T, x:T, y:T |- \"run\" v x y : T;
      Out . v:T, x:T, y:T |- \"out\" v x y : T;
      Start . v:T, x:T, y:T |- \"start\" v x y : T;
      Pending . v:T, x:T, y:T |- \"pending\" v x y : T;
      End . v:T, x:T, y:T |- \"end\" v x y : T;
    }
    Rewrites {
      Body : if S ~> U then \"Box\"(^.S) ~> \"Box\"(^.U);
      Apart . v:T, y:T | v # y |- \"Check\"(v,y) ~> \"Done\"();
      Leaf . x:T |- \"Step\"(x) ~> \"Return\"(x);
      Together . v:T, x:T, y:T |
        \"Step\"(x) ~> \"Return\"(x), \"Check\"(v,y) ~> \"Done\"(), marked(y), marked(y)
        |- \"Run\"(v,x,y) ~> \"Out\"(v,x,y);
      First . x:T |- \"Pair\"(x,x) ~> \"Mid\"(x);
      Last . x:T |- \"Mid\"(x) ~> \"Result\"(x);
      Front . v:T, x:T, y:T |
        \"Pair\"(x,x) ~> \"Mid\"(x), \"Check\"(v,y) ~> \"Done\"(), approved(y)
        |- \"Start\"(v,x,y) ~> \"Pending\"(v,x,y);
      Back . v:T, x:T, y:T |
        \"Mid\"(x) ~> \"Result\"(x), approved(y)
        |- \"Pending\"(v,x,y) ~> \"End\"(v,x,y);
    }
  }
  theory Jobs()
}"

def files : Files String := ⟨[],text⟩

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

noncomputable def characters : List Char := by_elab return Lean.toExpr text.toList

def tokens : Input := by_elab do
  let some xs := scan table text.toList | throwError "could not scan split declarations"
  return Lean.toExpr xs

theorem spelling : String.ofList characters = text := by kernel_reflexivity

def certificate : Certificate := by_elab do
  let some (candidate :: _) := reader.tags 4096 text | throwError "could not parse split declarations"
  return Lean.toExpr candidate

def rootTree : CST := by_elab do
  let some t := reader.plan.replay tokens certificate | throwError "invalid split parse certificate"
  return Lean.toExpr t

def tree : Atom := by_elab do
  let some t := project grammar.interpret tokens rootTree | throwError "split projection failed"
  return Lean.toExpr t

end

def parse : Reader.Parse := ⟨[],certificate⟩
def trees : Files Atom := ⟨[],tree⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split

