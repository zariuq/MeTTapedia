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
# Interpreting batch operations through a common module

Each source member must be marked and must take one Step. The second
pass tests the judgment inside two quantifiers over the same list.
The receiver uses a binary Pair operation on two copies of the member.
It admits both a direct image and a route through Pending and Middle.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table)
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open CertifiedStages.Partitions (grammar)

def text := "Module CheckedBatch {
  Theory Common() {
    Types { T; }
    Terms {
      A . |- \"a\" : T;
      Done . |- \"done\" : T;
      Box . ^v.p:[T -> T] |- \"box\" p : T;
      Check . v:T, x:T |- \"check\" v x : T;
    }
    Rewrites {
      Body : if S ~> U then \"Box\"(^.S) ~> \"Box\"(^.U);
      Apart . v:T, x:T | v # x |- \"Check\"(v,x) ~> \"Done\"();
    }
  }
  Theory Source() {
    Common()
    Terms {
      B . |- \"b\" : T;
      Step . x:T |- \"step\" x : T;
      Return . x:T |- \"return\" x : T;
      Finished . xs:Vec(T) |- \"finished\" \"[\" xs sep(\",\") \"]\" : T ![wrapped];
      Sweep . xs:Vec(T) |- \"sweep\" \"[\" xs sep(\",\") \"]\" : T ![wrapped];
    }
    Judgments { marked(T); }
    Rewrites {
      Leaf . x:T |- \"Step\"(x) ~> \"Return\"(x);
      Each . xs:Vec(T) | forAll(xs,x,marked(x)), forAll(xs,x,forAll(xs,y,marked(y))), forAll(xs,x,\"Step\"(x) ~> \"Return\"(x))
        |- \"Sweep\"(xs) ~> \"Finished\"(xs);
    }
  }
  Theory Target() {
    Common()
    Terms {
      Seal . x:T |- \"seal\" x : T;
      Pair . x:T, y:T |- \"pair\" x y : T;
      Middle . x:T |- \"middle\" x : T;
      Result . x:T |- \"result\" x : T;
      Pending . xs:Vec(T) |- \"pending\" \"[\" xs sep(\",\") \"]\" : T ![wrapped];
      Good . xs:Vec(T) |- \"good\" \"[\" xs sep(\",\") \"]\" : T ![wrapped];
      Inspect . h:T, xs:Vec(T) |- \"inspect\" h \"[\" xs sep(\",\") \"]\" : T ![wrapped];
    }
    Judgments { approved(T); }
    Rewrites {
      Every . xs:Vec(T) | forAll(xs,x,approved(x)), forAll(xs,x,forAll(xs,y,approved(y))), forAll(xs,x,\"Pair\"(x,x) ~> \"Result\"(x))
        |- \"Inspect\"(\"A\"(),xs) ~> \"Good\"(xs);
      PairLeaf . x:T |- \"Pair\"(x,x) ~> \"Result\"(x);
      Front . xs:Vec(T) | forAll(xs,x,approved(x)), forAll(xs,x,forAll(xs,y,approved(y))), forAll(xs,x,\"Pair\"(x,x) ~> \"Middle\"(x))
        |- \"Inspect\"(\"A\"(),xs) ~> \"Pending\"(xs);
      First . x:T |- \"Pair\"(x,x) ~> \"Middle\"(x);
      Back . xs:Vec(T) | forAll(xs,x,approved(x)), forAll(xs,x,forAll(xs,y,approved(y))), forAll(xs,x,\"Middle\"(x) ~> \"Result\"(x))
        |- \"Pending\"(xs) ~> \"Good\"(xs);
      Last . x:T |- \"Middle\"(x) ~> \"Result\"(x);
    }
  }
  theory Source()
}"

def files : Files String := ⟨[],text⟩

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

noncomputable def characters : List Char := by_elab return Lean.toExpr text.toList

def tokens : Input := by_elab do
  let some xs := scan table text.toList | throwError "could not scan batch declarations"
  return Lean.toExpr xs

theorem spelling : String.ofList characters = text := by kernel_reflexivity

def certificate : Certificate := by_elab do
  let some (candidate :: _) := reader.tags 4096 text | throwError "could not parse batch declarations"
  return Lean.toExpr candidate

def rootTree : CST := by_elab do
  let some t := reader.plan.replay tokens certificate | throwError "invalid batch parse certificate"
  return Lean.toExpr t

def tree : Atom := by_elab do
  let some t := project grammar.interpret tokens rootTree | throwError "batch projection failed"
  return Lean.toExpr t

end

def parse : Reader.Parse := ⟨[],certificate⟩
def trees : Files Atom := ⟨[],tree⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Batch
