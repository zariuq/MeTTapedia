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
# A collision of wrapped bag proofs

The source asks about a literal doubleton. Its receiver asks about
the held box with the same mapped contents. Separate declarations
cover two equal elements and both orders of two distinct elements.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Bags

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table)
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open CertifiedStages.Partitions (grammar)

def text := r#"
Module Fibres {
  Theory Source() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      Bag . xs:HashBag(T) |- "items" xs : T ![wrapped];
      Ask . box:T |- "ask" box : T;
      Done . |- "done" : T;
    }
    Judgments { mark(T); }
    Inferences {
      First . | [T] "A"() ~>* "Done"() |- mark("Bag"({"A"(),"A"()}));
      Second . | [T] "B"() ~>* "Done"() |- mark("Bag"({"B"(),"B"()}));
      Third . | [T] "A"() ~>* "Done"() |- mark("Bag"({"A"(),"B"()}));
      Fourth . | [T] "B"() ~>* "Done"() |- mark("Bag"({"B"(),"A"()}));
    }
    Rewrites {
      Left . |- "A"() ~> "Done"();
      Right . |- "B"() ~> "Done"();
      Use . box:T | mark("Bag"({"A"(),"A"()})) |- "Ask"(box) ~> "Done"();
      Mixed . box:T | mark("Bag"({"A"(),"B"()})) |- "Ask"(box) ~> "Done"();
    }
  }
  Theory Receiver() {
    Types { T; }
    Terms {
      C . |- "c" : T;
      Bag . xs:HashBag(T) |- "items" xs : T ![wrapped];
      Ask . box:T |- "ask" box : T;
      Done . |- "done" : T;
    }
    Judgments { mark(T); }
    Inferences {
      First . | [T] "C"() ~>* "Done"() |- mark("Bag"({"C"(),"C"()}));
      Second . | [T] "C"() ~>* "Done"() |- mark("Bag"({"C"(),"C"()}));
      Third . | [T] "C"() ~>* "Done"() |- mark("Bag"({"C"(),"C"()}));
      Fourth . | [T] "C"() ~>* "Done"() |- mark("Bag"({"C"(),"C"()}));
    }
    Rewrites {
      Left . |- "C"() ~> "Done"();
      Right . |- "C"() ~> "Done"();
      Use . box:T | mark(box) |- "Ask"(box) ~> "Done"();
      Mixed . box:T | mark(box) |- "Ask"(box) ~> "Done"();
    }
  }
  theory Source()
}
"#

def files : Files String := ⟨[],text⟩

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

noncomputable def characters : List Char := by_elab return Lean.toExpr text.toList

def tokens : Input := by_elab do
  let some xs := scan table text.toList | throwError "could not scan declarations"
  return Lean.toExpr xs

theorem spelling : String.ofList characters = text := by kernel_reflexivity

def certificate : Certificate := by_elab do
  let some (candidate :: _) := reader.tags 4096 text | throwError "no complete parse"
  return Lean.toExpr candidate

def rootTree : CST := by_elab do
  let some t := reader.plan.replay tokens certificate | throwError "invalid parse certificate"
  return Lean.toExpr t

def tree : Atom := by_elab do
  let some t := project grammar.interpret tokens rootTree | throwError "projection failed"
  return Lean.toExpr t

end

def parse : Reader.Parse := ⟨[],certificate⟩
def trees : Files Atom := ⟨[],tree⟩

def request (name : String) : Request := some ([name],[])
def entry (name : String) := (verify files (request name) parse).head?

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Bags
