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
# An authored change of primitive proof occurrences

Each application makes three uses of a path-bearing rule. The
middle use is under a fresh binder. The consumer additionally
requires apartness there and a step and equation at the root.
The later theory changes symbols, declarations and rule order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Transfers

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table)
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open CertifiedStages.Partitions (grammar)

def text := r#"
Module Transfers {
  Theory Early() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      B . |- "b" : T;
      Ask . x:T |- "ask" x : T;
      Done . |- "done" : T;
    }
    Judgments { mark(T); valid(T); }
    Inferences {
      Basis . x:T | [T] "A"() ~>* "B"() |- mark(x);
      Shared . z:T | mark(z), fresh h:T in {mark(h), [T] h /= z}, mark(z),
        [T] z == "A"(), [T] "A"() ~> "B"() |- valid(z);
    }
    Rewrites {
      First . |- "A"() ~> "B"();
      Again . |- "A"() ~> "B"();
      Use . x:T | valid(x) |- "Ask"(x) ~> "Done"();
    }
  }
  Theory Late() {
    Types { T; }
    Terms {
      C . |- "c" : T;
      B . |- "b" : T;
      Ask . x:T |- "ask" x : T;
      Done . |- "done" : T;
    }
    Judgments { accepted(T); seen(T); }
    Inferences {
      Together . w:T | seen(w), fresh h:T in {seen(h), [T] h /= w}, seen(w),
        [T] w == "C"(), [T] "C"() ~> "B"() |- accepted(w);
      Given . x:T | [T] "C"() ~>* "B"() |- seen(x);
    }
    Rewrites {
      Read . x:T | accepted(x) |- "Ask"(x) ~> "Done"();
      Primary . |- "C"() ~> "B"();
      Secondary . |- "C"() ~> "B"();
    }
  }
  theory Early()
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

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Transfers
