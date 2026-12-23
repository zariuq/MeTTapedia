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
# An authored change of judgment with multiple derivations

The two facts have distinct source positions. Both rules consult an
outer judgment twice, with a hypothetical judgment between the two
uses. The innermost and outermost local assumptions have the same
content. Growth adds a third justification of the same fact.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table)
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open CertifiedStages.Partitions (grammar)

def text := r#"
Module Attestations {
  Theory Start() {
    Types { T; }
    Terms {
      A . |- "a" : T;
      Ask . x:T |- "ask" x : T;
      Done . |- "done" : T;
    }
    Judgments { mark(T); valid(T); }
    Inferences {
      First . |- mark("A"());
      Again . |- mark("A"());
      Both . z:T | mark(z), fresh h:T in {with mark(h) in {with mark(h) in {mark(h)}}}, mark(z) |- valid(z);
    }
    Rewrites { Read . x:T | valid(x) |- "Ask"(x) ~> "Done"(); }
  }
  Theory Replace(arg:Start) {
    arg
    Replacements { A => C . |- "c" : T; }
  }
  Theory Later() {
    Replace(Start())
    Judgments { accepted(T); }
    Inferences {
      Apply . z:T | mark(z), fresh h:T in {with mark(h) in {with mark(h) in {mark(h)}}}, mark(z) |- accepted(z);
    }
    Rewrites { Use . x:T | accepted(x) |- "Ask"(x) ~> "Done"(); }
  }
  Theory Grown() {
    Later()
    Inferences { Extra . |- mark("C"()); }
  }
  theory Start()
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

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example
