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
# A provider with repeated occurrences of one judgment

The first and third declarations prove the same tuple through
the same primitive transition, at distinct inference positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Indexed

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table)
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open CertifiedStages.Partitions (grammar)

def text := r#"
Module Provenance {
  Theory Supply() {
    Types { Nat; }
    Terms {
      Zero . |- "zero" : Nat;
      Succ . x:Nat |- "succ" x : Nat;
      Return . x:Nat |- "return" x : Nat;
    }
    Judgments { mark(Nat); }
    Inferences {
      First . | [Nat] "Return"("Zero"()) ~>* "Zero"() |- mark("Zero"());
      Next . | [Nat] "Return"("Succ"("Zero"())) ~>* "Succ"("Zero"()) |- mark("Succ"("Zero"()));
      Again . | [Nat] "Return"("Zero"()) ~>* "Zero"() |- mark("Zero"());
    }
    Rewrites { Give . x:Nat |- "Return"(x) ~> x; }
  }
  theory Supply()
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

def entry := (verify files none parse).head?

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Indexed
