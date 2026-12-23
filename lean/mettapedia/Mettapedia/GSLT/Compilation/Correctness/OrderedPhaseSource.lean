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
# A continuation for the two converted jobs

Early and Late consume the first and second copies. Their common
child boundary is convertible by Alias. The final commitment joins
the two exterior representatives by the declared Join equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedPhases

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table)
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open CertifiedStages.Partitions (grammar)

def text := "Module ConvertedPhases {
  Theory Final() {
    Types { T; }
    Terms {
      Seed . |- \"seed\" : T;
      Token . |- \"token\" : T;
      Twin . x:T, y:T |- \"twin\" x y : T;
      Start . |- \"start\" : T;
      Between . |- \"between\" : T;
      Pending . |- \"pending\" : T;
      Resume . |- \"resume\" : T;
      Stop . |- \"stop\" : T;
    }
    Judgments { ready(T); }
    Equations {
      Alias . |- \"Token\"() = \"Twin\"(\"Seed\"(),\"Seed\"());
      Join . |- \"Pending\"() = \"Resume\"();
    }
    Rewrites {
      Early . | \"Twin\"(\"Seed\"(),\"Seed\"()) ~> \"Token\"()
        |- \"Start\"() ~> \"Between\"();
      Use . | ready(\"Twin\"(\"Seed\"(),\"Seed\"()))
        |- \"Twin\"(\"Seed\"(),\"Seed\"()) ~> \"Token\"();
      Late . | \"Twin\"(\"Seed\"(),\"Seed\"()) ~> \"Token\"()
        |- \"Between\"() ~> \"Pending\"();
      Finish . | \"Twin\"(\"Seed\"(),\"Seed\"()) ~> \"Token\"()
        |- \"Resume\"() ~> \"Stop\"();
    }
  }
  theory Final()
}
"

def files : Files String := ⟨[],text⟩

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

noncomputable def characters : List Char := by_elab return Lean.toExpr text.toList

def tokens : Input := by_elab do
  let some xs := scan table text.toList | throwError "could not scan module declarations"
  return Lean.toExpr xs

theorem spelling : String.ofList characters = text := by kernel_reflexivity

def certificate : Certificate := by_elab do
  let some (candidate :: _) := reader.tags 4096 text | throwError "could not parse module declarations"
  return Lean.toExpr candidate

def rootTree : CST := by_elab do
  let some t := reader.plan.replay tokens certificate | throwError "invalid module parse certificate"
  return Lean.toExpr t

def tree : Atom := by_elab do
  let some t := project grammar.interpret tokens rootTree | throwError "module projection failed"
  return Lean.toExpr t

end

def parse : Reader.Parse := ⟨[],certificate⟩
def trees : Files Atom := ⟨[],tree⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedPhases


