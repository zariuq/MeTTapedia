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
# An authored job with converted replies and a converted join

The client checks the same Use twice. Front reuses the first call,
Back consumes the second. Join changes the representative between
the two commitments. Alias presents the provider reply to the local
matcher in each of the three receiving child proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table)
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open CertifiedStages.Partitions (grammar)

def text := "Module ConvertedJobs {
  Theory Client() {
    Types { T; }
    Terms {
      A . |- \"A\" : T;
      B . |- \"B\" : T;
      Begin . |- \"begin\" : T;
      End . |- \"end\" : T;
    }
    Judgments { known(T); }
    Equations { Alias . |- \"B\"() = \"A\"(); }
    Rewrites {
      Use . | known(\"A\"()) |- \"A\"() ~> \"B\"();
      Launch . | \"A\"() ~> \"B\"(), \"A\"() ~> \"B\"() |- \"Begin\"() ~> \"End\"();
    }
  }
  Theory Server() {
    Types { T; }
    Terms {
      C . |- \"C\" : T;
      D . |- \"D\" : T;
      Wrap . x:T |- \"wrap\" x : T;
      Start . |- \"start\" : T;
      Pending . |- \"pending\" : T;
      Resume . |- \"resume\" : T;
      Stop . |- \"stop\" : T;
    }
    Judgments { recorded(T); }
    Equations {
      Alias . |- \"D\"() = \"Wrap\"(\"C\"());
      Join . |- \"Pending\"() = \"Resume\"();
    }
    Rewrites {
      Front . | \"Wrap\"(\"C\"()) ~> \"D\"(), \"Wrap\"(\"C\"()) ~> \"D\"()
        |- \"Start\"() ~> \"Pending\"();
      Use . | recorded(\"Wrap\"(\"C\"())) |- \"Wrap\"(\"C\"()) ~> \"D\"();
      Back . | \"Wrap\"(\"C\"()) ~> \"D\"() |- \"Resume\"() ~> \"Stop\"();
    }
  }
  theory Client()
}"

def files : Files String := ⟨[],text⟩

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

noncomputable def characters : List Char := by_elab return Lean.toExpr text.toList

def tokens : Input := by_elab do
  let some xs := scan table text.toList | throwError "could not scan converted jobs"
  return Lean.toExpr xs

theorem spelling : String.ofList characters = text := by kernel_reflexivity

def certificate : Certificate := by_elab do
  let some (candidate :: _) := reader.tags 4096 text | throwError "could not parse converted jobs"
  return Lean.toExpr candidate

def rootTree : CST := by_elab do
  let some t := reader.plan.replay tokens certificate | throwError "invalid converted job parse certificate"
  return Lean.toExpr t

def tree : Atom := by_elab do
  let some t := project grammar.interpret tokens rootTree | throwError "converted job projection failed"
  return Lean.toExpr t

end

def parse : Reader.Parse := ⟨[],certificate⟩
def trees : Files Atom := ⟨[],tree⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs


