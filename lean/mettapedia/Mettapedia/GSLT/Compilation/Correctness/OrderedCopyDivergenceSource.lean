module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedProjection
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedLibrary
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedProjection
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedTree
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedSource
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
meta import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Literals
meta import Lean.Elab.BuiltinNotation

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyReplay

/-!
# An interpretation using two copies in separate later phases

Front consumes the first Pair proof. The new rule consumes the
second. Both use a proof of Pair(x,x) reducing to Mid(x).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitAgain

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table)
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open CertifiedStages.Partitions (grammar)

def text := "import \"SplitCopies.module\" as previous
Module SplitAgain {
  Theory Continue() {
    previous.Copied()
    Rewrites {
      Resume . v:T, x:T, y:T |
        \"Pair\"(x,x) ~> \"Mid\"(x), approved(y)
        |- \"Pending\"(v,x,y) ~> \"End\"(v,x,y);
    }
  }
  theory Continue()
}
"

def files : Files String := ⟨[("SplitRequests.module",Split.text),("SplitCopies.module",SplitCopies.text)],text⟩

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

noncomputable def characters : List Char := by_elab return Lean.toExpr text.toList

def tokens : Input := by_elab do
  let some xs := scan table text.toList | throwError "could not scan copy declarations"
  return Lean.toExpr xs

theorem spelling : String.ofList characters = text := by kernel_reflexivity

def certificate : Certificate := by_elab do
  let some (candidate :: _) := reader.tags 4096 text | throwError "could not parse copy declarations"
  return Lean.toExpr candidate

def rootTree : CST := by_elab do
  let some t := reader.plan.replay tokens certificate | throwError "invalid copy parse certificate"
  return Lean.toExpr t

def tree : Atom := by_elab do
  let some t := project grammar.interpret tokens rootTree | throwError "copy projection failed"
  return Lean.toExpr t

end

def parse : Reader.Parse := ⟨[Split.certificate,SplitCopies.certificate],certificate⟩
def trees : Files Atom := ⟨[("SplitRequests.module",Split.tree),("SplitCopies.module",SplitCopies.tree)],tree⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitAgain


