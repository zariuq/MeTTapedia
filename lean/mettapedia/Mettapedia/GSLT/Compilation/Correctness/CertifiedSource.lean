module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Literals
public import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
meta import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Literals
meta import Lean.Elab.BuiltinNotation

/-!
# Checked token stream and proposed derivation of the partition module

The scanner runs on a proposed character list. Its spelling and every
token, including raw lexemes, are kernel equalities. Chart search runs
only in the elaborator. Its proposal still needs replay and projection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table literals)
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate ItemsCertificate)
open Mettapedia.GSLT.Parsing.ClassAwareParserPackCorrespondence (TerminalMatcher)

def text := include_str "ReceivingOrigins/Modules/argument_partitions.module"
def files : Files String := ⟨[],text⟩

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

deriving instance Lean.ToExpr for Token
deriving instance Lean.ToExpr for TerminalMatcher
deriving instance Lean.ToExpr for Certificate, ItemsCertificate

noncomputable def characters : List Char := by_elab return Lean.toExpr text.toList

def tokens : Input := by_elab do
  let some xs := scan table text.toList | throwError "scanner failed on the partition module"
  return Lean.toExpr xs

theorem spelling : String.ofList characters = text := by kernel_reflexivity

def certificate : Certificate := by_elab do
  let some (candidate :: _) := reader.tags 4096 text | throwError "no parse of partition module"
  return Lean.toExpr candidate

end

def parse : Reader.Parse := ⟨[],certificate⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions
