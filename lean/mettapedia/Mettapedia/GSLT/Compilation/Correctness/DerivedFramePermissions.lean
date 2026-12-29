module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFramePrint
public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyReplay
public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameSeparation
meta import Mettapedia.GSLT.Compilation.Correctness.DerivedFramePrint
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedSource
meta import Mettapedia.GSLT.Compilation.Correctness.CertifiedTree
meta import Lean.Elab.BuiltinNotation
import all Init.Data.List.Basic
import all Init.Data.List.SplitOn.Basic
import all Init.Data.Nat.ToString
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Meta.Defs
import all Mettapedia.GSLT.Compilation.Correctness.ModuleConstruction
import all Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
import all Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Identifier
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.GSLT.Parsing.ClassAwareParserPackCorrespondence
import all Mettapedia.GSLT.Parsing.ClassAwareParserPackLexicalReplay
import all Mettapedia.GSLT.Parsing.ClassAwareParserPackReplay
import all Mettapedia.GSLT.Parsing.LanguageDefSyntaxCompiler
import all Mettapedia.GSLT.Parsing.PresentationExprSemantics
import all Mettapedia.OSLF.Framework.GrammarDerives
import all Init.Data.String.Pattern.Basic

/-!
# The panel as an extension by three explicit context declarations

The imported module already opens the body of Box. OpenFile permits
the source step in Seal. Lead and Alternate permit steps on the two
sides of Pair. The runner must use the declared contexts of this module.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames.Editorial

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table literals)
open CertifiedStages.Partitions (grammar parser_eq scope?_eq dollar)
open Ordered
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Projection (Side)

def text := "import \"SplitRequests.module\" as base
Module SplitPanels {
  Theory Editors() {
    base.Jobs()
    Rewrites {
      OpenFile : if P ~> Q then \"Seal\"(P) ~> \"Seal\"(Q);
      Lead : if P ~> Q then \"Pair\"(P,t) ~> \"Pair\"(Q,t);
      Alternate : if P ~> Q then \"Pair\"(t,P) ~> \"Pair\"(t,Q);
    }
  }
  theory Editors()
}
"

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

def input : Side.Data := by_elab do
  let some d := Side.generate text | throwError "could not parse panel declarations"
  return Lean.toExpr d

def tokens := input.2.1
def certificate := input.2.2.1
def syntaxTree := input.2.2.2.1
def tree := input.2.2.2.2

theorem spelling : String.ofList input.1 = text := by kernel_reflexivity
theorem scanned : scan table input.1 = some tokens := by kernel_reflexivity

theorem scan_source : reader.scan text = some tokens := by
  obtain ⟨fmt,parsed,installed⟩ := Notation.selected
  have h := literals
  rw [parsed,Option.map_some,Option.some.injEq] at h
  rw [← installed,← spelling]
  change scan fmt.literals (String.ofList input.1).toList = some tokens
  rw [String.toList_ofList,h,scanned]

theorem replay : reader.plan.replay tokens certificate = some syntaxTree := by
  rw [← parser_eq]
  kernel_reflexivity

theorem projected : project reader.grammar.action tokens syntaxTree = some tree := by
  rw [← parser_eq]
  change project (fun s => grammar.interpret s) tokens syntaxTree = some tree
  unfold Format.interpret
  rw [scope?_eq]
  simp only [dollar]
  kernel_reflexivity

end

def files : Files String := ⟨[("SplitRequests.module",Split.text)],text⟩
def parse : Reader.Parse := ⟨[Split.certificate],certificate⟩
def trees : Files Atom := ⟨[("SplitRequests.module",Split.tree)],tree⟩

theorem parsed : reader.fileTrees files parse = some trees :=
  Ordered.SplitCopies.two_files reader "SplitRequests.module" Split.text text Split.certificate
    certificate Split.tree tree Split.parsed
      (Batch.file_read _ _ _ _ _ _ scan_source replay projected)

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames.Editorial
