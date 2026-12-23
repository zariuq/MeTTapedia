module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedTree
import all Mettapedia.GSLT.Parsing.ClassAwareParserPackReplay
import all Mettapedia.GSLT.Parsing.ClassAwareParserPackLexicalReplay
import all Mettapedia.GSLT.Parsing.ClassAwareParserPackCorrespondence
import all Mettapedia.GSLT.Parsing.LanguageDefSyntaxCompiler
import all Mettapedia.GSLT.Compilation.Correctness.ModuleConstruction
import all Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
import all Mettapedia.GSLT.Compilation.Correctness.ModuleNotation
import all Mettapedia.OSLF.Framework.GrammarDerives
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions

open ModuleGrammar Notation
open Mettapedia.GSLT.Parsing.PresentationExprSemantics (CST)

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem start : grammar.parser.plan.machine.lexical.startSort = "ModuleFile" := by kernel_reflexivity
theorem test : (grammar.parser.plan.machine.structural[0]?).map (·.label) = some "MFile#0" := by kernel_reflexivity

theorem replay : reader.plan.replay tokens certificate = some root := by
  rw [← parser_eq]
  kernel_reflexivity

end

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions
