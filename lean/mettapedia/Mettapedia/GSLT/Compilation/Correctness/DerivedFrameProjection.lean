module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFramePrint
public import Mettapedia.GSLT.Compilation.Correctness.OrderedBatchReplay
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
# Replay the two proposed projection certificates

Each stage has a scanner result, an actual parse replayed from those
tokens, and an independently evaluated syntax-tree projection.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames.Projection.Side

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table literals)
open CertifiedStages.Partitions (grammar parser_eq scope?_eq dollar)

variable (s : Side)

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem scanned : scan table s.input.1 = some s.tokens := by
  cases s <;> kernel_reflexivity

theorem scan_source : reader.scan s.text = some s.tokens := by
  obtain ⟨fmt,parsed,installed⟩ := Notation.selected
  have h := literals
  rw [parsed,Option.map_some,Option.some.injEq] at h
  rw [← installed]
  change scan fmt.literals (String.ofList s.input.1).toList = some s.tokens
  rw [String.toList_ofList,h,s.scanned]

theorem replay : reader.plan.replay s.tokens s.certificate = some s.root := by
  rw [← parser_eq]
  cases s <;> kernel_reflexivity

theorem projected : project reader.grammar.action s.tokens s.root = some s.tree := by
  rw [← parser_eq]
  change project (fun s => grammar.interpret s) s.tokens s.root = some s.tree
  unfold Format.interpret
  rw [scope?_eq]
  simp only [dollar]
  cases s <;> kernel_reflexivity

end

theorem parsed : reader.fileTrees s.files s.parse = some s.trees :=
  Ordered.Batch.file_read reader s.text s.certificate s.tokens s.root s.tree
    s.scan_source s.replay s.projected

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames.Projection.Side
