module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopySource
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

/-! # Kernel replay of the copy module's source certificate -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies

open ModuleGrammar Notation
open ReceivingOrigins.Literals (table literals)
open CertifiedStages.Partitions (grammar parser_eq scope?_eq dollar)

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem scanned : scan table characters = some tokens := by kernel_reflexivity

theorem scan_source : reader.scan text = some tokens := by
  obtain ⟨fmt,parsed,installed⟩ := Notation.selected
  have h := literals
  rw [parsed,Option.map_some,Option.some.injEq] at h
  rw [← installed,← spelling]
  change scan fmt.literals (String.ofList characters).toList = some tokens
  rw [String.toList_ofList,h,scanned]

theorem replay : reader.plan.replay tokens certificate = some rootTree := by
  rw [← parser_eq]
  kernel_reflexivity

theorem projected : project reader.grammar.action tokens rootTree = some tree := by
  rw [← parser_eq]
  change project (fun s => grammar.interpret s) tokens rootTree = some tree
  unfold Format.interpret
  rw [scope?_eq]
  simp only [dollar]
  kernel_reflexivity

end

theorem two_files (r : Reader) (key a b : String)
    (u v : Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate.Certificate)
    (x y : Mettapedia.Languages.MeTTa.OSLFCore.Atom)
    (first : r.fileTrees ⟨[],a⟩ ⟨[],u⟩ = some ⟨[],x⟩)
    (second : r.fileTrees ⟨[],b⟩ ⟨[],v⟩ = some ⟨[],y⟩) :
    r.fileTrees ⟨[(key,a)],b⟩ ⟨[u],v⟩ = some ⟨[(key,x)],y⟩ := by
  simp [Reader.fileTrees,Reader.trees,Option.bind_eq_some_iff] at first second
  simp [Reader.fileTrees,Reader.trees,first,second]

theorem parsed : reader.fileTrees files parse = some trees :=
  two_files reader "SplitRequests.module" Split.text text Split.certificate certificate Split.tree tree
    Split.parsed (Batch.file_read _ _ _ _ _ _ scan_source replay projected)

#print axioms parsed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitCopies
