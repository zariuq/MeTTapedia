module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyDivergenceSource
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

/-! # Kernel replay of the second import's source certificate -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitAgain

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

theorem imports (r : Reader) (key next a b c : String)
    (u v w : Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate.Certificate)
    (x y z : Mettapedia.Languages.MeTTa.OSLFCore.Atom)
    (previous : r.fileTrees ⟨[(key,a)],b⟩ ⟨[u],v⟩ = some ⟨[(key,x)],y⟩)
    (main : r.fileTrees ⟨[],c⟩ ⟨[],w⟩ = some ⟨[],z⟩) :
    r.fileTrees ⟨[(key,a),(next,b)],c⟩ ⟨[u,v],w⟩ = some ⟨[(key,x),(next,y)],z⟩ := by
  simp [Reader.fileTrees,Reader.trees,Option.bind_eq_some_iff] at previous main
  obtain ⟨first,second⟩ := previous
  simp [Reader.fileTrees,Reader.trees,first,second,main]

theorem parsed : reader.fileTrees files parse = some trees :=
  imports reader "SplitRequests.module" "SplitCopies.module" Split.text SplitCopies.text text
    Split.certificate SplitCopies.certificate certificate Split.tree SplitCopies.tree tree
    SplitCopies.parsed (Batch.file_read _ _ _ _ _ _ scan_source replay projected)

#print axioms parsed

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.SplitAgain
