module

public import Mettapedia.Languages.Megalodon.ComparisonTextAdequacy

@[expose] public section

/-! # Conversion transcripts for accepted comparison judgments

A positive comparison judgment yields a directed transcript and a checked
Tier-0 article for its endpoints.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.Query
open RuleModuleBindings (Tm)
open RuleModuleLazyConv PlainConversion ConversionEvidence
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open Mettapedia.Logic.TierZero.ComputedConversion

abbrev Transcript (tt : TermTrie) := List (DirectedFiring (megalodonComp (defsOfTermTrie tt)))
abbrev Article (tt : TermTrie) := ConversionArticle (megalodonComp (defsOfTermTrie tt))

/-- A positive comparison judgment has a directed transcript and a checked
article against the original terms. The question and proof bounds count
source operations. -/
theorem has_transcript {s tt w a b} (answer : Finds s tt w a b true)
    (closed : ClosedProtDefs tt) (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true) :
    ∃ (n : Nat) (edges : Transcript tt) (proof : Article tt),
      (DerivedComparison.language tt).comparison.Gives n (.goto (.terms a b)) true ∧
      edges.length ≤ 2*n ∧
      checkedChain (C := megalodonComp (defsOfTermTrie tt)) (erase a) (erase b) edges = some proof ∧
      proof.1.length ≤ 3*edges.length+1 := by
  let S := AuthoredConversion.authored (AuthoredConversion.definitions s tt)
  have authored := (finds_iff closed w closedA closedB).mp answer
  obtain ⟨n,gives⟩ := (AuthoredConversion.decides_written (S := S) (AuthoredConversion.authored_reads _)
    closed rfl w closedA closedB).mp authored
  obtain ⟨edges,article,count,written,size⟩ := (DerivedComparison.accepted_chain closed closedA closedB gives).transcript
  exact ⟨n,edges,article,gives,count,written,size⟩

#print axioms has_transcript

end Mettapedia.Languages.Megalodon.ComparisonText.Query
