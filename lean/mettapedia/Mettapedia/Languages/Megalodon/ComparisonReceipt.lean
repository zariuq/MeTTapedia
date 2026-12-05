import Mettapedia.Languages.Megalodon.ComparisonOutcome

/-! # Replaying a verdict on a public comparison question

The caller supplies a directed transcript of primitive firings. The checked
question fixes the terms, definitions and available work. After a positive
outcome the elaborator writes concrete Tier-0 nodes and replays them at the
requested endpoints. A wrong rule, position, intermediate term or endpoint
can be rejected by the kernel without trusting the transcript producer.
-/
set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.ComparisonText.Query
open RuleModuleBindings (Tm)
open RuleModuleLazyConv PlainConversion ConversionEvidence
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open Mettapedia.Logic.TierZero (check)
open Mettapedia.Logic.TierZero.ComputedConversion

abbrev Transcript (tt : TermTrie) := List (DirectedFiring (megalodonComp (defsOfTermTrie tt)))
abbrev Article (tt : TermTrie) := ConversionArticle (megalodonComp (defsOfTermTrie tt))

/-- Check the logical claim of an externally reported positive outcome.
Its work meter is immaterial to Tier-0 replay. -/
def replay (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (script : String)
    (report : Mettapedia.GSLT.Compilation.EvaluationLocalWords.FiniteRounds.Meter) (edges : Transcript tt) : Option (Article tt) := do
  let _ ← read (asked s tt w a b) script
  guard (readout report == .answer true)
  checkedChain (C := megalodonComp (defsOfTermTrie tt)) (erase a) (erase b) edges

/-- An accepted externally supplied report and transcript establish conversion
against the requested definitions even when the producer is untrusted. -/
theorem replay_sound {s tt w a b script report edges proof} (ok : replay s tt w a b script report edges = some proof) :
    (∃ q, read (asked s tt w a b) script = some q) ∧ readout report = .answer true ∧
    check (P := conversion (megalodonComp (defsOfTermTrie tt))) [] proof.1 proof.2 (erase a,erase b) = true ∧
    BetaEtaDeltaConv (defsOfTermTrie tt) (erase a) (erase b) := by
  cases parsed : read (asked s tt w a b) script with
  | none => simp [replay,parsed] at ok
  | some q =>
    by_cases accept : readout report = .answer true
    · have article : checkedChain (C := megalodonComp (defsOfTermTrie tt)) (erase a) (erase b) edges = some proof := by simpa [replay,parsed,accept] using ok
      have valid := ((checkedChain_iff (C := megalodonComp (defsOfTermTrie tt))).mp article).2
      exact ⟨⟨q,rfl⟩,accept,valid,(megalodonComp_eqvGen_iff ..).mp
        ((check_iff_eqvGen (C := megalodonComp (defsOfTermTrie tt)) ..).mp ⟨proof.1,proof.2,valid⟩)⟩
    · simp [replay,parsed,accept] at ok

def certify (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (script : String) (edges : Transcript tt) :
    Option (Article tt) := do
  let q ← read (asked s tt w a b) script
  guard (readout (execute q) == .answer true)
  checkedChain (C := megalodonComp (defsOfTermTrie tt)) (erase a) (erase b) edges

theorem certify_iff {s tt w a b script edges proof} :
    certify s tt w a b script edges = some proof ↔
      (∃ q, read (asked s tt w a b) script = some q ∧ readout (execute q) = .answer true) ∧
      proof = writeChain (C := megalodonComp (defsOfTermTrie tt)) (erase a) edges ∧ check (P := conversion (megalodonComp (defsOfTermTrie tt))) [] proof.1 proof.2 (erase a,erase b) = true := by
  cases parsed : read (asked s tt w a b) script with
  | none => simp [certify,parsed]
  | some q =>
    by_cases accept : readout (execute q) = .answer true
    · simp [certify,parsed,accept,checkedChain_iff]
    · simp [certify,parsed,accept]

/-- Every delivered yes admits an executable transcript. The bound is in
comparison questions, independently of native store inspections. -/
theorem has_transcript {s tt w a b script q} (qualified : read (asked s tt w a b) script = some q)
    (closed : ClosedProtDefs tt) (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    (released : readout (execute q) = .answer true) :
    ∃ (n : Nat) (edges : Transcript tt) (proof : Article tt),
      (DerivedComparison.language tt).comparison.Gives n (.goto (.terms a b)) true ∧
      edges.length ≤ 2*n ∧ certify s tt w a b script edges = some proof ∧ proof.1.length ≤ 3*edges.length+1 := by
  let S := AuthoredConversion.authored (AuthoredConversion.definitions s tt)
  have authored := (finds_iff closed w closedA closedB).mp (answer_sound qualified released)
  obtain ⟨n,gives⟩ := (AuthoredConversion.decides_written (S := S) (AuthoredConversion.authored_reads _)
    closed rfl w closedA closedB).mp authored
  obtain ⟨edges,article,count,written,size⟩ := (DerivedComparison.accepted_chain closed closedA closedB gives).transcript
  exact ⟨n,edges,article,gives,count,certify_iff.mpr ⟨⟨q,qualified,released⟩,(checkedChain_iff (C := megalodonComp (defsOfTermTrie tt))).mp written⟩,size⟩

end Mettapedia.Languages.Megalodon.ComparisonText.Query
