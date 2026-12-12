module

public import Mettapedia.Logic.TierZero.ConversionChains
public import Mettapedia.Languages.Megalodon.ComparisonExplanation
public import Mettapedia.Languages.Megalodon.ComparisonTermDecoder

/-! # Conversion proofs for authored Megalodon terms

Elaborate directed firings in the authored term syntax and check their chain
between the original Megalodon terms under the supplied definitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ComparisonText.Recording

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open AuthoredTerms (Spelling)
open AuthoredConversion (Places)
open RuleModuleBindings (Tm)
open RuleModuleLazyConv PlainConversion ConversionEvidence
open Mettapedia.Logic.TierZero (check)
open Mettapedia.Logic.TierZero.ComputedConversion
open Explanation (Use)

def translate (s : Spelling) (w : Places) (v : TermDecoder.Vocabulary) (tt : TermTrie)
    (start : Pattern) : List Use → Option (List (DirectedFiring (megalodonComp (defsOfTermTrie tt))))
  | [] => some []
  | u :: rest => do
    let next ← u.apply start
    let t ← TermDecoder.read s w v next
    let edge : DirectedFiring (megalodonComp (defsOfTermTrie tt)) := if u.backwards then
      .backward u.event.rule u.position (erase t) else .forward u.event.rule u.position (erase t)
    return edge :: (← translate s w v tt next rest)

structure Receipt (tt : TermTrie) where
  uses : List Use
  edges : List (DirectedFiring (megalodonComp (defsOfTermTrie tt)))
  article : ConversionArticle (megalodonComp (defsOfTermTrie tt))

/-- Elaborate positional object moves and replay the proof against the
original terms and kernel environment. -/
def checkUses (s : Spelling) (tt : TermTrie) (w : Places) (a b : Tm) (uses : List Use) : Option (Receipt tt) := do
  let edges ← translate s w (TermDecoder.vocabulary tt a b) tt (w.write s a) uses
  let article ← checkedChain (C := megalodonComp (defsOfTermTrie tt)) (erase a) (erase b) edges
  return ⟨uses,edges,article⟩

structure Certified (tt : TermTrie) (a b : Tm) where
  receipt : Receipt tt
  replayed : check (P := conversion (megalodonComp (defsOfTermTrie tt))) []
    receipt.article.1 receipt.article.2 (erase a,erase b) = true

theorem Certified.convertible {tt : TermTrie} {a b : Tm} (result : Certified tt a b) :
    BetaEtaDeltaConv (defsOfTermTrie tt) (erase a) (erase b) :=
  (megalodonComp_eqvGen_iff ..).mp ((check_iff_eqvGen (C := megalodonComp (defsOfTermTrie tt)) ..).mp
    ⟨result.receipt.article.1,result.receipt.article.2,result.replayed⟩)

theorem checkUses_sound {s tt w a b uses receipt}
    (accepted : checkUses s tt w a b uses = some receipt) :
    check (P := conversion (megalodonComp (defsOfTermTrie tt))) []
      receipt.article.1 receipt.article.2 (erase a,erase b) = true := by
  unfold checkUses at accepted
  obtain ⟨edges,_,tail⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨article,checked,ok⟩ := Option.bind_eq_some_iff.mp tail
  cases ok
  exact ((checkedChain_iff (C := megalodonComp (defsOfTermTrie tt))).mp checked).2

end Mettapedia.Languages.Megalodon.ComparisonText.Recording
