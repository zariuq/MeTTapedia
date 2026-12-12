module

public import Mettapedia.Languages.Megalodon.AuthoredTheory
public import Mettapedia.GSLT.Compilation.EvaluationComparisonRank

/-! # Declaration order is visible at a comparison of names

One definition is the identity and the second is an alias for it. Giving
the names equal ranks starts the left unfolding. Distinguishing their
ranks can start the right unfolding, while preserving the answer.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.Megalodon.AuthoredConversion.RankControls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation.EvaluationComparison (Theory)
open Mettapedia.GSLT.Control.Comparison

def idHead : Pattern := .apply "Named" [.fvar "id"]
def aliasHead : Pattern := .apply "Named" [.fvar "alias"]
def identity : Pattern := .apply "Lam" [.apply "Prop" [],.lambda none (.bvar 0)]
def guest := authored [(7,[.fvar "id",identity]),(7,[.fvar "alias",idHead])]
def splitRank (h : Pattern) (i : Nat) := if h = aliasHead then i+1 else i
def ends : Question Pattern Mettapedia.GSLT.Compilation.EvaluationComparison.Key :=
  .ends (.stuck idHead []) (.stuck aliasHead [])

theorem first_changes : guest.language.next ends = .goto (.back identity [] (.stuck aliasHead [])) ∧
    (guest.language.rerank splitRank).next ends = .goto (.right (.stuck idHead []) idHead []) := by decide +kernel

theorem splitting_tie_observable : ¬guest.language.OrderAgreement splitRank := by
  intro ok
  have eq := (Language.next_rerank_iff ..).mpr ok ends
  rw [first_changes.1,first_changes.2] at eq
  contradiction

theorem answer_agrees : guest.language.answer 100 idHead aliasHead = some true ∧
    (guest.language.rerank splitRank).answer 100 idHead aliasHead = some true := by decide +kernel

theorem preserves_sparse_order (budget : Nat) (a b : Pattern) :
    (guest.mapRanks (fun i => 3*i+17)).language.answer budget a b = guest.language.answer budget a b :=
  guest.budget_mapRanks _ (guest.strictlyMonotone_agrees _ (fun _ _ lt => by omega)) budget a b

end Mettapedia.Languages.Megalodon.AuthoredConversion.RankControls
