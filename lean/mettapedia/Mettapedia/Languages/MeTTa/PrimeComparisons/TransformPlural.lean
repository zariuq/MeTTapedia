module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.TransformSharing
public import Mettapedia.Languages.MeTTa.PrimeComparisons.PluralSemanticGrounding
public import Mettapedia.SetTheory.CarveOuts.Sites.GSets
public import Mettapedia.SetTheory.CarveOuts.Sheaves.CircleCovers

/-!
# An invariant price is not a coherent choice

The action changes the names of two alternatives. Invariance of a price
is a weaker requirement than selecting an alternative fixed by every
renaming. Neither condition is the licence to share two provider calls.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.TransformPlural

open Mettapedia.SetTheory.CarveOuts.Sites
open Mettapedia.GSLT.Core.NonFactorization
open _root_.CategoryTheory
open TransformSharing

theorem swap_prices_iff {R : Type*} (w : Bool → R) :
    (∀ g : Flip, ∀ b : Bool, w (g • b) = w b) ↔ w true = w false := by
  constructor
  · intro h; exact h .flip false
  · intro eq g b
    cases g <;> cases b
    · rfl
    · rfl
    · exact eq
    · exact eq.symm

/-- Under the swap there is one normalized rational valuation. It
preserves mass and still distinguishes the two allocation sites. -/
theorem symmetric_prices_detect_allocation (w : Bool → ℚ)
    (normalized : w false + w true = 1) (invariant : ∀ g : Flip, ∀ b : Bool, w (g • b) = w b) :
    total w (fun _ _ => 1) outside = total w (fun _ _ => 1) inside ∧
    ¬ (∀ pay, total w pay outside = total w pay inside) := by
  have eq := (swap_prices_iff w).mp invariant
  obtain ⟨left, right⟩ := normalized_mass w normalized
  refine ⟨left.trans right.symm, fun same => ?_⟩
  have mixed := ((all_rewards_iff w).mp same).2 false true (by decide)
  rw [eq] at mixed normalized
  rcases mul_eq_zero.mp mixed with z | z <;> norm_num [z] at normalized

/-- Even keeping an ordered list of alternatives (hence all its priced
folds) and *every* verdict in the equality language misses the action. -/
theorem ordered_answers_forget_global_choice :
    ¬ Factors (fun p : (X : Action Type Flip) × List X.V =>
      ((⟨p.1.V, p.2⟩ : (V : Type) × List V), sentenceVerdicts p.1))
      (fun p => GlobalElement p.1) := by
  refine NonTrivialFiber.not_factors ⟨⟨trivialBool, [false, true]⟩, ⟨swapBool, [false, true]⟩,
    ?_, fun h => not_globalElement_swap (Eq.mp h globalElement_trivial)⟩
  exact Prod.ext rfl (factors_frameReading.constantOnFibers _ _ frameReading_swap_trivial.symm)

/-- In the circle example even an arbitrary downstream revaluation
of the sectionwise test cannot reconstruct local surjectivity (epi). -/
theorem sectionwise_scores_miss_epi {V : Type*} (value : Prop → V) :
    let score := fun f => value (Mettapedia.SetTheory.CarveOuts.Sheaves.sectionwiseSurjective f)
    ¬ Factors score (fun f => Epi f) := by
  intro score h
  exact Mettapedia.SetTheory.CarveOuts.Sheaves.pointwise_does_not_factor_epi
    (Factors.trans ⟨value, fun _ => rfl⟩ h)

section Replay

open PluralSemanticGrounding (setCoreTheory primeTheory primeContract setCoreToCandidate)
open PluralSemanticGrounding.Canary Mettapedia.Languages.Megalodon.SetCoreSemanticAuthority

/-- Two true set-core sentences have different replay jurisdictions in
the same hosted theory. The first is exhibited by a checked proof; the
second lies beyond the authority of the checker. -/
theorem truth_forgets_jurisdiction :
    let route := setCoreToCandidate.{0, 0}
    ¬ Factors (fun x : setCoreTheory.Claim () =>
      primeTheory.Meaning (route.mapKind ()) (route.mapClaim () x))
      (fun x => primeTheory.Scope (route.mapKind ()) (route.mapClaim () x)) := by
  intro route
  refine NonTrivialFiber.not_factors ⟨identityFormula,
    ModelQualifiedSetCoreChecker.quantifiedIdentity, ?_, ?_⟩
  · exact propext (iff_of_true (route.meaning_preserved () _ identity_has_external_meaning)
      quantifiedIdentity_meaning_in_prime.{0, 0, 0, 0})
  · intro eq
    exact quantifiedIdentity_not_scope_in_prime.{0, 0, 0, 0} (Eq.mp eq
      ((primeContract.scopeAuthority _).sound _ _ setCore_identity_replays_in_prime.{0, 0, 0, 0}))

end Replay

end Mettapedia.Languages.MeTTa.PrimeComparisons.TransformPlural
