module

public import Mettapedia.Computability.PNP.CruxKpolySupportFullRuleAdaptiveQuery

/-!
# CruxSynthesisRegressionKpolySupportRuleAdaptiveQuery

Adaptive query-tree decoder reachability regressions.
-/

@[expose] public section

namespace Mettapedia.Computability.PNP.CruxSynthesisRegression

open Mettapedia.Computability.PNP
universe u v w z

theorem kpoly_anchor_support_full_rule_adaptive_query_decoder_of_all_queries_reachable_regression
    {Z : Type v} {Block : Type v} {α : Type v} {k : ℕ}
    (visibleOf : Block → ExactVisiblePostSwitchData Z k)
    (tree : AdaptiveBoolQueryTree (ExactVisiblePostSwitchData Z k) α)
    (hreach : AdaptiveBoolQueryTree.AllQueriesReachable visibleOf tree) :
    ∃ decode : (Block → Bool) → α,
      ∀ rule : ExactVisibleRule Z k,
        decode
            ((supportFullRuleActualSwitchedLocalInterface visibleOf).outputFamily.predict rule) =
          AdaptiveBoolQueryTree.eval rule tree := by
  exact
    kpolyCoverage_anchor_supportFullRule_adaptiveQueryDecoder_of_allQueriesReachable
      visibleOf tree hreach

theorem kpoly_anchor_support_full_rule_adaptive_query_decoder_iff_constant_regression
    {Z : Type v} {Block : Type v} {α : Type v} {k : ℕ}
    (visibleOf : Block → ExactVisiblePostSwitchData Z k)
    (tree : AdaptiveBoolQueryTree (ExactVisiblePostSwitchData Z k) α) :
    (∃ decode : (Block → Bool) → α,
      ∀ rule : ExactVisibleRule Z k,
        decode
            ((supportFullRuleActualSwitchedLocalInterface visibleOf).outputFamily.predict rule) =
          AdaptiveBoolQueryTree.eval rule tree) ↔
      ∀ {rule₀ rule₁ : ExactVisibleRule Z k},
        (supportFullRuleActualSwitchedLocalInterface visibleOf).outputFamily.predict rule₀ =
          (supportFullRuleActualSwitchedLocalInterface visibleOf).outputFamily.predict rule₁ →
        AdaptiveBoolQueryTree.eval rule₀ tree =
          AdaptiveBoolQueryTree.eval rule₁ tree := by
  exact
    kpolyCoverage_anchor_supportFullRule_adaptiveQueryDecoder_iff_constant_on_observedFibers
      visibleOf tree

theorem kpoly_anchor_support_full_rule_no_adaptive_query_decoder_of_same_output_eval_ne_regression
    {Z : Type v} {Block : Type v} {α : Type v} {k : ℕ}
    (visibleOf : Block → ExactVisiblePostSwitchData Z k)
    (tree : AdaptiveBoolQueryTree (ExactVisiblePostSwitchData Z k) α)
    {rule₀ rule₁ : ExactVisibleRule Z k}
    (hsame :
      (supportFullRuleActualSwitchedLocalInterface visibleOf).outputFamily.predict rule₀ =
        (supportFullRuleActualSwitchedLocalInterface visibleOf).outputFamily.predict rule₁)
    (hne :
      AdaptiveBoolQueryTree.eval rule₀ tree ≠
        AdaptiveBoolQueryTree.eval rule₁ tree) :
    ¬ ∃ decode : (Block → Bool) → α,
      ∀ rule : ExactVisibleRule Z k,
        decode
            ((supportFullRuleActualSwitchedLocalInterface visibleOf).outputFamily.predict rule) =
          AdaptiveBoolQueryTree.eval rule tree := by
  exact
    kpolyCoverage_anchor_supportFullRule_no_adaptiveQueryDecoder_of_same_output_eval_ne
      visibleOf tree hsame hne

theorem kpoly_anchor_support_full_rule_no_root_adaptive_query_decoder_regression
    {Z : Type v} {Block : Type v} {α : Type v} {k : ℕ}
    (visibleOf : Block → ExactVisiblePostSwitchData Z k)
    (u₀ : ExactVisiblePostSwitchData Z k)
    {valueFalse valueTrue : α}
    (hmiss : ∀ phi, visibleOf phi ≠ u₀)
    (hne : valueFalse ≠ valueTrue) :
    ¬ ∃ decode : (Block → Bool) → α,
      ∀ rule : ExactVisibleRule Z k,
        decode
            ((supportFullRuleActualSwitchedLocalInterface visibleOf).outputFamily.predict rule) =
          AdaptiveBoolQueryTree.eval rule
            (AdaptiveBoolQueryTree.query u₀
              (AdaptiveBoolQueryTree.leaf valueFalse)
              (AdaptiveBoolQueryTree.leaf valueTrue)) := by
  exact
    kpolyCoverage_anchor_supportFullRule_no_rootAdaptiveQueryDecoder_of_missed_point_ne
      visibleOf u₀ hmiss hne

end Mettapedia.Computability.PNP.CruxSynthesisRegression
