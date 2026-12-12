module

public import Mettapedia.Computability.PNP.CruxKpolySupportFullRuleCardinality

/-!
# CruxSynthesisRegressionKpolySupportRuleCardinality

Finite-cardinality exact-decoder obstruction regressions.
-/

@[expose] public section

namespace Mettapedia.Computability.PNP.CruxSynthesisRegression

open Mettapedia.Computability.PNP
universe u v w z

theorem kpoly_anchor_support_full_rule_no_observed_rule_injective_regression
    {Z : Type v} [Fintype Z] {Block : Type v} [Fintype Block] {k : ℕ}
    (visibleOf : Block → ExactVisiblePostSwitchData Z k)
    (hcard :
      Fintype.card Block < Fintype.card (ExactVisiblePostSwitchData Z k)) :
    ¬ Function.Injective
        (supportFullRuleActualSwitchedLocalInterface visibleOf).outputFamily.predict := by
  exact
    kpolyCoverage_anchor_supportFullRule_no_observedRuleMap_injective_below_surfaceCard
      visibleOf hcard

theorem kpoly_anchor_support_full_rule_distinct_rules_same_output_regression
    {Z : Type v} [Fintype Z] {Block : Type v} [Fintype Block] {k : ℕ}
    (visibleOf : Block → ExactVisiblePostSwitchData Z k)
    (hcard :
      Fintype.card Block < Fintype.card (ExactVisiblePostSwitchData Z k)) :
    ∃ rule₀ rule₁ : ExactVisibleRule Z k,
      rule₀ ≠ rule₁ ∧
        (supportFullRuleActualSwitchedLocalInterface visibleOf).outputFamily.predict rule₀ =
          (supportFullRuleActualSwitchedLocalInterface visibleOf).outputFamily.predict rule₁ ∧
        (supportFullRuleActualSwitchedLocalInterface visibleOf).predictorFamily.predict rule₀ ≠
          (supportFullRuleActualSwitchedLocalInterface visibleOf).predictorFamily.predict rule₁ := by
  exact
    kpolyCoverage_anchor_supportFullRule_distinct_rules_same_output_below_surfaceCard
      visibleOf hcard

theorem kpoly_anchor_support_full_rule_no_exact_decoder_regression
    {Z : Type v} [Fintype Z] {Block : Type v} [Fintype Block] {k : ℕ}
    (visibleOf : Block → ExactVisiblePostSwitchData Z k)
    (hcard :
      Fintype.card Block < Fintype.card (ExactVisiblePostSwitchData Z k)) :
    ¬ ∃ decode : (Block → Bool) → ExactVisibleRule Z k,
      ∀ rule : ExactVisibleRule Z k,
        decode
            ((supportFullRuleActualSwitchedLocalInterface visibleOf).outputFamily.predict rule) =
          rule := by
  exact
    kpolyCoverage_anchor_supportFullRule_no_exactDecoder_below_surfaceCard
      visibleOf hcard

theorem kpoly_anchor_support_full_rule_exists_unobservable_eval_regression
    {Z : Type v} [Fintype Z] {Block : Type v} [Fintype Block] {k : ℕ}
    (visibleOf : Block → ExactVisiblePostSwitchData Z k)
    (hcard :
      Fintype.card Block < Fintype.card (ExactVisiblePostSwitchData Z k)) :
    ∃ u₀ : ExactVisiblePostSwitchData Z k,
      ¬ ∃ decode : (Block → Bool) → Bool,
        ∀ rule : ExactVisibleRule Z k,
          decode
              ((supportFullRuleActualSwitchedLocalInterface visibleOf).outputFamily.predict rule) =
            rule u₀ := by
  exact
    kpolyCoverage_anchor_supportFullRule_exists_unobservable_eval_below_surfaceCard
      visibleOf hcard

end Mettapedia.Computability.PNP.CruxSynthesisRegression
