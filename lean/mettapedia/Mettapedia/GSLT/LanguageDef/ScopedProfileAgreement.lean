module

public import Mettapedia.OSLF.MeTTaIL.ScopedRoot
public import Mettapedia.GSLT.LanguageDef.NormalizationPath
public import Mettapedia.GSLT.LanguageDef.ScopePolicies.CoreLanguageDef
public import Mettapedia.GSLT.LanguageDef.StructuredC
public import Mettapedia.GSLT.LanguageDef.ContextualEffectTreeLanguage
public import Mettapedia.Languages.MeTTa.MeTTaZero

/-!
# Scope agreements for existing contextual presentations

These presentations retain proofs phrased in terms of the contextual
relation. Their rules meet its comparison criterion. For arbitrary inputs
and environments the ordered answers and first-reduct endpoints therefore
agree with the scoped evaluator. The StructuredC theorem concerns the
formal language and all of its terms.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Mettapedia.GSLT.LanguageDef.ScopedProfileAgreement

open Mettapedia.OSLF.MeTTaIL Syntax
open Engine (RelationEnv)
open ReferenceStep (ReferenceProfile)
open ContextualStep (engineBasePremises)

theorem structured_aligned : ReferenceProfile StructuredC.language :=
  List.all_eq_true.mp (by decide +kernel)

theorem effect_aligned : ReferenceProfile ContextualEffectTreeLanguage.language :=
  List.all_eq_true.mp (by decide +kernel)

theorem fresh_aligned : ReferenceProfile ScopePolicies.lexicalFreshCore :=
  List.all_eq_true.mp (by decide +kernel)

theorem zero_aligned : ReferenceProfile Mettapedia.Languages.MeTTa.MeTTaZero.language :=
  List.all_eq_true.mp (by decide +kernel)

/-- The path recorder for a contextual graph computes the scoped endpoint
at every pair of budgets when that graph is aligned. -/
theorem recorded_endpoint {lang : LanguageDef.Source} (aligned : ReferenceProfile lang) (env : RelationEnv)
    (laws : TotalGSLT.ReductionRespectsEquationsUsing env lang) (depth steps : ℕ) (source : Pattern) :
    (NormalizationPath.normalizeFirstRunUsing env lang laws depth steps source).endpoint =
      ScopedReduction.normalizeFirstUsing env lang depth steps source :=
  (NormalizationPath.normalizeFirstRunUsing env lang laws depth steps source).endpoint_eq.trans
    (ScopedReduction.normalizeFirstAt_eq_of_aligned _ lang aligned depth steps source).symm

theorem structured_endpoint (env : RelationEnv)
    (laws : TotalGSLT.ReductionRespectsEquationsUsing env StructuredC.language)
    (depth steps : ℕ) (source : Pattern) :
    (NormalizationPath.normalizeFirstRunUsing env StructuredC.language laws depth steps source).endpoint =
      ScopedReduction.normalizeFirstUsing env StructuredC.language depth steps source :=
  recorded_endpoint structured_aligned env laws depth steps source

theorem effect_execute (fuel : ℕ) (source : Pattern) :
    ContextualEffectTreeLanguage.execute fuel source =
      ScopedReduction.reductsUsing ContextualEffectTreeLanguage.relationEnv
        ContextualEffectTreeLanguage.language fuel source :=
  (ScopedReduction.rewriteAt_eq_of_aligned _ _ effect_aligned _ _).symm

theorem fresh_reducts (source : Pattern) :
    ScopePolicies.coreReducts source =
      ScopedReduction.reducts ScopePolicies.lexicalFreshCore 1 source :=
  (ScopedReduction.rewriteAt_eq_of_aligned _ _ fresh_aligned _ _).symm

theorem zero_reducts (env : RelationEnv) (source : Pattern) :
    Engine.rewriteStepWithPremisesUsing env Mettapedia.Languages.MeTTa.MeTTaZero.language source =
      ScopedReduction.rewriteStepWithPremisesUsing env Mettapedia.Languages.MeTTa.MeTTaZero.language source :=
  (ScopedReduction.root_eq_of_aligned _ _ zero_aligned _).symm

end Mettapedia.GSLT.LanguageDef.ScopedProfileAgreement
