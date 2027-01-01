module

public import Mettapedia.OSLF.MeTTaIL.ScopedReduction
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepInputAgreement

/-!
# Single-layer scoped reduction and article consistency

The root interface consumes one rule layer. Relation queries may produce
new variables, and moving those variables in a result uses their sites in
the rule. Article consistency checks only the supplied children. It does
not certify that a producer supplied every premise.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ScopedReduction

open Syntax
open Engine (RelationEnv ProofArticle patternContains)
open ContextualStep (engineBasePremises)

def applyRuleWithPremisesUsing (env : RelationEnv) (lang : LanguageDef.Source)
    (rule : RewriteRule) (term : Pattern) : List Pattern :=
  applyRuleUsing (engineBasePremises env) lang (fun _ => []) rule term

def applyRuleWithPremises (lang : LanguageDef.Source) (rule : RewriteRule) (term : Pattern) : List Pattern :=
  applyRuleWithPremisesUsing RelationEnv.empty lang rule term

def rewriteStepWithPremisesUsing (env : RelationEnv) (lang : LanguageDef.Source) (term : Pattern) : List Pattern :=
  reductsUsing env lang 1 term

def rewriteStepWithPremises (lang : LanguageDef.Source) (term : Pattern) : List Pattern :=
  rewriteStepWithPremisesUsing RelationEnv.empty lang term

theorem root_iff_stepAt (env : RelationEnv) (lang : LanguageDef.Source) (source target : Pattern) :
    target ∈ rewriteStepWithPremisesUsing env lang source ↔ StepAt env lang 1 source target :=
  mem_reducts_iff_stepAt lang env

open ReferenceStep in
/-- On a region where requests and their returned bindings transfer in both
directions, bounded scoped execution lists exactly the depth-bounded targets
of the schematic relation. A fixed-input answer alone provides no transfer. -/
theorem schematic_iff_of_compatible {region : Pattern → Prop} {env : RelationEnv} {lang : LanguageDef.Source}
    (forward : Inputs.CompatibleOn region env lang .literal .schematic)
    (backward : Inputs.CompatibleOn region env lang .schematic .literal)
    {source : Pattern} (inside : region source) (target : Pattern) (fuel : ℕ) :
    target ∈ reductsUsing env lang fuel source ↔
      ∃ w, ReferenceStep.StepValid env lang source w target ∧ w.depth ≤ fuel := by
  rw [mem_reducts_iff_stepAt]
  exact exists_congr fun w => and_congr (Inputs.valid_on forward backward inside w) Iff.rfl

theorem root_iff_rule (env : RelationEnv) (lang : LanguageDef.Source) (source target : Pattern) :
    target ∈ rewriteStepWithPremisesUsing env lang source ↔
      ∃ rule ∈ lang.rewrites, target ∈ applyRuleWithPremisesUsing env lang rule source := by
  simp only [rewriteStepWithPremisesUsing, reductsUsing, rewriteAt, List.mem_flatMap, applyRuleWithPremisesUsing]

def checkProofArticleWithEnv (env : RelationEnv) (lang : LanguageDef.Source) : ℕ → ProofArticle → Bool
  | 0, _ => false
  | fuel + 1, article =>
    let localOk := (rewriteStepWithPremisesUsing env lang article.witness).contains article.result
    let exportOk := patternContains article.exported article.result
    let childrenOk := article.children.all fun child =>
      checkProofArticleWithEnv env lang fuel child && patternContains child.exported article.witness
    localOk && exportOk && childrenOk

def ArticleConsistent (env : RelationEnv) (lang : LanguageDef.Source) : ℕ → ProofArticle → Prop
  | 0, _ => False
  | fuel + 1, article =>
    (StepAt env lang 1 article.witness article.result ∧ patternContains article.exported article.result = true) ∧
      ∀ child ∈ article.children, ArticleConsistent env lang fuel child ∧
        patternContains child.exported article.witness = true

theorem checkProofArticle_iff (env : RelationEnv) (lang : LanguageDef.Source) (fuel : ℕ) (article : ProofArticle) :
    checkProofArticleWithEnv env lang fuel article = true ↔ ArticleConsistent env lang fuel article := by
  induction fuel generalizing article with
  | zero => simp [checkProofArticleWithEnv, ArticleConsistent]
  | succ fuel ih =>
    simp [checkProofArticleWithEnv, ArticleConsistent, root_iff_stepAt, ih]

theorem checkProofArticle_eq_of_aligned (env : RelationEnv) (lang : LanguageDef.Source)
    (aligned : ReferenceStep.ReferenceProfile lang) (fuel : ℕ) (article : ProofArticle) :
    checkProofArticleWithEnv env lang fuel article = Engine.checkProofArticleWithEnv env lang fuel article := by
  induction fuel generalizing article with
  | zero => rfl
  | succ fuel ih =>
    simp only [checkProofArticleWithEnv, Engine.checkProofArticleWithEnv, rewriteStepWithPremisesUsing,
      root_eq_of_aligned lang env aligned, ih]

end Mettapedia.OSLF.MeTTaIL.ScopedReduction
