module

public import Mettapedia.OSLF.MeTTaIL.ScopedRoot
public import Mettapedia.OSLF.Framework.ScopedTypeSynthesis

/-!
# Complete scoped root queries

Freshness and relation queries, including quantified ones, do not inspect
a recursive successor function. Hence the depth-one scoped query covers
every fixed-input step of a nonrecursive presentation. Equation-freedom
makes it a complete query of the corresponding semantic theory as well.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ScopedTypeSynthesis

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax Match ScopedReduction
open ContextualStep (NoncontextualPremises BasePremiseEvaluator engineBasePremises)
open Engine (RelationEnv)

theorem nonrecursive_premises (base : BasePremiseEvaluator) (lang : LanguageDef.Source)
    (first second : Pattern → List Pattern) (sites : Pattern) {ps : List Premise}
    (simple : NoncontextualPremises ps) (bs : Bindings) :
    premisesUsing base lang first sites ps bs = premisesUsing base lang second sites ps bs := by
  induction simple generalizing sites bs with
  | nil => rfl
  | freshness _ ih | relationQuery _ ih =>
    rw [premisesUsing, premisesUsing, funext (ih sites)]
    rfl
  | @forAll collection parameter body premises _ _ inner rest =>
    have same : ∀ b,
        premiseUsing base lang first (ReferenceStep.bodySites sites collection parameter) b body =
          premiseUsing base lang second (ReferenceStep.bodySites sites collection parameter) b body := by
      intro b
      simpa only [premisesUsing, List.flatMap_singleton'] using
        inner (ReferenceStep.bodySites sites collection parameter) b
    rw [premisesUsing, premisesUsing, premiseUsing, premiseUsing, funext same, funext (rest sites)]

theorem scoped_root_stable (env : RelationEnv) (lang : LanguageDef.Source)
    (nonrecursive : ∀ rule ∈ lang.rewrites, NoncontextualPremises rule.premises)
    (fuel : ℕ) (source : Pattern) :
    reductsUsing env lang (fuel + 1) source = rewriteStepWithPremisesUsing env lang source := by
  simp only [rewriteStepWithPremisesUsing, reductsUsing, rewriteAt]
  apply List.flatMap_congr
  intro rule member
  simp only [applyRuleUsing]
  apply List.flatMap_congr
  intro b _
  rw [nonrecursive_premises _ _ _ (fun _ => []) _ (nonrecursive rule member)]

theorem scoped_root_iff_fixed (env : RelationEnv) (lang : LanguageDef.Source)
    (nonrecursive : ∀ rule ∈ lang.rewrites, NoncontextualPremises rule.premises)
    (source target : Pattern) :
    target ∈ rewriteStepWithPremisesUsing env lang source ↔ ReferenceStep.Fixed.Step env lang source target := by
  constructor
  · exact fun listed => sound lang env (fuel := 1) listed
  · intro step
    obtain ⟨n,later⟩ := complete lang env step
    rw [← scoped_root_stable env lang nonrecursive n source]
    exact later _ (by omega)

theorem mem_scoped_root_iff_step (env : RelationEnv) (lang : LanguageDef.Source)
    (equationFree : lang.isEquationFree = true)
    (nonrecursive : ∀ rule ∈ lang.rewrites, NoncontextualPremises rule.premises)
    (source target : Pattern) :
    target ∈ rewriteStepWithPremisesUsing env lang source ↔ (scopedGSLTUsing env lang).Step source target :=
  (scoped_root_iff_fixed env lang nonrecursive source target).trans
    (scopedSemanticReducesUsing_iff_of_equation_free env equationFree source target).symm

end Mettapedia.OSLF.Framework.ScopedTypeSynthesis
