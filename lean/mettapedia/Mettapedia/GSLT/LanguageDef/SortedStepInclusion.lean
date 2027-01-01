module

public import Mettapedia.GSLT.LanguageDef.SortedStep

/-! # Positive inclusion of sorted rewrite systems

Keeping each complete constructor and rewrite declaration preserves sorted
steps, with the same bound context, sort, fuel and endpoints. This includes
steps required by quantified premises. The host relation environment is held
fixed.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.SortedRewriting

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open WellSorted (FreeTypeContext OpenPatternWellSorted)
open EquationSemantics (BinderScope SortedBindings)

variable {small large : LanguageDef.Source}

theorem scoped_of_terms_subset (terms : small.terms ⊆ large.terms) {metaContext : MetaContext}
    {bound : List TypeExpr} {p : Pattern} {ty : TypeExpr} (typed : ScopedHasType small metaContext bound p ty) :
    ScopedHasType large metaContext bound p ty := by
  apply ScopedHasType.rec
    (motive_1 := fun b p t _ => ScopedHasType large metaContext b p t)
    (motive_2 := fun b xs ps _ => ScopedArgumentsHaveTypes large metaContext b xs ps)
    (motive_3 := fun b xs t _ => ScopedElementsHaveType large metaContext b xs t)
    (t := typed)
  · intros; apply ScopedHasType.bvar; assumption
  · intros; apply ScopedHasType.fvar; assumption
  · intros; apply ScopedHasType.constructor (terms ‹_›) <;> assumption
  · intros; apply ScopedHasType.lambda; assumption
  · intros; apply ScopedHasType.multiLambda; assumption
  · intros; apply ScopedHasType.subst <;> assumption
  · intros; apply ScopedHasType.collection <;> assumption
  · intros; apply ScopedHasType.collectionConstructor (terms ‹_›) <;> assumption
  · intros; exact .nil
  · intros; apply ScopedArgumentsHaveTypes.cons <;> assumption
  · intros; exact .nil _ _
  · intros; apply ScopedElementsHaveType.cons <;> assumption

theorem ruleTyping_of_terms_subset (terms : small.terms ⊆ large.terms)
    {r : RewriteRule} {scope : BinderScope} {type : TypeExpr} (h : RuleTyping small r scope type) :
    RuleTyping large r scope type :=
  ⟨scoped_of_terms_subset terms h.left, scoped_of_terms_subset terms h.right, h.canonical⟩

theorem openSorted_of_terms_subset (terms : small.terms ⊆ large.terms)
    {free : FreeTypeContext} {bound : List TypeExpr} {ty : TypeExpr} {term : Pattern}
    (h : OpenPatternWellSorted small free bound ty term) : OpenPatternWellSorted large free bound ty term :=
  ⟨h.1.of_terms_subset terms, h.2⟩

theorem sortedAt_of_inclusion (terms : small.terms ⊆ large.terms) (rules : small.rewrites ⊆ large.rewrites)
    {env : RelationEnv} {free : FreeTypeContext} {fuel : Nat} {bound : List TypeExpr} {type : TypeExpr}
    {s t : Pattern} (step : SortedStepAt (engineBasePremises env) small free fuel bound type s t) :
    SortedStepAt (engineBasePremises env) large free fuel bound type s t := by
  apply SortedStepAt.rec
    (motive_1 := fun f bs p out _ => SortedPremiseAt (engineBasePremises env) large free f bs p out)
    (motive_2 := fun f bs x p xs _ => SortedForAllAt (engineBasePremises env) large free f bs x p xs)
    (motive_3 := fun f bs ps out _ => SortedPremisesAt (engineBasePremises env) large free f bs ps out)
    (motive_4 := fun f b σ x y _ => SortedStepAt (engineBasePremises env) large free f b σ x y)
    (t := step)
  · intros; apply SortedPremiseAt.freshness; assumption
  · intros; apply SortedPremiseAt.relationQuery; assumption
  · intros; apply SortedPremiseAt.forAll <;> assumption
  · intros; apply SortedPremiseAt.congruence <;> assumption
  · intros
    apply SortedPremiseAt.scopedRoot
    · assumption
    · exact openSorted_of_terms_subset terms (by assumption)
    · assumption
    · assumption
    · assumption
  · intros; exact .nil
  · intros; apply SortedForAllAt.cons <;> assumption
  · intros; exact .nil _
  · intros; apply SortedPremisesAt.cons <;> assumption
  · intro f b σ x y r scope initial final member matched passed typed values closed result passed'
    exact .rule (rules member) matched passed' (ruleTyping_of_terms_subset terms typed)
      (fun name ty present => openSorted_of_terms_subset terms (values name ty present)) closed result

theorem sortedStep_of_inclusion (terms : small.terms ⊆ large.terms) (rules : small.rewrites ⊆ large.rewrites)
    {env : RelationEnv} {free : FreeTypeContext} {bound : List TypeExpr} {type : TypeExpr} {s t : Pattern}
    (step : SortedStep (engineBasePremises env) small free bound type s t) :
    SortedStep (engineBasePremises env) large free bound type s t := by
  obtain ⟨fuel,one⟩ := step
  exact ⟨fuel,sortedAt_of_inclusion terms rules one⟩

end Mettapedia.GSLT.LanguageDef.SortedRewriting
