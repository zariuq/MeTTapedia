module

public import Mettapedia.GSLT.Compilation.EvaluationVariableContexts

/-! # Ordinary sorted terms as judgments for first-order rule schemata -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL
open Syntax
open GeneralFirstOrderProjection (FirstOrder)
open LanguageDef.WellSorted
open LanguageDef.SortedRewriting
open LanguageDef.EquationSemantics (BinderScope)

private theorem ordinary_scoped {l : LanguageDef.Source} {free : FreeTypeContext} {mc : MetaContext}
    (lookup : mc [] = free) {p : Pattern} (ordinary : FirstOrder p) :
    ∀ {t}, HasType l free [] p t → ScopedHasType l mc [] p t := by
  induction ordinary with
  | metavariable x =>
    intro t ht; cases ht with
    | fvar ok => exact .fvar (lookup ▸ ok)
  | constructor h xs forms ih =>
    intro t ht
    cases ht with
    | constructor mem no args =>
      apply ScopedHasType.constructor mem no
      have liftArgs : ∀ {q : List Pattern} {ps : List TermParam}, ArgumentsHaveTypes l free [] q ps →
          (∀ x ∈ q, ∀ {ty}, HasType l free [] x ty → ScopedHasType l mc [] x ty) → ScopedArgumentsHaveTypes l mc [] q ps := by
        intro q
        induction q with
        | nil =>
          intro ps proof _; cases proof; exact .nil
        | cons p tail rec_ =>
          intro ps proof child
          cases proof with
          | cons repr atTy part more =>
            exact .cons repr atTy (child _ List.mem_cons_self part) (rec_ more (fun y inside => child y (List.mem_cons_of_mem _ inside)))
      exact liftArgs args ih

private theorem canonical_ordinary {p : Pattern} (ordinary : FirstOrder p) : p.hasCanonicalBinderMetadata = true := by
  induction ordinary with
  | metavariable x => rfl
  | constructor h xs _ children => exact (Pattern.hasCanonicalBinderMetadataList_eq_true_iff xs).mpr children

/-- At first-order positions, typing metavariables by the ordinary free
context fully justifies both sides of the binder-aware rule typing. -/
theorem ruleTyping_of_ordinary {l : LanguageDef.Source} {r : RewriteRule} {ctx : List (String × TypeExpr)} {ty : TypeExpr}
    (quiet : r.premises = []) (left : FirstOrder r.left) (right : FirstOrder r.right)
    (a : HasType l (FreeTypeContext.ofList ctx) [] r.left ty) (b : HasType l (FreeTypeContext.ofList ctx) [] r.right ty) :
    RuleTyping l {r with typeContext := ctx} BinderScope.empty ty := by
  have fixed : instanceContext {r with typeContext := ctx} = ctx := by simp [instanceContext,premiseContext,bodyLocalNames,quiet]
  refine ⟨ordinary_scoped ?_ left a,ordinary_scoped ?_ right b,canonical_ordinary right⟩
  · rw [fixed]; rfl
  · rw [fixed]
    funext x
    cases depth : Match.captureDepth x 0 r.left with
    | none => simp [ruleUseContext,scopedUse,depth]
    | some k =>
      obtain rfl := Match.captureDepth_of_binderFree x 0 r.left left.binderFree k depth
      simp [ruleUseContext,scopedUse,depth]

#print axioms ruleTyping_of_ordinary
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
