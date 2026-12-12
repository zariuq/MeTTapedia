module

public import Mettapedia.GSLT.Compilation.EvaluationBindingReaderAdmission
public import Mettapedia.GSLT.Compilation.EvaluationControlRowTyping
public import Mettapedia.GSLT.LanguageDef.SortedStepInclusion
import all Mettapedia.GSLT.Compilation.EvaluationBindingSourceReader
import all Mettapedia.GSLT.Compilation.EvaluationFirstOrderInventory
import all Mettapedia.GSLT.Compilation.EvaluationFormationSignature
import all Mettapedia.GSLT.Compilation.EvaluationSourceContractions

/-! # Sort inference for ordinary control instructions in a mixed grammar

A constructor's frame rows use its own ordinary operand parameters. Other
source constructors may bind variables. Checking the static signature with
its rule table empty avoids assuming success of the very rows being inferred.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Spec Machine)
open SourceInventory
open LanguageDef.ModuleSource
open LanguageDef.WellSorted
open LanguageDef.SortedRewriting (ruleTyping_of_terms_subset)
open LanguageDef.SchemaSortInference
open private complete_names from Mettapedia.GSLT.Compilation.EvaluationFormationSignature
open private extended from Mettapedia.GSLT.Compilation.EvaluationBindingSourceReader
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory (ordinary_controls)
open private control_head from Mettapedia.GSLT.Compilation.EvaluationSourceContractions

protected theorem static_valid {l : LanguageDef} (s : Spec) (valid : l.validate = []) :
    (withRows (rowPresentation l s) [] []).validate = [] :=
  LanguageDef.validate_eq_nil_of_rows _ (complete_names (writtenPresentation l s) (DeclarationKeys.distinct_type_headers l valid))
    (DeclarationKeys.distinct_term_headers l s valid) List.nodup_nil List.nodup_nil
    (fun _ mem => valid_constructor valid mem) (fun _ mem => nomatch mem) (fun _ mem => nomatch mem)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (static_valid)

private theorem choice {l : LanguageDef} (s : Spec) (params : ∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p) :
    CollectionChoiceDeterministic (withRows (rowPresentation l s) [] []) := by
  intro g h n _ kind ty _ mem _ shape
  have good := extended s params g mem
  cases mode : g.collectionRepresentation with
  | wrapped => simp [GrammarRule.bareParams,mode] at shape
  | bare =>
    simp only [GrammarRule.bareParams,mode] at shape
    exact (good (.simple n (.collection kind ty)) (shape ▸ List.mem_cons_self)).elim

theorem infer_local_control {m : Machine} {code : Code} (em : emit m = .ok code)
    (params : ∀ g ∈ m.language.terms, ∀ p ∈ g.params, BindingParameter p)
    {g : GrammarRule} (source : g ∈ m.language.terms) (simple : ∀ p ∈ g.params, ∃ name sort, p = .simple name (.base sort))
    {r : RewriteRule} (member : r ∈ controlRules (layout m.language) m.spec g (slots m.spec g)) :
    let sig := rowPresentation m.language m.spec
    inferRuleTypeContext sig [] r = .ok (positionContext sig (.base (layout m.language).state) r) := by
  let sig := rowPresentation m.language m.spec
  let leanGrammar := withRows sig [] []
  obtain ⟨_,_,_,ctx,keeps,typed⟩ := control_witness_at em source simple member
  have typing := ruleTyping_of_terms_subset (small := sig) (large := leanGrammar) (fun _ mem => mem) typed
  have syntax_ := ordinary_controls _ _ _ _ member
  have rooted : ∃ h args, r.left = .apply h args := by
    obtain ⟨_,args,left | left⟩ := control_head _ _ _ _ member <;> exact ⟨_,args,left⟩
  have result := infer_positions_of_choice (choice m.spec params) (static_valid m.spec m.admitted.valid)
    syntax_.2.1 syntax_.2.2.1 syntax_.2.2.2 rooted typing keeps
  simpa only [leanGrammar,positionContext,inferRuleTypeContext_withRows,pairOccurrences_withRows] using result

theorem ordinary_binding_read (sig : LanguageDef) (r : RewriteRule) (plain : r.bindings = none)
    (quiet : r.premises = []) (lhs : Match.binderFree r.left = true)
    (rhs : Match.binderFree r.right = true) (ctx : List (String × TypeExpr)) :
    let q := {r with typeContext := ctx}
    CheckedBindingRead.rewrite [] sig q = .ok q := by
  let q := {r with typeContext := ctx}
  have fixed : q.eraseBinderMetadata = q := by
    simp [q,RewriteRule.eraseBinderMetadata,quiet,Pattern.eraseBinderMetadata_of_binderFree lhs,
      Pattern.eraseBinderMetadata_of_binderFree rhs]
  have no : q.bindings = none := plain
  have lf : Match.binderFree q.left = true := lhs
  have rf : Match.binderFree q.right = true := rhs
  have ps : q.premises = [] := quiet
  have already : CheckedBindingRead.alreadySpecified q = true := by
    simp [CheckedBindingRead.alreadySpecified,fixed,no,lf,rf,ps]
  change CheckedBindingRead.rewrite [] sig q = .ok q
  simp only [CheckedBindingRead.rewrite,CheckedBindingRead.declaration,already,ite_true,no,
    CheckedBindingRead.valid,Option.all_none,bind,Except.bind,pure,Except.pure]
  rw [←no]

#print axioms infer_local_control
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource
