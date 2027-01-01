module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedSingleRaw
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedCoverage

/-! # Source coverage and raw output at a selected public module row -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax ScopedRuleMatching
open LanguageDef.BindingSyntax
open ScopedElaboration.TargetReification

/-- The selected source declaration supplies a public program. At every
canonical closed source object its entire raw output list is precisely
the program's observed output. Neither successful generation nor an
assignment is a hypothesis. -/
theorem module_raw_word {lib : ModuleProgram.Library} {src : LanguageDef.ModuleSource.Module}
    {policy : LanguageDef.ModuleSource.ApplicationPolicy} {e : ModuleProgram.Entry}
    (read : ModuleProgram.read lib src policy = .ok e) (j : Fin (effective e.language).rewrites.length) (ty : TypeExpr)
    (covered : CoveredAt (effective e.language) j ty) {r : RewriteRule} {q : EvaluationScopedSource.Shape}
    (ordinal : e.language.eraseBinderMetadata.rewrites[j.val]? = some r)
    (syntax_ : EvaluationScopedSource.Describes e.language.eraseBinderMetadata r q) :
    ∃ c : Program (effective e.language) j ty, fromModule lib src j.val ty policy = .ok ⟨e,some ⟨j,c⟩⟩ ∧
      ∀ subject : Term (signatureOf (effective e.language)) [] ty, CanonicalObject subject →
        (matchRuleAt r c.input.spec 0 (erase subject)).filterMap (reduct? r c.input.spec 0) = (c.run? (erase subject)).toList := by
  obtain ⟨spec,attached,_⟩ := syntax_.2.2
  have slot : (effective e.language).rewrites[j.val]? = some r := by
    change (e.language.eraseBinderMetadata.rewrites.map (EvaluationImplicitCapture.select e.language.eraseBinderMetadata))[j.val]? = some r
    simp [ordinal,EvaluationImplicitCapture.select,attached]
  have selected : (effective e.language).rewrites.get j = r := Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans slot)
  have describes : EvaluationScopedSource.Describes (effective e.language) ((effective e.language).rewrites.get j) q := by
    rw [selected]; exact syntax_
  obtain ⟨c,built⟩ := (prepared_iff ..).mpr covered
  have derived : derive? (effective e.language) j ty = some c := by rw [derive?,built]; rfl
  refine ⟨c,?_,?_⟩
  · have row : row? (effective e.language) j.val ty = some ⟨j,c⟩ := by
      unfold row?
      rw [dite_eq_left j.isLt]
      exact congrArg (Option.map (fun x : Program (effective e.language) j ty => (⟨j,x⟩ : Selected (effective e.language) ty))) derived
    simp [fromModule,read,row,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · intro subject canon
    have allowed := (reifyTarget?_canonical_iff (effective e.language) ((effective e.language).rewrites.get j) c.input.spec [] (erase subject) ty).mpr
      ⟨subject,canon,rfl⟩
    have canonicalRight : ((effective e.language).rewrites.get j).right.hasCanonicalBinderMetadata = true := by
      rw [selected]
      exact (LanguageDef.Source.rule_canonical (List.mem_of_getElem? ordinal)).2.1
    exact selected ▸ c.single_raw_word_canonical derived
      ((EvaluationScopedSource.extract_iff ..).mpr describes) _ allowed canonicalRight

#print axioms module_raw_word
end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
