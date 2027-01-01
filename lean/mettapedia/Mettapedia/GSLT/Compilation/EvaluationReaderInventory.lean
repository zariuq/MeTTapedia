module

public import Mettapedia.GSLT.Compilation.EvaluationAdministrationInventory
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
public import Mettapedia.Data.List.ExceptMapM

/-! # What sort inference and binding installation preserve

The represented source can already state the binding reading on every row.
In that case a successful ordinary inference and installation changes only
rule type contexts. The order and all operational fields survive, including
the declaration itself. This result is independent of the installed evaluator.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
open Mettapedia.OSLF.MeTTaIL.Syntax
open LanguageDef.ModuleSource
open Administration (operationalRow)

private theorem canonical_context {r : RewriteRule} {ctx : List (String × TypeExpr)} (h : CheckedBindingRead.alreadySpecified r = true) :
    CheckedBindingRead.alreadySpecified {r with typeContext := ctx} = true := by
  obtain ⟨_,condition⟩ := Bool.and_eq_true_iff.mp h
  have eq := CheckedBindingRead.erase_eq_of_specified h
  have kept : ({r with typeContext := ctx} : RewriteRule).eraseBinderMetadata = {r with typeContext := ctx} :=
    congrArg (fun q : RewriteRule => {q with typeContext := ctx}) eq
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true kept,condition⟩

private theorem operationally_sorted {l : LanguageDef.Source} {sigs : List LogicRelationDecl} {r out : RewriteRule}
    (h : inferRuleSort l sigs r = .ok out) :
    ∃ ctx, out = {r with typeContext := ctx} := by
  unfold inferRuleSort at h
  split at h
  · exact ⟨_,(Except.ok.inj h).symm⟩
  · contradiction

private theorem sorted_row_spines {l : LanguageDef.Source} {sigs : List LogicRelationDecl} {rs outs : List RewriteRule}
    (source : rs.all CheckedBindingRead.alreadySpecified = true)
    (pair : List.Forall₂ (fun old new => inferRuleSort l sigs old = .ok new) rs outs) :
    outs.all CheckedBindingRead.alreadySpecified = true ∧ outs.map operationalRow = rs.map operationalRow := by
  induction pair with
  | nil => exact ⟨rfl,rfl⟩
  | cons h _ ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp source
    obtain ⟨ctx,rfl⟩ := operationally_sorted h
    obtain ⟨valid,equal⟩ := ih rest
    exact ⟨Bool.and_eq_true_iff.mpr ⟨canonical_context first,valid⟩,congrArg (List.cons _) equal⟩

private theorem installed_spines {kind : CheckedBindingRead.Kind} {sigs : List LogicRelationDecl} {grammar : LanguageDef.Source}
    {old new : List RewriteRule} (source : old.all CheckedBindingRead.alreadySpecified = true)
    (pair : List.Forall₂ (fun r s => ∃ d, CheckedBindingRead.Reads kind sigs grammar r d ∧ s = {r with bindings := d}) old new) :
    new.map (fun r => operationalRow r.eraseBinderMetadata) = old.map operationalRow := by
  induction pair with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp source
    obtain ⟨d,known,rfl⟩ := h
    have same := CheckedBindingRead.erase_eq_of_specified first
    cases known with
    | canonical => simp only [List.map_cons,same,ih rest]
    | named _ no _ _ _ _ => exact (no first).elim

/-- After normalization to represented source terms, sort inference and
binding installation retain every ordered operational row on this syntactic
class. The hypothesis on the binding reading is a source syntax test. -/
theorem inference_preserves_rows {l out : LanguageDef.Source} {sigs : List LogicRelationDecl}
    (known : l.rewrites.all CheckedBindingRead.alreadySpecified = true)
    (done_ : CheckedViews.inferOutput l = some (out,sigs)) :
    out.eraseBinderMetadata.rewrites.map operationalRow = l.rewrites.map operationalRow := by
  unfold CheckedViews.inferOutput at done_
  cases typed : inferSorts l with
  | error bad => rw [typed] at done_; contradiction
  | ok pair =>
    cases attached : CheckedBindingRead.install pair.2.1.relationDeclarations pair.1 with
    | error bad => rw [typed] at done_; simp [Except.toOption,attached] at done_
    | ok target =>
      rw [typed] at done_
      change (CheckedBindingRead.install _ pair.1).toOption.map _ = some _ at done_
      rw [attached] at done_
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done_)
      obtain ⟨ss,eqs,_,eqRows,ruleRows,_⟩ := inferSorts_spec typed
      have unchanged : eqs.rewrites = l.rewrites := by
        unfold inferEquationSorts at eqRows
        cases e : l.equations.mapM (inferEquationSort l ss) with
        | error reason => simp [e,bind,Except.bind] at eqRows
        | ok rows => simp only [e,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at eqRows; cases eqRows; rfl
      unfold inferRuleSorts at ruleRows
      cases r : eqs.rewrites.mapM (inferRuleSort eqs ss) with
      | error reason => simp [r,bind,Except.bind] at ruleRows
      | ok rs =>
        have kept := congrArg LanguageDef.Source.rewrites (show {eqs with «rewrites» := rs} = pair.1 by
          simpa only [r,bind,Except.bind,pure,Except.pure,Except.ok.injEq] using ruleRows)
        obtain ⟨fixed,mapped⟩ := sorted_row_spines (unchanged.symm ▸ known) (Mettapedia.Data.List.mapM_success_forall₂ _ _ _ r)
        have installed := installed_spines (kept ▸ fixed) (CheckedBindingRead.install_sound attached).rewrites
        simpa only [LanguageDef.Source.eraseBinderMetadata,List.map_map,Function.comp_def,←kept,mapped,unchanged] using installed

/-- The actual public reader therefore transports the represented source
inventory through both later passes. It suffices to check binding syntax at
the represented source, before any sort inference or target installation. -/
theorem module_reader_preserves {lib : ModuleProgram.Library} {src : Module} {policy : ApplicationPolicy}
    {represented : LanguageDef.Source} {entry : ModuleProgram.Entry}
    (staged : (withEntry lib src CheckedViews.rows policy).toOption = some represented)
    (resolved : ContextualApplications.language represented = .ok represented)
    (source : represented.rewrites.all CheckedBindingRead.alreadySpecified = true)
    (read : ModuleProgram.read lib src policy = .ok entry) :
    entry.language.eraseBinderMetadata.rewrites.map operationalRow = represented.rewrites.map operationalRow := by
  have pair : CheckedViews.views lib src policy = some (entry.language,entry.signatures) := by
    unfold CheckedViews.views
    rw [←ModuleProgram.read_total lib src policy,read]
    rfl
  rw [CheckedViews.stages lib src policy,staged,Option.bind_some,CheckedViews.ordinary resolved] at pair
  exact inference_preserves_rows source pair

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SourceInventory
