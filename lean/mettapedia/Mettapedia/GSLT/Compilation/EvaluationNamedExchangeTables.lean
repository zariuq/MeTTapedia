module

public import Mettapedia.GSLT.Compilation.EvaluationMixedPublicControls
-- Kernel evaluation in this file needs these upstream bodies (found by the hidden-body walk).
import all Init.Data.ByteArray.Lex
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.String
import all Init.Data.String.TakeDrop
-- decide_cbv of the row tables also reaches Nat.repr, string append and slice prefix tests
import all Init.Data.Repr
import all Init.Data.String.Bootstrap
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Slice

/-! # The complete canonical evaluator table for the two exchange readings

Only seven instructions are generated for this example. Their agreement
can be checked one instruction at a time, before the Transform lowerer
constructs any clauses.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open Control.AuthoredEvaluation (Spec)
open LanguageDef.ModuleSource
open SourceInventory
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (named guest strategy)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (has_root)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource (parameter_of_constructor)

private def image (l : LanguageDef.Source) (r : RewriteRule) :=
  (readInstruction? l strategy r).map RewriteRule.eraseBinderMetadata
private def images (l : LanguageDef.Source) := (rows l strategy false).map (image l)

private theorem projected {α β γ : Type} (f : α → Option β) (g : β → γ) (xs : List α) :
    (xs.mapM f).map (List.map g) = (xs.map (fun x => (f x).map g)).mapM id := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.mapM_cons,id_eq,←ih]
    cases f a <;> cases xs.mapM f <;> rfl

private def signature (l : LanguageDef.Source) := withRows (rowPresentation l strategy) [] []
private def expected (l : LanguageDef.Source) : Option (LanguageDef.Source × List LogicRelationDecl) :=
  ((images l).mapM id).map fun rs => (withRows (signature l) [] rs,[])

protected def staticOK (l : LanguageDef.Source) :=
  l.validate.isEmpty && l.isEquationFree && (BinderArity.first? l).isNone &&
    l.terms.all constructorCheck && l.rewrites.all (fun r => r.premises.isEmpty && hasRoot l r)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (staticOK)

protected theorem named_ok : staticOK named = true := by decide_cbv
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (named_ok)
protected theorem guest_ok : staticOK guest = true := by decide_cbv
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (guest_ok)

protected theorem conditions {l : LanguageDef.Source} (ok : staticOK l = true) :
    l.validate = [] ∧ l.equations = [] ∧ BinderArity.first? l = none ∧
    (∀ g ∈ l.terms, ∀ p ∈ g.params, BindingParameter p) ∧
    (∀ r ∈ l.rewrites, r.premises = []) ∧ BaseSlotsFor l strategy ∧ LocatedRootsFor l := by
  simp only [staticOK,Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨valid,free⟩,arity⟩,cs⟩,rs⟩ := ok
  refine ⟨valid,LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree free,arity,
    fun g mem => parameter_of_constructor ((constructorCheck_iff g).mp (cs g mem)),
    fun r mem => (rs r mem).1,?_,fun r mem => (has_root l r).mp (rs r mem).2⟩
  intro g _ i requested
  change i ∈ ([] : List Nat) at requested
  cases requested
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (conditions)

private theorem table {l : LanguageDef.Source} (ok : staticOK l = true)
    (resolved : SourceInventory.ResolvedSource.check l = true) {c : Code} (em : emitFor l strategy false = .ok c) :
    (ModuleProgram.read [] c.module_).toOption.map (fun e => (e.language.eraseBinderMetadata,e.signatures)) = expected l := by
  obtain ⟨valid,empty,arity,params,quiet,base,located⟩ := conditions ok
  obtain ⟨c',em',seen⟩ := rows_of_source valid empty quiet arity params base located
    ((SourceInventory.ResolvedSource.check_iff _).mp resolved)
  obtain rfl := Except.ok.inj (em'.symm.trans em)
  let erase := fun (pair : LanguageDef.Source × List LogicRelationDecl) => (pair.1.eraseBinderMetadata,pair.2)
  have both := congrArg (Option.map erase) seen
  have move := projected (readInstruction? l strategy) RewriteRule.eraseBinderMetadata (rows l strategy false)
  unfold expected images image
  rw [←move]
  simpa only [Option.map_map,Function.comp_def,erase,LanguageDef.Source.eraseBinderMetadata,withRows,signature,List.map_nil] using both

private theorem length_named : (images named).length = 7 := by simpa only [images,List.length_map] using (show (rows named strategy false).length = 7 by decide_cbv)
private theorem length_guest : (images guest).length = 7 := by simpa only [images,List.length_map] using (show (rows guest strategy false).length = 7 by decide_cbv)

set_option maxHeartbeats 1300000 in
private theorem images_at (i : Fin 7) : (images named)[i.val]? = (images guest)[i.val]? := by
  fin_cases i <;> decide_cbv

private theorem images_agree : images named = images guest := by
  apply List.ext_getElem?
  intro i
  by_cases lo : i < 7
  · exact images_at ⟨i,lo⟩
  · rw [List.getElem?_eq_none (length_named ▸ Nat.le_of_not_gt lo),List.getElem?_eq_none (length_guest ▸ Nat.le_of_not_gt lo)]

private theorem signatures_agree : signature named = signature guest := by decide_cbv

/-- This covers the actual module reader, including refusal and the full
ordered equation/rewrite tables with declarations and relation signatures. -/
theorem named_read_equals_core {a b : Code} (first : emitFor named strategy false = .ok a)
    (second : emitFor guest strategy false = .ok b) :
    (ModuleProgram.read [] a.module_).toOption.map (fun e => (e.language.eraseBinderMetadata,e.signatures)) =
      (ModuleProgram.read [] b.module_).toOption.map (fun e => (e.language.eraseBinderMetadata,e.signatures)) := by
  rw [table named_ok (by decide_cbv) first,table guest_ok (by decide_cbv) second]
  simp only [expected,images_agree,signatures_agree]

#print axioms named_read_equals_core
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls
