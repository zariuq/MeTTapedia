module

public import Mettapedia.GSLT.Compilation.DerivedEvaluator
public import Mettapedia.GSLT.Compilation.EvaluationAdministration
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Equality
public meta import Mettapedia.GSLT.Compilation.RecursiveGuestLowering
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
-- cbv/decide_cbv of the PLeaTTa S-expression reader and Except comparison reach these upstream bodies (same set as EvaluationCaptureAdmission)
import all Init.Data.Iterators.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Data.String.Bootstrap
import all Init.Data.String.Defs
import all Init.Data.String.FindPos
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.WFExtrinsicFix
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Iterate
import all Batteries.Data.Except

/-! # The tables read by the public evaluator for RecursiveSteps -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open scoped LanguageDef.ModuleSource.ComputedViews
section
open scoped LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/examples/evaluation/RecursiveSteps.module"
end

def strategy := "(evaluation (values \"Leaf\" \"Ok\"))"
def installed := DerivedEvaluator.compile [] RecursiveSteps.module strategy []
def written : LanguageDef.Source := module_language_view% RecursiveSteps.language.toOption
theorem guest_read : RecursiveSteps.language.toOption = some written := by decide +kernel

def guest := written.eraseBinderMetadata
open Mettapedia.GSLT.Compilation.DerivedEvaluator (bind_output)

open Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime (parseSExpr)
open Mettapedia.GSLT.Control.AuthoredEvaluation

protected def surface : Spec := ⟨["Leaf","Ok"],[]⟩
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (surface)

private theorem prepare_source : DerivedEvaluator.prepared [] RecursiveSteps.module strategy {} .nominal =
    .ok (.term,RecursiveSteps.module,strategy) := by
  have ast : parseSExpr strategy = .ok (.expr [.sym "evaluation",(Field.values ["Leaf","Ok"]).atom]) := by cbv
  simp [DerivedEvaluator.prepared,ast,bind,Except.bind,Except.mapError,pure,Except.pure]

protected def search : RecursiveSearch.Search := ⟨written,surface,by decide +kernel,
  (issues_iff ..).mp (by decide +kernel),by decide +kernel⟩
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (search)

private theorem search_source : RecursiveSearch.readModule [] RecursiveSteps.module strategy = .ok search := by
  apply (RecursiveSearch.read_iff ..).mpr
  refine ⟨?_,(read_iff ..).mp (by decide_cbv : read strategy = .ok surface)⟩
  change LanguageDef.ModuleSource.elaborate [] RecursiveSteps.module = .ok written
  have main := guest_read
  change (LanguageDef.ModuleSource.elaborate [] RecursiveSteps.module).toOption = some written at main
  cases h : LanguageDef.ModuleSource.elaborate [] RecursiveSteps.module with
  | error _ => rw [h] at main; contradiction
  | ok l => exact congrArg Except.ok (Option.some.inj (by simpa only [h,Except.toOption] using main))

open LanguageDef.ModuleSource (Module withEntry)

protected def generated : EvaluationMachineLowering.Code := (emit search).toOption.getD ⟨{stem := ""},"",RecursiveSteps.module⟩
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (generated)

private theorem emitted : emit search = .ok generated := by
  have success : (emit search).isOk = true := by decide_cbv
  unfold generated
  cases h : emit search with
  | error e => rw [h] at success; contradiction
  | ok c => rfl

protected def literal : Module := module_data_view% (generated.module_)
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (literal)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private theorem fields : generated.layout = {stem := "Cek"} ∧ generated.module_ = literal := by
  constructor <;> decide_cbv

protected def represented : LanguageDef.Source := module_language_view% ((withEntry [] literal LanguageDef.ModuleSource.CheckedViews.rows).toOption)
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (represented)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem represented_cert : (withEntry [] literal LanguageDef.ModuleSource.CheckedViews.rows).toOption = some represented := by decide_cbv

protected def inferred : LanguageDef.Source := module_language_view% ((LanguageDef.ModuleSource.CheckedViews.readOutput represented).map Prod.fst)
open Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls (inferred)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem inferred_cert : LanguageDef.ModuleSource.CheckedViews.readOutput represented = some (inferred,[]) := by decide_cbv

def target := inferred.eraseBinderMetadata

private theorem reading : (ModuleProgram.read [] literal).toOption.map ModuleProgram.Entry.language = some inferred := by
  have found := (LanguageDef.ModuleSource.CheckedViews.of_rows represented_cert inferred_cert).1
  unfold LanguageDef.ModuleSource.elaborate at found
  rw [← ModuleProgram.read_total] at found
  cases h : ModuleProgram.read [] literal <;> simpa only [h,Except.map,Except.toOption,Option.map] using found

private theorem generated_on_return {lib : ModuleProgram.Library} {m source : Module} {text decl : String}
    {boundary : DerivedEvaluator.Boundary} {supply : List String} {wanted : RecursiveSearch.Search}
    {artifact : EvaluationMachineLowering.Code} {out : DerivedEvaluator.Output}
    (preparation : DerivedEvaluator.prepared lib m text {} .nominal = .ok (boundary,source,decl))
    (reading_ : RecursiveSearch.readModule lib source decl .nominal = .ok wanted)
    (produce : emit wanted = .ok artifact) (returned : DerivedEvaluator.compile lib m text supply = .ok out) :
    out.code = artifact := by
  unfold DerivedEvaluator.compile at returned
  rw [preparation] at returned
  simp only [Except.bind,bind,reading_,Except.mapError,produce] at returned
  split at returned
  · contradiction
  · obtain ⟨_,_,last⟩ := bind_output.mp returned
    cases Except.ok.inj last
    rfl

/-- The selected source, emitted module, layout and installed reader are the public compiler's own. -/
theorem generated_table {out : DerivedEvaluator.Output} (returned : installed = .ok out) :
    out.code.layout = ({stem := "Cek"} : EvaluationMachineLowering.Layout) ∧ out.entry.language.eraseBinderMetadata = target := by
  have actual := generated_on_return prepare_source search_source emitted returned
  have readModule := out.read
  rw [actual,fields.2] at readModule
  have readLanguage := reading
  rw [readModule] at readLanguage
  have plain : out.entry.language = inferred := Option.some.inj readLanguage
  exact ⟨(congrArg EvaluationMachineLowering.Code.layout actual).trans fields.1,congrArg LanguageDef.Source.eraseBinderMetadata plain⟩

end Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Controls
