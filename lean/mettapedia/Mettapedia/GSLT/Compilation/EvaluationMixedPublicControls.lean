module

public import Mettapedia.GSLT.Compilation.EvaluationMixedPublicExecution
public import Mettapedia.GSLT.Compilation.EvaluationMixedForwardControls
public meta import Mettapedia.GSLT.Compilation.EvaluationMixedForwardControls
-- decide_cbv of the PLeaTTa S-expression reader and Except comparison reach these upstream bodies (same set as EvaluationCaptureAdmission)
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

/-! # Public term-query ports on the authored exchange and its declared core

The core module has the same theory and constructors as the source, with
its declared occurrence arguments retained as data. The ordinary term API
is exercised on both readings.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Spec deriveModule derive_iff deriveModule_iff read_iff)
open DeclaredRewriteRuleControls (start swapped captured)
open LanguageDef.ModuleSource
open scoped LanguageDef.ModuleSource.ComputedViews
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (guest strategy guest_read)

protected abbrev original := DeclaredRewriteRuleControls.PermutingRule.module
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (original)
protected def text := "(evaluation (values \"Result\" \"Nu\"))"
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (text)

/-- Re-embed the canonical, source-certified exchange in its original
module and theory. The rules carry the original binding declarations. -/
def coreModule : Module :=
  {original with theories := [⟨"Scope",[],.extend none
    [.types guest.types,.terms guest.terms,.equations guest.equations,.rewrites guest.rewrites]⟩]}

private def coreRows : LanguageDef.Source := module_language_view% ((withEntry [] coreModule CheckedViews.rows).toOption)

set_option maxHeartbeats 1500000 in
private theorem core_rows : (withEntry [] coreModule CheckedViews.rows).toOption = some coreRows := by decide_cbv

set_option maxHeartbeats 1500000 in
private theorem core_infer : CheckedViews.readOutput coreRows = some (guest,[]) := by decide_cbv

/-- This actual module AST elaborates to the canonical original exchange.
The equality is checked on the complete authored signature and all rules. -/
theorem core_read :
    (elaborate [] coreModule).toOption =
      DeclaredRewriteRuleControls.PermutingRule.language.toOption.map LanguageDef.Source.eraseBinderMetadata :=
  ((CheckedViews.of_rows core_rows core_infer).1).trans guest_read.symm

theorem core_checked : authoredForwardCheck [] coreModule text = true := by
  obtain ⟨m,provenance,derived,checked⟩ := MixedForwardControls.certified_guest
  have loaded : elaborate [] coreModule .nominal = .ok m.language := by
    have read := core_read.trans provenance
    cases h : elaborate [] coreModule .nominal with
    | error err => rw [h] at read; contradiction
    | ok l => rw [h] at read; exact congrArg Except.ok (Option.some.inj read)
  obtain ⟨_,spec⟩ := (derive_iff ..).mp derived
  have written : Control.AuthoredEvaluation.Written text m.spec := by
    rw [spec,←read_iff]; decide_cbv
  exact (authoredForwardCheck_iff ..).mpr ⟨m,(deriveModule_iff ..).mpr ⟨loaded,written⟩,checked⟩

/-- The selected ordinary term boundary is used to load the object. The
alternative terminal value changes exactly the order of the two indices. -/
protected def query (src : Module) : Option (List PrefixVerdicts.Verdict) := do
  let out ← (DerivedEvaluator.compile [] src text []).toOption
  match h : out.boundary with
  | .term =>
    let begin_ := out.load (termInput h "Proc" start)
    let ask := fun t => out.target.reach Engine.RelationEnv.empty [] begin_ (value out.code.layout "Proc" t) 80 7
    return [ask swapped,ask captured]
  | .dispatch _ => none
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls (query)

def observation := (query original,query coreModule)

/-- Compare the complete canonical evaluator presentation and the ports of
both public outputs, including every declared relation signature. -/
def entryComparison : Option (List Bool) := do
  let a ← (DerivedEvaluator.compile [] original text []).toOption
  let b ← (DerivedEvaluator.compile [] coreModule text []).toOption
  return [a.entry.language.eraseBinderMetadata == b.entry.language.eraseBinderMetadata,
    a.entry.signatures == b.entry.signatures,a.code.layout.eval "Proc" == b.code.layout.eval "Proc",
    a.code.layout.halt "Proc" == b.code.layout.halt "Proc",a.code.layout.done_ "Proc" == b.code.layout.done_ "Proc",
    a.installed.backend == .forwardDeclarations,b.installed.backend == .forwardDeclarations]

#guard entryComparison == some [true,true,true,true,true,true,true]
#guard observation == (some [.yes,.no],some [.yes,.no])

#print axioms core_read
#print axioms core_checked
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedPublicControls
