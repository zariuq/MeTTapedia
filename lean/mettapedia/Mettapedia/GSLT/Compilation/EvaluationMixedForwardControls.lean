module

public import Mettapedia.GSLT.Compilation.EvaluationMixedForwardExecution
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews
public import Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls
public meta import Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls
public meta import Mettapedia.GSLT.Compilation.EvaluationMixedForwardBackend

/-! # The finite source gate and the directional exchange observation -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (derive deriveModule Spec Machine issues issues_iff derive_of_class)
open DeclaredRewriteRuleControls (start swapped captured)
open LanguageDef.ModuleSource
open scoped LanguageDef.ModuleSource.ComputedViews

protected abbrev exchange := DeclaredRewriteRuleControls.PermutingRule.module
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (exchange)
protected def raw : LanguageDef.Source := module_language_view% ((withEntry [] exchange CheckedViews.rows).toOption)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (raw)
protected def named : LanguageDef.Source := module_language_view% ((CheckedViews.readOutput raw).map Prod.fst)
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (named)
protected def guest : LanguageDef.Source := named.eraseBinderMetadata
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (guest)
protected def strategy : Spec := ⟨["Result","Nu"],[]⟩
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (strategy)

set_option maxHeartbeats 1600000 in
protected theorem raw_read : (withEntry [] exchange CheckedViews.rows).toOption = some raw := by decide_cbv
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (raw_read)

set_option maxHeartbeats 1600000 in
protected theorem named_read : CheckedViews.readOutput raw = some (named,[]) := by decide_cbv
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (named_read)

protected theorem guest_read :
    DeclaredRewriteRuleControls.PermutingRule.language.toOption.map LanguageDef.Source.eraseBinderMetadata = some guest := by
  have eq : DeclaredRewriteRuleControls.PermutingRule.language.toOption = some named :=
    (CheckedViews.of_rows raw_read named_read).1
  rw [eq]; rfl
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (guest_read)

set_option maxHeartbeats 950000 in
protected theorem source_gate : mixedForwardCheck guest strategy = true := by decide_cbv
open Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls (source_gate)

/-- Kernel-certified membership of the authored exchange after display
erasure. The stored occurrence permutation survives that erasure. -/
theorem certified_guest : ∃ m : Machine,
    DeclaredRewriteRuleControls.PermutingRule.language.toOption.map LanguageDef.Source.eraseBinderMetadata = some m.language ∧
    derive guest strategy = .ok m ∧ mixedForwardCheck m.language m.spec = true := by
  have quiet := (mixedSourceCheck_iff ..).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp source_gate).1).1
  let m : Machine := ⟨guest,strategy,by
    constructor
    · decide_cbv
    · apply (issues_iff ..).mp; decide_cbv
    · decide_cbv
    · intro r hr p hp
      rw [quiet.quiet r hr] at hp
      cases hp⟩
  exact ⟨m,guest_read,derive_of_class m.admitted,source_gate⟩

/-- Run the checked branch on the canonical authored exchange. The named
surface and the capture-only mutation are separately submitted to the same
source gate. The observer distinguishes the two binder orders. -/
def observations : Option (List Bool × List PrefixVerdicts.Verdict) := do
  let src := DeclaredRewriteRuleControls.PermutingRule.module
  let strategy := "(evaluation (values \"Result\" \"Nu\"))"
  let named ← (deriveModule [] src strategy).toOption
  let m ← (derive named.language.eraseBinderMetadata named.spec).toOption
  let code ← (emit m).toOption
  let entry ← (ModuleProgram.read [] code.module_).toOption
  let installed ← (DerivedEvaluator.install entry (.base code.sort) []).toOption
  let captureOnly := {m.language with «rewrites» := m.language.rewrites.map fun r => {r with bindings := none}}
  let raw ← (DerivedEvaluator.compile [] src strategy []).toOption
  let selected := match installed.backend with | .forwardDeclarations => true | _ => false
  let n := code.layout
  let states := [load n "Proc" start,value n "Proc" swapped,value n "Proc" captured]
  let ask := fun term => installed.target.reach Engine.RelationEnv.empty [] (load n "Proc" start) (value n "Proc" term) 80 7
  let sorted := states.all (LanguageDef.WellSorted.checkOpenPatternWellSorted entry.language.eraseBinderMetadata
    LanguageDef.WellSorted.FreeTypeContext.empty [] (.base n.state))
  return ([mixedForwardCheck named.language named.spec,mixedForwardCheck m.language m.spec,
      mixedForwardCheck captureOnly m.spec,selected,sorted,raw.target.reach Engine.RelationEnv.empty [] (load raw.code.layout "Proc" start) (value raw.code.layout "Proc" swapped) 80 7 == .yes],
    [ask swapped,ask captured])

#guard observations == some ([false,true,false,true,true,true],[.yes,.no])

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.MixedForwardControls
