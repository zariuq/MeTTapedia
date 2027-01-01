module

public import Mettapedia.GSLT.Compilation.EtaBindingModuleEntry
public meta import Mettapedia.GSLT.Compilation.EtaBindingModuleEntry
public import Mettapedia.GSLT.Compilation.EvaluationBindingEtaCompatibilityControls
import all Mettapedia.GSLT.Compilation.EvaluationBindingEtaCompatibilityControls
import all Mettapedia.GSLT.Compilation.EvaluationBindingEtaControls

/-! # Conservative recovery on an authored entry and its emitted machine

The raw AddsBinder rule carries its original output address. The compatible
entry admits the actual module selected by the caller and the actual emitted
machine module independently. Both installed programs exercise the moved
outer reference. A rival restricted dependency declaration stays rejected.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EtaBindingModuleEntry.Controls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open LanguageDef.ModuleSource
open EvaluationMachineLowering
open EvaluationMachineLowering.BindingSource.EtaControls
open private exchangeMachine shortRule from Mettapedia.GSLT.Compilation.EvaluationBindingEtaControls
open private supportedRaw from Mettapedia.GSLT.Compilation.EvaluationBindingEtaCompatibilityControls

private def publicModule (name : String) (l : LanguageDef.Source) : Module :=
  EvaluationMachineLowering.BlockProvenance.program name "Scope" l.types l.terms l.rewrites

private def diagnosis {α : Type} : Except Error α → Option String
  | .error e => some (reprStr e)
  | .ok _ => none

/-- The current source printer forgets the explicit occurrence declaration.
Two operationally different dependency policies can therefore have the
same text, as witnessed below on a binder-dependent body. -/
theorem same_printed_row (r : RewriteRule) (d : RuleBindingSpec) :
    Printer.rewrite {r with bindings := some d} = Printer.rewrite {r with bindings := none} := rfl

private def controls : Option (List Bool) := do
  let m ← exchangeMachine.toOption
  let exchange ← m.language.rewrites.head?
  let good := {m.language with «rewrites» := [supportedRaw,exchange]}
  let bad := {m.language with «rewrites» := [shortRule,exchange]}
  let src := publicModule "Good" good
  let conflict := publicModule "Conflict" bad
  let original := ModuleProgram.read [] src
  let admitted ← (EtaBindingModuleEntry.read [] src).toOption
  let guest ← (DerivedEvaluator.install admitted (.base "Proc") []).toOption
  let nu := fun x => Pattern.apply "Nu" [.lambda none x]
  let send := fun i => Pattern.apply "Out" [.bvar i,.bvar i]
  let initial := Pattern.apply "Start" [nu (send 0)]
  let correct := Pattern.apply "Result" [nu (nu (send 1))]
  let captured := Pattern.apply "Result" [nu (nu (send 0))]
  let guestMove := fun goal => guest.target.askMove Engine.RelationEnv.empty [] initial goal 85
  let code ← (emitFor good m.spec false).toOption
  let failedMachine := ModuleProgram.read [] code.module_
  let prepared ← (EtaBindingModuleEntry.read [] code.module_).toOption
  let executable ← (DerivedEvaluator.install prepared (.base code.sort) []).toOption
  let run := fun goal => executable.target.reach Engine.RelationEnv.empty []
    (load code.layout "Proc" initial) (value code.layout "Proc" goal) 95 8
  let badCode ← (emitFor bad m.spec false).toOption
  let unchanged := fun src => (diagnosis (ModuleProgram.read [] src)).isSome &&
    diagnosis (EtaBindingModuleEntry.read [] src) == diagnosis (ModuleProgram.read [] src)
  let wrongType := {supportedRaw with typeContext := [("p",.base "Name")]}
  let sortError := publicModule "WrongSort" {good with «rewrites» := [wrongType]}
  let sortFault := match ModuleProgram.read [] sortError with | .error (.ruleSort ..) => true | _ => false
  let d ← shortRule.bindings
  let restricted ← EtaOccurrenceAddresses.relocateSpec? bad shortRule d
  let long := CoreReduction.etaLongRule bad shortRule
  let restrictedSource := publicModule "Explicit" {bad with «rewrites» := [{long with bindings := some restricted}]}
  let implicitSource := publicModule "Explicit" {bad with «rewrites» := [{long with bindings := none}]}
  let prior ← (ModuleProgram.read [] restrictedSource).toOption
  let explicit ← (EtaBindingModuleEntry.read [] restrictedSource).toOption
  let implicit ← (EtaBindingModuleEntry.read [] implicitSource).toOption
  let steps := fun (e : ModuleProgram.Entry) => ReferenceStep.stepsAt Engine.RelationEnv.empty e.language.eraseBinderMetadata 1 initial
  let originalExchange ← (ModuleProgram.read [] DeclaredRewriteRuleControls.PermutingRule.module).toOption
  let unchangedExchange ← (EtaBindingModuleEntry.read [] DeclaredRewriteRuleControls.PermutingRule.module).toOption
  return [original.toOption.isNone,failedMachine.toOption.isNone,admitted.language.name != prepared.language.name,
    guestMove correct == .yes,guestMove captured == .no,run correct == .yes,run captured == .no,
    unchanged conflict,unchanged badCode.module_,unchanged {src with entry := none},
    unchanged {src with entry := some (["Missing"],[])},originalExchange.language == unchangedExchange.language,
    sortFault,unchanged sortError,explicit.language == prior.language,(steps explicit).isEmpty,!(steps implicit).isEmpty,
    Printer.print restrictedSource == Printer.print implicitSource]

#guard controls == some (List.replicate 18 true)

end Mettapedia.GSLT.Compilation.EtaBindingModuleEntry.Controls
