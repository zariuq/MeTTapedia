module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaBindingCompatibility
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.EtaBindingCompatibility
public import Mettapedia.GSLT.Compilation.EvaluationBindingEtaControls
public meta import Mettapedia.GSLT.Compilation.EvaluationBindingEtaControls
import all Mettapedia.GSLT.Compilation.EvaluationBindingEtaControls

/-! # Accepted old declarations, a recoverable address, and rival readings

The positive case moves a previously scoped dependency under an additional
anonymous binder. The original source’s named binder still determines
the argument unambiguously. An empty dependency annotation for the short
binder alone gives a separate, observable conflict.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.EtaControls
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction RuleBinding
open LanguageDef.ModuleSource EtaOccurrenceAddresses
open private exchangeMachine shortRule from Mettapedia.GSLT.Compilation.EvaluationBindingEtaControls

private def supportedRaw : RewriteRule :=
  let nu := fun term => Pattern.apply "Nu" [term]
  let lhs := Pattern.apply "Start" [nu (.lambda (some "x") (.fvar "p"))]
  let rhs := Pattern.apply "Result" [nu (.lambda (some "x") (nu (.fvar "p")))]
  let d : RuleBindingSpec := ⟨[("p",[.base "Name"])],
    [⟨"p",.left,[0,0,0],[.bvar 0]⟩,⟨"p",.right,[0,0,0,0],[.bvar 0]⟩]⟩
  RewriteRule.mk "AddsBinder" [("p",.base "Proc")] [] lhs rhs (some d)

private def compatibilityCases : Option (List Bool) := do
  let m ← exchangeMachine.toOption
  let l := {m.language.eraseBinderMetadata with «rewrites» := [supportedRaw,shortRule]}
  let code ← (emitFor l m.spec false).toOption
  let repr ← (withEntry [] code.module_ CheckedViews.rows).toOption
  let g := canonicalGrammar repr
  let pair := fun rule i => do
    let w := contractionRule code.layout rule i "Proc" (code.layout.wrapperName rule)
    let represented ← repr.rewrites.find? (·.name == w.name)
    let typed ← (inferRuleSort repr [] represented).toOption
    return (w,typed)
  let (w,t) ← pair supportedRaw 0
  let (c,u) ← pair shortRule 1
  let d ← w.bindings
  let dc ← c.bindings
  let fixed ← relocateSpec? repr c dc
  let old := CheckedBindingRead.rewrite [] g
  let ref ← (old {t with bindings := none}).toOption
  let proposed ← (compareRead repr w g [] t).toOption
  let bad := old u
  let explicit := {u with bindings := some fixed}
  let prior ← (old explicit).toOption
  let inferred ← (old {u with bindings := none}).toOption
  let after := fun h term => Pattern.apply (h "Proc") [term,.bvar 4]
  let nn := fun x => Pattern.apply "Nu" [.lambda none x]
  let dependent := Pattern.apply "Out" [.bvar 0,.bvar 0]
  let input := after code.layout.reduce (.apply "Start" [nn dependent])
  let expected := after code.layout.eval (.apply "Result" [nn (nn (.apply "Out" [.bvar 1,.bvar 1]))])
  let outputs := fun row => (ReferenceStep.matchRule row input).filterMap (ReferenceStep.ruleReduct? row)
  return [admittedFor w d,carriesEta repr w t,(old t).toOption.isNone,(agreedRecovery? repr w g [] t).isSome,
    proposed == ref,outputs proposed.eraseBinderMetadata == [expected],
    bad.toOption.isNone,(compareRead repr c g [] u).toOption.isNone,
    (compareRead repr c g [] explicit).toOption == some prior,outputs prior == [],!(outputs inferred).isEmpty,
    (compareRead repr c g [] t).toOption.isNone]

#guard compatibilityCases == some (List.replicate 12 true)

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.EtaControls
