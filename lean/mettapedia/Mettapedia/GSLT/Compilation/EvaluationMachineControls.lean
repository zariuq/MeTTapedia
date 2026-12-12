module

public import Mettapedia.GSLT.Compilation.EvaluationMachineLowering
public meta import Mettapedia.GSLT.Compilation.EvaluationMachineLowering
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public import Mettapedia.GSLT.Core.PrefixVerdicts
public meta import Mettapedia.GSLT.Core.PrefixVerdicts

/-! # Compiling authored value and strictness declarations at the machine state sort -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control.AuthoredEvaluation.Examples
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open LanguageDef.ModuleSource (Module)
open PrefixVerdicts (Verdict)

private def ruleCount (mod : Module) (strategy : String) : Option Nat := do
  let ⟨_,target⟩ ← (compile [] mod strategy []).toOption
  return target.entry.language.rewrites.length

-- Changing the evaluation order adds a continuation stage for this operand.
#guard ruleCount CallByValue.module cbn = some 6
#guard ruleCount CallByValue.module cbv = some 7
#guard ruleCount ShortCircuit.module short = some 10
#guard ruleCount ShortCircuit.module eager = some 11
#guard ruleCount FairAlternatives.module "(evaluation (values \"Answer\"))" = some 8
#guard (compile [] CallByValue.module "(evaluation (values \"Ok\") (strict \"App\" 2))" []).toOption.isNone

private def reach (mod : Module) (strategy sort : String) (start goal : Pattern)
    (fuel depth : Nat) : Option Verdict := do
  let ⟨c,target⟩ ← (compile [] mod strategy []).toOption
  return target.reach RelationEnv.empty [] (load c.layout sort start) (value c.layout sort goal) fuel depth

#guard reach ShortCircuit.module short "Exp" conjunction (node "False") 10 8 = some .yes
#guard reach ShortCircuit.module eager "Exp" conjunction (node "False") 10 11 = some .yes
#guard reach CallByValue.module cbv "Term" ignored ok 10 8 = some .no
#guard reach CallByValue.module cbn "Term" ignored ok 0 0 = some .pending
#guard reach CallByValue.module cbn "Term" ignored ok 32 12 = some .yes

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.Controls
