module

public import Mettapedia.GSLT.Compilation.DerivedEvaluatorCommands
public import Mettapedia.GSLT.Compilation.GuestWitnessRestriction
public import Mettapedia.GSLT.Control.EvaluationMachineQueries
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Compilation.GuestWitnessRestriction
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Control.EvaluationMachineQueries
public meta import Mettapedia.GSLT.Compilation.DerivedEvaluatorCommands

/-! # The value and explicit-store query interfaces on authored inputs -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DerivedEvaluator.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Control.AuthoredEvaluation (deriveModule QueryResult)
open Control.AuthoredEvaluation.Examples
open scoped LanguageDef.ModuleSource.Commands Mettapedia.GSLT.Compilation.DerivedEvaluator.Commands
#module_file "../../../../../metta/gslt/examples/evaluation/EffectfulDispatch.module"
#module_file "../../../../../metta/gslt/examples/evaluation/PermutingRule.module"

private def declared (arms mode : String) := "(dispatch (arms " ++ arms ++ ") (effects " ++ mode ++ "))"
private def both := "\"Draft\" \"Offer\""
private def quoted (s : String) := LanguageDef.ModuleSource.Printer.stringLiteral s
private def evaluate (arms mode : String) : Option QueryResult := do
  let d ← (AuthoredDispatchMachine.derive [] EffectfulDispatch.module (declared arms mode)).toOption
  let machine ← (deriveModule [] d.module_ d.strategy).toOption
  return machine.query RelationEnv.empty 12 (.apply d.start [node "Clean"])

private def commitment (a w : String) := Pattern.apply "DispatchCommitted" [node "Offer",node a,node w]

#guard evaluate both "immediate" = some ⟨[.value (commitment "ReadWritten" "Written")],.complete⟩
#guard evaluate both "speculative-commit" = some ⟨[.value (commitment "ReadClean" "Written")],.complete⟩
#guard (AuthoredDispatchMachine.read "(dispatch (effects preview) (arms \"Draft\" \"Offer\"))").toOption.map
  (fun d => d.arms) = some ["Draft","Offer"]
#guard !(AuthoredDispatchMachine.read "(dispatch (effects preview) (effects immediate))").isOk
#guard evaluate both "preview" = some ⟨[.value (commitment "ReadClean" "Clean")],.complete⟩
#guard evaluate (quoted "Draft") "immediate" = some ⟨[.value (.apply "DispatchExhausted" [node "Written"])],.complete⟩
#guard evaluate (quoted "Draft") "speculative-commit" = some ⟨[.value (.apply "DispatchExhausted" [node "Clean"])],.complete⟩
#guard evaluate "" "immediate" = some ⟨[.value (.apply "DispatchExhausted" [node "Clean"])],.complete⟩
#guard (DerivedEvaluator.compile [] EffectfulDispatch.module (declared both "immediate") []).isOk
#guard (DerivedEvaluator.compile [] EffectfulDispatch.module (declared both "speculative-commit") []).isOk
#guard (DerivedEvaluator.compile [] EffectfulDispatch.module (declared both "preview") []).isOk
#guard !(DerivedEvaluator.compile [] EffectfulDispatch.module (declared (quoted "Missing") "immediate") []).isOk
#guard !(DerivedEvaluator.compile [] EffectfulDispatch.module (declared both "undefined") []).isOk
#guard (DerivedEvaluator.compile [] CallByValue.module cbn []).isOk

#derive_evaluator EffectfulDispatch "(dispatch (arms \"Draft\" \"Offer\") (effects preview))" using []
#derive_evaluator CallByValue "(evaluation (values \"Lam\" \"Ok\") (strict \"App\" 0))"

private def permuting := "(evaluation (values \"Result\"))"
private def scopeTerm (head : String) (x y : Nat) :=
  Pattern.apply head [.apply "Nu" [.lambda none (.apply "Nu" [.lambda none (.apply "Out" [.bvar x,.bvar y])])]]
private def permuted (x y : Nat) : Option PrefixVerdicts.Verdict := do
  let out ← (DerivedEvaluator.compile [] PermutingRule.module permuting []).toOption
  let start := EvaluationMachineLowering.load out.code.layout "Proc" (scopeTerm "Start" 0 1)
  let goal := EvaluationMachineLowering.value out.code.layout "Proc" (scopeTerm "Result" x y)
  return out.target.reach RelationEnv.empty [] start goal 80 7

#guard ((DerivedEvaluator.compile [] PermutingRule.module permuting []).toOption.map
  (fun out => out.installed.backend)) = some .forwardDeclarations
#guard permuted 1 0 = some .yes
#guard permuted 0 1 = some .no
#derive_evaluator PermutingRule "(evaluation (values \"Result\"))"

#module_file "../../../../../metta/gslt/examples/evaluation/RecursiveSteps.module"

private def wrappedTwice (tag : String) : Pattern := .apply "Wrap" [.apply "Wrap" [node tag]]
private def recursiveStrategy := "(evaluation (values \"Leaf\" \"Ok\"))"
private def recursiveReach (start target : Pattern) : Option PrefixVerdicts.Verdict := do
  let out ← (DerivedEvaluator.compile [] RecursiveSteps.module recursiveStrategy []).toOption
  let load := EvaluationMachineLowering.load out.code.layout "Term"
  return out.target.reach RelationEnv.empty [] (load start) (load target) 60 5

-- A guest step premise can use Leaf → Ok. At the outer evaluation interface,
-- the same Leaf is a declared value and therefore returns immediately.
#guard recursiveReach (wrappedTwice "Leaf") (wrappedTwice "Ok") = some .yes
#guard recursiveReach (node "Leaf") (node "Ok") = some .no
#derive_evaluator RecursiveSteps "(evaluation (values \"Leaf\" \"Ok\"))"

private def recursiveGuestCheck : Option Bool := do
  let guest ← (LanguageDef.ModuleSource.elaborate [] RecursiveSteps.module).toOption
  let out ← (DerivedEvaluator.compile [] RecursiveSteps.module recursiveStrategy []).toOption
  return RecursiveGuestLowering.guestPrefix guest out.entry.language

#guard recursiveGuestCheck = some true
#guard !RecursiveGuestLowering.insideRows 2 (.rule 0 [] [.premiseStep (.rule 2 [] []) (node "Ok") [] []])
#guard RecursiveGuestLowering.insideRows 2 (.rule 0 [] [.forAll [.premiseStep (.rule 1 [] []) (node "Ok") [] []]])

end Mettapedia.GSLT.Compilation.DerivedEvaluator.Controls
