module

public import Mettapedia.GSLT.Compilation.EvaluationMixedReaderCheck
public import Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls
public import Mettapedia.GSLT.Compilation.DerivedEvaluatorControls
public meta import Mettapedia.GSLT.Compilation.DeclaredRewriteRuleControls
public meta import Mettapedia.GSLT.Compilation.DerivedEvaluatorControls
public meta import Mettapedia.GSLT.Compilation.EvaluationMixedReaderCheck
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews

/-! # A binding slot with different domain, codomain and constructor category

The guest waits for a key while carrying an open body as a sibling, then
returns a box. The public reader attaches the body's sort Expr and keeps
the containing Box at sort Object. Two occurrences of the same key
in a term do not turn Expr into Key.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ReaderControls
open Mettapedia.OSLF.MeTTaIL
open Syntax CoreReduction
open LanguageDef.ModuleSource
open scoped LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/examples/evaluation/BindingBodySorts.module"

def strategy := "(evaluation (values \"K\" \"Box\") (strict \"Keep\" 0) (strict \"Wait\" 0))"
private def atom (h : String) := Pattern.apply h []
private def body := Pattern.lambda none (.apply "From" [.bvar 0])
private def start := Pattern.apply "Wait" [.apply "Keep" [atom "Later",body]]
private def expected := Pattern.apply "Box" [body]
private def wrong := Pattern.apply "Box" [.lambda none (atom "Blank")]

private def publicRows : Option (List Bool) := do
  let m ← (Control.AuthoredEvaluation.deriveModule [] BindingBodySorts.module strategy).toOption
  let c ← (emit m).toOption
  let repr ← (withEntry [] c.module_ CheckedViews.rows).toOption
  let r ← repr.rewrites.find? (fun row => row.name == c.layout.stem ++ "Value_Box")
  let typed ← (inferRuleSort repr [] r).toOption
  let finished ← (CheckedBindingRead.rewrite [] (canonicalGrammar repr) typed).toOption
  let expectedRow := ValueSorts.sortedValue c.layout "Object" "Box" (.base "Expr")
  let evaluated ← (ModuleProgram.read [] c.module_).toOption
  let actual ← evaluated.language.rewrites.find? (fun row => row.name == r.name)
  let typo := {r with typeContext := [(register c.layout.forbidden 1 "continuation",.base "Key")]}
  let x := register c.layout.forbidden 1 (argName 0)
  let k := register c.layout.forbidden 1 "continuation"
  let spec := ValueDeclaration.spec x k (.base "Key")
  let good := {typed with bindings := some spec}
  let badSpec := {spec with occurrences := spec.occurrences.map fun e => if e.name = x then {e with path := [0,0]} else e}
  let bad := {typed with bindings := some badSpec}
  return [r == ValueSorts.emittedInput c.layout "Object" "Box",typed == expectedRow,
    finished == expectedRow,actual == expectedRow,(Reader.readRule? repr typo).isNone,
    ((CheckedBindingRead.rewrite [] (canonicalGrammar repr) good).toOption == some good),
    (CheckedBindingRead.rewrite [] (canonicalGrammar repr) bad).toOption.isNone]

#guard publicRows == some (List.replicate 7 true)

private def publicRun : Option (List PrefixVerdicts.Verdict) := do
  let out ← (DerivedEvaluator.compile [] BindingBodySorts.module strategy []).toOption
  let n := out.code.layout
  let ask := fun o => out.target.reach Engine.RelationEnv.empty [] (load n "Object" start) (value n "Object" o) 64 12
  return [ask expected,ask wrong]

#guard publicRun == some [.yes,.no]

private def membership : Option (List Bool) := do
  let exchange ← (Control.AuthoredEvaluation.deriveModule [] DeclaredRewriteRuleControls.PermutingRule.module
    "(evaluation (values \"Result\" \"Nu\"))").toOption
  let l := exchange.language
  let r ← l.rewrites.head?
  let bad := {r with right := .apply "undeclared" []}
  let cross ← (Control.AuthoredEvaluation.deriveModule [] BindingBodySorts.module strategy).toOption
  let boxes := {BindingBodySorts.module with entry := some (["Boxes"],[])}
  let boxStrategy := "(evaluation (values \"K\" \"Box\") (strict \"Wait\" 0))"
  let small ← (Control.AuthoredEvaluation.deriveModule [] boxes boxStrategy).toOption
  let code ← (emit small).toOption
  let accepted := (ModuleProgram.read [] code.module_).toOption.isSome
  return [mixedContractionCheck small.language small.spec,accepted,
    mixedSourceCheck l exchange.spec,mixedContractionCheck l.eraseBinderMetadata exchange.spec,
    mixedSourceCheck {l.eraseBinderMetadata with «rewrites» := [bad.eraseBinderMetadata]} exchange.spec,
    mixedSourceCheck l.eraseBinderMetadata {exchange.spec with orders := [⟨"Nu",[0]⟩]},
    mixedSourceCheck cross.language cross.spec]

#guard membership == some [true,true,false,true,false,false,false]

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingSource.ReaderControls
