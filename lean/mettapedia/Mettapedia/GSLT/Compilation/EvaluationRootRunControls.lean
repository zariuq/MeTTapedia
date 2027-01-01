module

public import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public meta import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public import Mettapedia.GSLT.Compilation.EvaluationRootDivergence
public meta import Mettapedia.GSLT.Compilation.EvaluationRootDivergence
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public import Mettapedia.GSLT.Core.PrefixVerdicts
public meta import Mettapedia.GSLT.Core.PrefixVerdicts

/-! # Public root-only runs and an incomplete contraction table

The fair module has a looping sibling and two clauses returning the same
value. Removing both answer-producing clauses makes the real emitted program
exclude that value. A second module returns a matched subtree, which then
takes another root step.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation
open Examples

private def fair := "(evaluation (values \"Answer\"))"
private def roots := "(evaluation (values \"True\" \"False\" \"Boom\"))"

private def withoutRules (l : LanguageDef.Source) (missing : List String) : LanguageDef.ModuleSource.Module :=
  let rules := l.rewrites.filter (fun r => !missing.contains r.name)
  let th : LanguageDef.ModuleSource.Theory :=
    ⟨"Search",[],.extend none [.types l.types,.terms l.terms,.equations l.equations,.rewrites rules]⟩
  LanguageDef.ModuleSource.Module.mk [] "IncompleteAlternatives" [th] (some (["Search"],[]))

private def alternatives (omitted : List String) :
    Option (Bool × Bool × PrefixVerdicts.Verdict × AnswerResult Pattern) := do
  let m ← (deriveModule [] FairAlternatives.module fair).toOption
  let module_ := if omitted.isEmpty then FairAlternatives.module else withoutRules m.language omitted
  let out ← (DerivedEvaluator.compile [] module_ fair []).toOption
  let target := out.entry.language.eraseBinderMetadata
  let start := node "Start"
  let goal := node "Answer"
  let a := load out.code.layout "Goal" start
  let b := value out.code.layout "Goal" goal
  let typed := LanguageDef.WellSorted.checkOpenPatternWellSorted target LanguageDef.WellSorted.FreeTypeContext.empty
    [] (.base out.code.sort)
  guard (typed a && typed b && target.isEquationFree && ranked (alphabet m.language "Goal") false start)
  let original := (sourceNext RelationEnv.empty m.language m.spec start).contains goal
  let observations ← (askModuleAnswers [] module_ fair RelationEnv.empty (.take 2) Report.value? 3 start).toOption
  return (check m out.code.layout target "Goal",original,out.target.reach RelationEnv.empty [] a b 40 7,observations)

#guard alternatives [] == some (true,true,.yes,⟨[node "Answer",node "Answer"],.satisfied⟩)
#guard alternatives ["Third"] == some (false,true,.yes,⟨[node "Answer"],.pending⟩)
#guard alternatives ["Second","Third"] == some (false,true,.no,⟨[],.pending⟩)

private def projected : Option (Bool × Bool × List PrefixVerdicts.Verdict) := do
  let m ← (deriveModule [] ShortCircuit.module roots).toOption
  let machine ← (DerivedEvaluator.compile [] ShortCircuit.module roots []).toOption
  let strict ← (deriveModule [] ShortCircuit.module Examples.short).toOption
  let target := machine.entry.language.eraseBinderMetadata
  let n := machine.code.layout
  let applyAnd := fun first => Pattern.apply "And" [node first,node "Loop"]
  let a := applyAnd "True"
  let b := applyAnd "False"
  let ask := fun s v => machine.target.reach RelationEnv.empty [] (load n "Exp" s) (value n "Exp" (node v)) 48 8
  let rank := alphabet m.language "Exp"
  guard (ranked rank false a && ranked rank false b && !(ranked rank false (.apply "And" [node "True"])))
  let typed := LanguageDef.WellSorted.checkOpenPatternWellSorted target LanguageDef.WellSorted.FreeTypeContext.empty
    [] (.base machine.code.sort)
  guard ([load n "Exp" a,load n "Exp" b,value n "Exp" (node "Boom"),value n "Exp" (node "False")].all typed)
  return (check m n target "Exp",check strict n target "Exp",[ask a "Boom",ask b "Boom",ask b "False"])

#guard projected == some (true,false,[.yes,.no,.yes])

open Mettapedia.OSLF.MeTTaIL

/-- Every fixed witness out of a ready state replays under the scoped
reading. Keep the two distinct witnesses yielding the same answer. -/
private def replayContracts : Option (List Pattern × List Pattern) := do
  let out ← (DerivedEvaluator.compile [] FairAlternatives.module fair []).toOption
  let target := out.entry.language.eraseBinderMetadata
  let replay := fun name => do
    let s := wire out.code.layout "Goal" .reduce (node name)
    (ReferenceStep.stepsAt RelationEnv.empty target 1 s).mapM fun (w,t) => do
      let result ← ReferenceStep.checkStep RelationEnv.empty target s w
      guard (result == t)
      let some (.eval,u) := decode out.code.layout "Goal" result | none
      return u
  return (← replay "Start",← replay "Spin")

#guard replayContracts == some ([node "Spin",node "Answer",node "Answer"],[node "Spin"])

/-- Repeated open operands are allowed. Noncanonical display names
can distinguish the two readings on a nonlinear pattern. -/
private def repeats (a b : Pattern) : Bool × Bool :=
  let r := controlRule "Equal" [] (.apply "Pair" [.fvar "x",.fvar "x"]) (.fvar "x")
  let t := Pattern.apply "Pair" [a,b]
  let hit := fun i : ReferenceStep.Inputs => !(i.matchLeft r t).isEmpty
  (hit .literal,hit .schematic)

#guard repeats (.fvar "u") (.fvar "u") == (true,true)
#guard repeats (.fvar "u") (.fvar "v") == (false,false)
#guard repeats (.lambda (some "x") (.bvar 0)) (.lambda (some "y") (.bvar 0)) == (false,true)

#print axioms source_preserves
#print axioms step_iff
#print axioms reaches_iff
#print axioms value_iff
#print axioms fixed_divergence_iff
#print axioms fixed_infinite_projects
#print axioms divergence_iff
#print axioms infinite_projects
#print axioms infinite_run_contracts
#print axioms public_value_iff

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution.Controls
