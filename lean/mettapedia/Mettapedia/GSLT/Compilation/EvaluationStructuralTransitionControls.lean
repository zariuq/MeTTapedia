module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralControls
public meta import Mettapedia.GSLT.Compilation.EvaluationStructuralControls
public import Mettapedia.GSLT.Compilation.EvaluationStructuralAvoidance
public meta import Mettapedia.GSLT.Compilation.EvaluationStructuralAvoidance
public import Mettapedia.GSLT.Compilation.EvaluationNativeRuleTable
public meta import Mettapedia.GSLT.Compilation.EvaluationNativeRuleTable
public import Mettapedia.GSLT.Compilation.EvaluationLayoutRegisterCoverage
public meta import Mettapedia.GSLT.Compilation.EvaluationLayoutRegisterCoverage

/-! # Public qualification for values, reductions, branching and failed paths -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical.Controls
open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationStructuralValues.Controls
open LanguageDef.ModuleSource (Document)
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/examples/evaluation/ConvergenceStrategies.module" as Families
#module_tree "../../../../../metta/gslt/examples/evaluation/LocalStrategies.module" as Lambdas

private def node (s : String) (xs : List Pattern := []) := Pattern.apply s xs
private def ok := node "Ok"
private def pair (a b : Pattern) := node "Pair" [a,b]
private def ignored := node "App" [node "Lam" [.lambda none ok],node "App" [ok,ok]]

private def probe (lib : ModuleProgram.Library) (d : Document) (key sort : String) (t v : Pattern)
    (theoryName : Option String := none) := do
  let p ← (compileLocal lib d key theoryName).toOption
  let ⟨code,out⟩ ← (lowerLocal lib d key [] theoryName).toOption
  let src ← d.atTheory theoryName
  let l := out.entry.language.eraseBinderMetadata
  let n := code.layout
  let full := closedQuery p code out lib d theoryName [] .nominal sort t v
  let answer := out.reach Engine.RelationEnv.empty [] (EvaluationMachineLowering.load n sort t) (EvaluationMachineLowering.value n sort v) 110 60
  return (full,guestCheck p lib src [] .nominal,runCheck p n l sort,answer)

#guard probe DataValues.library DataValues.document "RightFirst" "Term" (pair (node "Tick") (node "Tock")) (pair ok ok) == some (true,true,true,.yes)
#guard probe DataValues.library DataValues.document "RightFirst" "Term" (node "Use" [pair ok (node "Stuck")]) ok == some (true,true,true,.no)
#guard probe DataValues.library DataValues.document "Mixed" "Term" (node "Tagged" [node "Raise",node "Tick"]) (node "Tagged" [node "Good",ok]) == some (true,true,true,.yes)
#guard probe Lambdas.library Lambdas.document "ByValue" "Term" ignored ok == some (true,true,true,.no)
#guard probe Lambdas.library Lambdas.document "ByName" "Term" ignored ok == some (true,true,true,.yes)
#guard probe Families.library Families.document "Short" "Exp" (node "And" [node "False",node "Loop"]) (node "False") == some (true,true,true,.yes)
#guard probe Families.library Families.document "Eager" "Exp" (node "And" [node "False",node "Loop"]) (node "False") == some (true,true,true,.yes)
#guard probe Families.library Families.document "Search" "Goal" (node "Start") (node "Answer") (some "search.Search") == some (true,true,true,.yes)

#guard probe Families.library Families.document "Search" "Goal" (node "Spin") (node "Answer") (some "search.Search") ==
    some (true,true,true,.no)
#guard probe Families.library Families.document "TrialResult" "Trial" (node "LiveTrial" [node "Offer",node "Clean"])
    (node "Hit" [node "ReadClean",node "Written"]) (some "trials.Trials") == some (true,true,true,.yes)
#guard probe Families.library Families.document "TrialResult" "Trial" (node "LiveTrial" [node "Offer",node "Clean"])
    (node "Hit" [node "ReadClean",node "Clean"]) (some "trials.Trials") == some (true,true,true,.no)

private def costs := do
  let p ← (compileLocal DataValues.library DataValues.document "RightFirst").toOption
  let depth (t : Pattern) := returnCost p.code t + 1
  return [depth ok,depth (pair ok ok),depth (pair (pair ok ok) ok),
    depth (node "Envelope" [ok,node "Spin"]),depth (node "Envelope" [ok,pair (node "Fork") (node "Spin")])]

#guard costs == some [2,7,12,5,5]

private def avoidingControls := do
  let p ← (compileLocal Families.library Families.document "Search" (some "search.Search")).toOption
  let tests := [[node "Start",node "Spin"],[node "Spin"],[node "Start"],[node "Start",node "Answer"]]
  return tests.map (avoids p "Goal")

#guard avoidingControls == some [true,true,false,false]

private def corruptions := do
  let p ← (compileLocal DataValues.library DataValues.document "RightFirst").toOption
  let ⟨code,out⟩ ← (lowerLocal DataValues.library DataValues.document "RightFirst" []).toOption
  let l := out.entry.language.eraseBinderMetadata
  let n := code.layout
  let ret ← l.rewrites.find? (fun (r : RewriteRule) => r.name == n.stem ++ "Data_Pair")
  let others := l.rewrites.filter (fun (r : RewriteRule) => r.name != ret.name)
  let changed := {ret with right := ret.left}
  return [check p n l "Term",check p n {l with «rewrites» := others} "Term",
    check p n {l with «rewrites» := changed :: others} "Term",
    check p n {l with «rewrites» := {ret with «name» := "second-return"} :: l.rewrites} "Term",
    check p n {l with «rewrites» := {ret with «name» := "renamed-return"} :: others} "Term"]

#guard corruptions == some [true,false,false,false,true]

private def extraGuest := do
  let p ← (compileLocal DataValues.library DataValues.document "RightFirst").toOption
  let ⟨code,out⟩ ← (lowerLocal DataValues.library DataValues.document "RightFirst" []).toOption
  let l := out.entry.language.eraseBinderMetadata
  let n := code.layout
  let candidate ← l.rewrites.find? fun (r : RewriteRule) =>
    (EvaluationMachineLowering.Administration.ControlShape.first (n.reduce "Term") "Tick").admits r.left
  let extra := {candidate with «name» := "alternative-tick"}
  let changed := {l with «rewrites» := extra :: l.rewrites}
  return (check p n changed "Term",runCheck p n changed "Term")

#guard extraGuest == some (true,false)

private def nativeRow (premises binding : String) :=
  "(cek-table \"Data\" LNil (LCons (rewrite \"example\" LNil " ++ premises ++
    " (apply \"Ok\" LNil) (apply \"Ok\" LNil) " ++ binding ++ ") LNil))"

#guard ((NativeTable.readText (nativeRow "LNil" "none")).toOption.map (·.rows.length)) == some 1
#guard (NativeTable.readText (nativeRow "(LCons (step (fvar \"x\") (fvar \"y\")) LNil)" "none")).toOption.isNone
#guard (NativeTable.readText (nativeRow "LNil" "(spec LNil LNil)")).toOption.isNone

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical.Controls
