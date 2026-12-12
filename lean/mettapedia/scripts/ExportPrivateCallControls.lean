import Mettapedia.GSLT.Compilation.PrivateCalls.Export
import Mettapedia.GSLT.Compilation.EvaluationNativeHistoryComparison
import Mettapedia.GSLT.Compilation.EvaluationLocalWordSestoft
import Mettapedia.GSLT.Compilation.EvaluationStructuralGuestQueries
import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

open Lean (Json toJson)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#module_tree "../../../metta/gslt/examples/evaluation/GuardedFrames.module" as Guarded
#module_tree "../../../metta/gslt/examples/evaluation/PremiseValueRoots.module" as Premised
#module_tree "../../../metta/gslt/examples/evaluation/ConvergenceStrategies.module" as Convergence
#module_tree "../../../metta/gslt/examples/evaluation/PrivateCallPublication.module" as Publication

namespace EarlyFixtures
#module_tree "../../../metta/gslt/examples/evaluation/LocalEvaluationWords.module" as LocalWords
end EarlyFixtures

namespace SwappedFixtures
#module_tree "../../../metta/gslt/examples/evaluation/ReorderedApplication.module" as Application
end SwappedFixtures

namespace ImportedFixtures
#module_tree "../../../metta/gslt/examples/evaluation/ImportedStrategies.module" as Scoped
end ImportedFixtures

private def constructor (head : String) (children : List Pattern := []) : Pattern := .apply head children

private def objectCode : (t : Pattern) → Except String Json
  | .apply head args => do
    let children ← args.attach.mapM fun child => objectCode child.val
    return .arr (#[.str "@",.str head] ++ children.toArray)
  | .lambda _ body => do return .arr #[.str "lambda",← objectCode body]
  | .bvar index_ => pure (.arr #[.str "bound",toJson index_])
  | .fvar freeName => pure (.arr #[.str "free",.str freeName])
  | _ => throw "expected a constructor answer"
termination_by t => sizeOf t
decreasing_by
  · have lt := List.sizeOf_lt_of_mem child.property
    simp_wf
    omega
  · simp_wf

mutual
private def proofCode : Witness → Option Json
  | .rule i _ children => do return .arr #[toJson i,.arr (← premiseCodes children).toArray]
  | _ => none
private def premiseCodes : List Witness → Option (List Json)
  | [] => some []
  | .premiseStep proof _ _ _ :: rest => do return (← proofCode proof) :: (← premiseCodes rest)
  | _ => none
end

private def guarded : List (String × Pattern) :=
  let a := constructor "Alpha"
  let b := constructor "Beta"
  let lift := fun x => constructor "Lift" [x]
  let pair := fun x y => constructor "Pair" [x,y]
  let envelope := fun x => constructor "Envelope" [x]
  [("lift-two-proofs",lift a), ("pair-value-after-closed-miss",pair a b), ("pair-four-proofs",pair a a),
   ("value-through-two-returns",envelope (lift a)), ("successful-sibling-of-loop",envelope (lift (constructor "Choose"))),
   ("stuck-child",lift (constructor "Stuck")), ("avoiding-loop",lift (constructor "Loop")),
   ("closed-miss-under-envelope",envelope (pair a b))]

private def boolean : List (String × Pattern) :=
  [("skip-effect",constructor "And" [constructor "False",constructor "Loop"]),
   ("take-effect",constructor "And" [constructor "True",constructor "Loop"])]

private def rootFirst : List (String × Pattern) :=
  [("root-before-hit",constructor "Pair" [constructor "Alpha",constructor "Alpha"]),
   ("root-miss-visits",constructor "Pair" [constructor "Alpha",constructor "Beta"])]

private def subsidiary : List (String × Pattern) :=
  let a := constructor "Alpha"
  let b := constructor "Beta"
  let loop := constructor "Loop"
  [("returned-guard",constructor "Pair" [b,constructor "Choose"]),
   ("taken-guard",constructor "Pair" [a,b]),
   ("positive-guard",constructor "Envelope" [constructor "Lift" [a]]),
   ("guard-skips-loop",constructor "Pair" [loop,a]),
   ("guard-takes-loop",constructor "Pair" [loop,b])]

private def early : List (String × Pattern) :=
  boolean ++ [("early-miss-then-effect",constructor "And" [constructor "Boom",constructor "Loop"])]

private def lambdaFixtures (swapped : Bool) : List (String × Pattern) := Id.run do
  let app := Mettapedia.GSLT.Control.Sestoft.app swapped
  let lam := Mettapedia.GSLT.Control.Sestoft.lam none
  let bound := Pattern.bvar
  let a := Pattern.fvar "a"
  let b := Pattern.fvar "b"
  let f := Pattern.fvar "f"
  let ok := constructor "Ok"
  let identity := lam (bound 0)
  let ra := app identity a
  let rb := app identity b
  let delta := lam (app (bound 0) (bound 0))
  let grower := lam (app (app (bound 0) (bound 0)) (bound 0))
  return [("free",.fvar (String.ofList ['λ',Char.ofNat 0])),("empty-name",.fvar ""),("external-index",bound 536870917),
    ("identity",identity),("beta",ra),("under-outer-binder",lam (app (lam (bound 1)) ok)),
    ("avoid-capture",lam (app (lam (lam (bound 1))) (bound 0))),
    ("preserve-external-index",lam (app (lam (bound 536870919)) (bound 0))),
    ("neutral-head",app f ra),("hybrid-order",app (app f (lam ra)) rb),
    ("resume-parent",app (app identity identity) rb),
    ("discard-omega",app (lam ok) (app delta delta)),("omega",app delta delta),
    ("growing-spine",app grower grower)]

private def exportLambda (swapped : Bool) (mode : Mettapedia.GSLT.Control.Sestoft.Reading) : Except String Json := do
  let library := EarlyFixtures.LocalWords.library.map fun (importPath,imported) =>
    (importPath, if swapped && importPath == "CallByValue.module" then SwappedFixtures.Application.module else imported)
  let doc := EarlyFixtures.LocalWords.document
  let theoryName := "calculus.Lambda"
  let _ ← EvaluationLocalWords.SestoftAgreement.qualifyLocal library doc theoryName mode swapped
  let artifact ← PrivateCalls.Compile.compileLocal library doc mode.key (some theoryName)
  let checks ← (lambdaFixtures swapped).mapM fun (label,subject) => do
    let (sortCode,inputCode) ← PrivateCalls.Compile.inputScoped artifact "Term" subject
    let budgetOnly := label == "growing-spine"
    let result := if budgetOnly then none else Mettapedia.GSLT.Control.Sestoft.evaluate swapped
      EvaluationLocalWords.SestoftAgreement.Contraction.mk 60 mode subject
    let expected ← match result with
      | none => pure (#[] : Array Json)
      | some (proofs,value) => do
        let history ← proofs.mapM fun step => do
          return Json.arr #[← objectCode step.body,← objectCode step.argument]
        pure #[Json.arr #[← objectCode value,toJson history]]
    return Json.mkObj [("name",.str label),("sortCode",toJson sortCode),("inputCode",toJson inputCode),
      ("expected",.arr expected),("pending",toJson result.isNone),("budgetOnly",toJson budgetOnly),
      ("subject",.str (Mettapedia.GSLT.LanguageDef.ModuleSource.Printer.pattern [] subject)),
      ("source",← objectCode subject)]
  return Json.mkObj [("mode",.str mode.key),("swapped",toJson swapped),("fixtures",toJson checks),
    ("artifact",PrivateCalls.Export.authoredJson artifact theoryName mode.key)]

private def lambdaReceipt : Witness → Option Json
  | .rule _ captures [] => do
    let body ← captures.lookup "body"
    let argument ← captures.lookup "argument"
    return .arr #[← (objectCode body).toOption,← (objectCode argument).toOption]
  | _ => none

private def exportImported : Except String Json := do
  let mode := "ImportedCBN"
  let p ← EvaluationLocalWords.compileLocal ImportedFixtures.Scoped.library ImportedFixtures.Scoped.document mode
    (some "base.Lambda")
  let artifact ← PrivateCalls.Compile.compile p mode
  let ok := constructor "Ok"
  let application := constructor "App" [constructor "Lam" [.lambda none (.bvar 0)],ok]
  let checks ← [("scoped-lambda",application),("variable-outside-values",.fvar "x")].mapM fun (label,subject) => do
    let (sortCode,inputCode) ← PrivateCalls.Compile.inputScoped artifact "Term" subject
    let result := NativeRootFallback.Histories.sourceWith lambdaReceipt p mode subject 60
    let expected ← result.answers.mapM fun (history,value) => do
      let some proofs := history.mapM id | throw "expected source beta receipts"
      return Json.arr #[← objectCode value,toJson proofs]
    return Json.mkObj [("name",.str label),("sortCode",toJson sortCode),("inputCode",toJson inputCode),
      ("expected",toJson expected)]
  return Json.mkObj [("mode",.str mode),("fixtures",toJson checks),("artifact",toJson artifact)]

private def exportMode (library : ModuleProgram.Library) (doc : Mettapedia.GSLT.LanguageDef.ModuleSource.Document)
    (target mode sort : String) (fixtures : List (String × Pattern)) (rounds := 80) : Except String Json := do
  let p ← EvaluationLocalWords.compileLocal library doc mode (some target)
  unless PrivateCalls.Source.EvaluationWord.checkCoverage p do throw s!"{mode}: expected an admitted private-call word"
  let artifact ← PrivateCalls.Compile.compile p mode
  let checks ← fixtures.mapM fun (label,term) => do
    let result := NativeRootFallback.Histories.sourceWith proofCode p mode term rounds
    let (sortCode,input) ← PrivateCalls.Compile.input p.presentation sort term
    let expected ← result.answers.mapM fun (proofs,value) => do
      let some proofs := proofs.mapM id | throw "expected source rewrite receipts"
      return Json.arr #[← objectCode value,toJson proofs]
    return Json.mkObj [("name",.str label),("sortCode",toJson sortCode),("inputCode",toJson input),
      ("expected",toJson expected),("pending",toJson (result.status == .pending))]
  let base := Json.mkObj [("mode",.str mode),("fixtures",toJson checks),("artifact",toJson artifact)]
  if target == "Framed" then
    let metered ← PrivateCalls.Compile.compile p mode (meterFirstOrder := true)
    let cases ← fixtures.mapM fun (label,term) => do
      return Json.mkObj [("name",.str label),("source",← objectCode term),
        ("subject",.str (Mettapedia.GSLT.LanguageDef.ModuleSource.Printer.pattern [] term))]
    return base.setObjVal! "caller" (Json.mkObj [("mode",.str mode),("fixtures",toJson cases),
      ("artifact",PrivateCalls.Export.authoredJson metered target mode)])
  return base

private def publication : Except String Json := do
  let mode := "Publish"
  let independent ← EvaluationStructuralValues.compileLocal Publication.library Publication.document mode
  let resolved ← EvaluationLocalWords.compileLocal Publication.library Publication.document mode
  let compiled ← PrivateCalls.Compile.compile resolved mode (meterFirstOrder := true)
  let cases ← [("Start", constructor "Start"), ("Open", constructor "Open"),
    ("Join", constructor "Join" [constructor "Leaf", constructor "Leaf"])].mapM fun (label,subject) => do
    let result := independent.askGuest .empty subject 3 .all
    let answers ← result.answers.mapM fun (history, value) => do
      let some proofs := history.mapM proofCode | throw s!"{label}: expected a rule-and-premise proof"
      return Json.arr #[← objectCode value, toJson proofs]
    let status := match result.status with
      | .exhausted => "exhausted"
      | .pending => "pending"
      | .satisfied => "satisfied"
    return Json.mkObj [("name", .str label), ("subject", .str (Mettapedia.GSLT.LanguageDef.ModuleSource.Printer.pattern [] subject)),
      ("status", .str status), ("expected", toJson answers), ("source", ← objectCode subject)]
  return Json.mkObj [("mode", .str mode), ("ordered", toJson cases),
    ("artifact", PrivateCalls.Export.authoredJson compiled "Data" mode)]

private def controls : Except String Json := do
  let normal ← EvaluationLocalWords.compileLocal EarlyFixtures.LocalWords.library EarlyFixtures.LocalWords.document
    "Normal" (some "calculus.Lambda")
  if PrivateCalls.Source.EvaluationWord.checkCoverage normal then
    throw "the first-order private-call checker admitted a field under a binder"
  let ordinary := #[
    ← exportMode Guarded.library Guarded.document "Framed" "RightFirst" "Term" guarded,
    ← exportMode Guarded.library Guarded.document "Framed" "LeftFirst" "Term" guarded,
    ← exportMode Premised.library Premised.document "Cycles" "Watch" "Term"
      [("unbounded-proof-history",constructor "Try" [constructor "Spin"])] 320,
    ← exportMode Convergence.library Convergence.document "bools.Bool" "Short" "Exp" boolean,
    ← exportMode Convergence.library Convergence.document "bools.Bool" "Eager" "Exp" boolean,
    ← exportMode Convergence.library Convergence.document "search.Search" "Search" "Goal"
      [("answer-pair",constructor "Start")],
    ← exportMode Guarded.library Guarded.document "Framed" "RootBeforeFields" "Term" rootFirst,
    ← exportMode Guarded.library Guarded.document "Framed" "GuardedSubsidiary" "Term" subsidiary,
    ← exportMode EarlyFixtures.LocalWords.library EarlyFixtures.LocalWords.document "bools.Bool" "Early" "Exp" early,
    ← exportImported,
    ← publication]
  let lambda ← [false,true].mapM fun swapped => EvaluationLocalWords.SestoftAgreement.modes.mapM (exportLambda swapped)
  return .arr (ordinary ++ lambda.flatten.toArray)

def main : List String → IO Unit
  | [destination] => do
    let artifact ← match controls with
      | .ok artifact => pure artifact
      | .error reason => throw (IO.userError reason)
    IO.FS.writeFile destination artifact.compress
  | _ => throw (IO.userError "expected an output file for the private-call controls")
