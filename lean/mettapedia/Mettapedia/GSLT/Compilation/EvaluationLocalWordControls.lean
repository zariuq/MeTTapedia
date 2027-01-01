module

public import Mettapedia.GSLT.Control.LocalStrategyRootRestriction
public meta import Mettapedia.GSLT.Control.LocalStrategyRootRestriction
public import Mettapedia.GSLT.Control.LocalStrategyDepth
public meta import Mettapedia.GSLT.Control.LocalStrategyDepth
public import Mettapedia.GSLT.Compilation.EvaluationLocalWordSestoft
public import Mettapedia.GSLT.Control.StrategyModule
public meta import Mettapedia.GSLT.Control.StrategyModule
public meta import Mettapedia.GSLT.Compilation.EvaluationLocalWordSestoft
public import Mettapedia.GSLT.Compilation.EvaluationStructuralLowering
public meta import Mettapedia.GSLT.Compilation.EvaluationStructuralLowering
public import Mettapedia.GSLT.Compilation.EvaluationLocalWords
public meta import Mettapedia.GSLT.Compilation.EvaluationLocalWords
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

/-! # Local strategy words on the authored lambda and Boolean presentations

The independent bounded evaluator follows the application and abstraction
cases in Sestoft's seven big-step definitions. The generated frame machines
are observed at their guest contractions, so equal final terms can be
distinguished by the order of beta steps.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Controls
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Machines.Refocusing
open Control.LocalStrategy (Item Declaration Word)
section
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/examples/evaluation/LocalEvaluationWords.module" as Words
#module_roundtrip LocalEvaluationWords
#module_tree "../../../../../metta/gslt/examples/evaluation/BranchingPremises.module" as Branches
end

private def parsed (mode : String) := compileLocal Words.library Words.document mode (some "calculus.Lambda")
private def diagnostic (d : LanguageDef.ModuleSource.Document) (target key : String) :=
  match compileLocal Words.library d key (some target) with
  | .ok _ => none
  | .error msg => some msg

#guard (diagnostic Words.document "data.Before" "BadField").any
  (fun msg => msg.endsWith "BadField: unknown field Pick.missing")
#guard diagnostic Words.document "data.Before" "BadMode" ==
  some "data.Before.BadMode at Pick.item: unknown strategy Ghost"

private def duplicatedByName : LanguageDef.ModuleSource.Document := {Words.document with
  strategies := Words.document.strategies ++ LanguageDef.ModuleSource.matching Words.document.strategies "calculus.Lambda" "ByName"}

#guard diagnostic duplicatedByName "calculus.Lambda" "Normal" ==
  some "calculus.Lambda.Normal at App.function: ambiguous strategy ByName (2 declarations)"
#guard (diagnostic duplicatedByName "calculus.Lambda" "ByValue").isNone

private def flatHybrid : Declaration := ⟨"FlatHybrid",
  [("Lam",[.field "body"]),("App",[.field "function" (some "ByValue"),.field "argument",.root,.field "function"])],none⟩
private def flatMachine := do
  let src ← parsed "ByValue"
  compile src.presentation [⟨"ByValue",[("App",[.field "function",.field "argument",.root])],none⟩,flatHybrid]

private def app (f a : Pattern) := Pattern.apply "App" [f,a]
private def lam (t : Pattern) := Pattern.apply "Lam" [.lambda none t]
private def idTm := lam (.bvar 0)
private def delta := lam (app (.bvar 0) (.bvar 0))
private def omega := app delta delta
private def freeA := Pattern.fvar "a"
private def freeB := Pattern.fvar "b"
private def redA := app idTm freeA
private def redB := app idTm freeB
private def neutralCase := app (app (.fvar "f") (lam redA)) redB
private def abstractionCase := app (lam redA) redB

private abbrev Trace := List Pattern × Pattern

/-- Count actual transitions of the generated refocusing machine. At its
attempt phase the redex is the source object to which beta is applied. -/
private def trace (p : Program) (m : String) (t : Pattern) (fuel : Nat) : Option Trace :=
  let executable := (Control.LocalStrategy.machine p.interface).machine m
  let rec go : Nat → Configuration (Control.LocalStrategy.signature Pattern String String ReferenceStep.Witness)
      (ReferenceStep.Witness × Pattern) m → List Pattern → Option Trace
    | 0,_,_ => none
    | n+1,state,rev =>
      match state with
      | .search (.ret v .nil) => some (rev.reverse,v)
      | _ =>
        match executable.step state with
        | [u] => match state with
          | .attempt _ redex _ => go n u (redex.1 :: rev)
          | _ => go n u rev
        | _ => none
  go fuel (.search (.eval t .nil)) []

abbrev Reading := Control.Sestoft.Reading

private def reference (fuel : Nat) (m : Reading) (t : Pattern) : Option Trace :=
  Control.Sestoft.evaluate false (fun d b a => app (.apply "Lam" [.lambda d b]) a) fuel m t

-- TickEnd is a real source rule. A value-return declaration stops at Tick,
-- while a written or inherited root attempt contracts it once.
private def tickRoutes (key : String) := Id.run do
  let t := Pattern.apply "Tick" []
  let local_ := do
    let p ← (compileLocal Words.library Words.document key (some "data.Before")).toOption
    trace p key t 20
  let structural : Except String (List (Nat × Pattern)) := do
    let p ← EvaluationStructuralValues.compileLocal Words.library Words.document key (some "data.Before")
    return (List.range 12).flatMap fun n =>
      (Control.StructuralValues.publications (p.code.strategy p.language Engine.RelationEnv.empty) p.scan n
        (.run (.eval t) [])).map fun (w,v) => (List.length w,v)
  return (local_,structural)

private def tick := Pattern.apply "Tick" []
private def okValue := Pattern.apply "Ok" []

#guard ["StopAtTick","ReturnTick"].all fun key =>
  let (word,structural) := tickRoutes key
  word == some ([],tick) && structural.toOption == some [(0,tick)] &&
    (EvaluationStructuralValues.lowerLocal Words.library Words.document key [] (some "data.Before")).toOption.isSome

#guard ["TryTick","DefaultTick"].all fun key =>
  let (word,structural) := tickRoutes key
  word == some ([tick],okValue) && match structural with
    | .error msg => msg.contains "root at value Tick may fire TickEnd"
    | .ok _ => false

private def rereadStopping := do
  let p ← (compileLocal Words.library Words.document "StopAtTick" (some "data.Before")).toOption
  let printed ← (p.explain "data.Before" "StopAtTick").toOption
  let d := {Words.document with strategies := [printed]}
  let copy ← (compileLocal Words.library d "StopAtTick" (some "data.Before")).toOption
  let reprojected ← (EvaluationStructuralValues.compileLocal Words.library d "StopAtTick" (some "data.Before")).toOption
  return ((← copy.catalogue.lookup "StopAtTick").rows.lookup "Tick", reprojected.code.fields "Tick",
    trace copy "StopAtTick" tick 20)
#guard rereadStopping == some (some [],some [],some ([],tick))

-- With TickEnd removed, both authored choices return Tick. Print there,
-- reinstall on the original theory, and observe their different answers.
private def reinstalled (key : String) := do
  let (n,l) ← (readLocal Words.library Words.document (some "data.Before")).toOption
  let earlier := {l with rewrites := l.rewrites.filter (fun r => r.name != "TickEnd")}
  let first ← (compileAt Words.document n earlier key).toOption
  let printed ← (first.explain n key).toOption
  let later ← (compileAt {Words.document with strategies := [printed]} n l key).toOption
  return (trace first key tick 20,trace later key tick 20)
#guard reinstalled "StopAtTick" == some (some ([],tick),some ([],tick))
#guard reinstalled "TryTick" == some (some ([],tick),some ([tick],okValue))

-- Direct evaluation and raw child queries observe different uses of Leaf.
-- First and Second have the same endpoints and distinct source ordinals.
private def rawBranching := do
  let p ← (EvaluationStructuralValues.compileLocal Branches.library Branches.document "LeafValue").toOption
  let emit ← (EvaluationStructuralValues.lowerLocal Branches.library Branches.document "LeafValue" []).toOption
  let leaf := Pattern.apply "Leaf" []
  let runLeaf := Pattern.apply "Run" [leaf]
  let ordinals := (p.scan leaf).map fun (row : ReferenceStep.Witness × Pattern) => match row.1 with | .rule i .. => some i | _ => none
  let visible := (EvaluationStructuralValues.visibleRoots p.code p.language).val.map Prod.snd
  let answers (t : Pattern) := (List.range 15).flatMap fun n =>
    (Control.StructuralValues.publications (p.code.strategy p.language Engine.RelationEnv.empty) p.scan n
      (.run (.eval t) [])).map Prod.snd
  return (ordinals,visible,answers leaf,answers runLeaf,emit.2.clauses.isEmpty)
#guard rawBranching == some ([some 0,some 1,some 2],[3,4,5],[.apply "Leaf" []],
  [.apply "Result" [okValue],.apply "Result" [okValue],.apply "Result" [.apply "Other" []]],false)

private def suite := [freeA,idTm,redA,lam redA,app (.fvar "f") redA,neutralCase,abstractionCase,
    app (lam (lam (.bvar 1))) freeA,app (app idTm idTm) redB]

-- Exercise the ordinary spelling and the checked core independently
-- against the same seven reduction orders, including steps under Lam.
private def comparison := do
  let checked ← (Control.StrategyLayer.installModule Words.library Words.document
    (some "calculus.Lambda")).toOption
  let checks ← SestoftAgreement.modes.mapM fun (reading : Reading) => do
    let m := reading.key
    let p ← (parsed m).toOption
    let modes ← (Control.StrategyLayer.evaluation checked m).toOption
    let q ← modes.withRootScan.toOption
    return suite.all fun t =>
      let expected := reference 40 reading t
      expected.isSome && trace p m t 450 == expected && trace q m t 450 == expected
  return checks.all id

#guard comparison == some true

private def separation := do
  let p ← (parsed "HybridApplicative").toOption
  let candidate ← flatMachine.toOption
  let (paper,v) ← reference 24 .hybridApplicative neutralCase
  let (word,u) ← trace p "HybridApplicative" neutralCase 230
  let (flat,z) ← trace candidate "FlatHybrid" neutralCase 230
  return (paper == [redA,redB],word == paper,flat == [redB,redA],u == v && v == z)

#guard separation == some (true,true,true,true)
#guard (do
  let p ← (parsed "ByName").toOption
  let v ← (parsed "ByValue").toOption
  let full ← (parsed "Normal").toOption
  return ((trace p "ByName" (app (lam freeA) omega) 80).map Prod.snd == some freeA,
    (trace v "ByValue" (app (lam freeA) omega) 80).isNone,
    (trace full "Normal" (lam redA) 80).map Prod.snd == some (lam freeA),
    (trace p "ByName" (lam redA) 80).map Prod.snd == some (lam redA))) == some (true,true,true,true)

private def implicitOrders := do
  let a ← (parsed "ByName").toOption
  let b ← (compileLocal Words.library Words.document "Short" (some "bools.Bool")).toOption
  let c ← (compileLocal Words.library Words.document "Retry" (some "data.Before")).toOption
  return ((← a.catalogue.lookup "ByName").rows.lookup "App",(← b.catalogue.lookup "Short").rows.lookup "And",
    (← c.catalogue.lookup "Retry").rows.lookup "Envelope",(← c.catalogue.lookup "Retry").rows.lookup "Pair")

#guard implicitOrders == some (some [.field "function",.root],some [.field "left",.root],
  some [.field "payload",.root],some [.field "left",.field "right",.root])

private def effectCase (m : String) := do
  let p ← (compileLocal Words.library Words.document m (some "bools.Bool")).toOption
  trace p m (.apply "And" [.apply "False" [],.apply "Loop" []]) 120

#guard (effectCase "Early").map (fun (t,v) => (t.length,v)) == some (1,.apply "False" [])
#guard (effectCase "Short") == effectCase "Early"
#guard (effectCase "Eager").map (fun (t,v) => (t.length,v)) == some (2,.apply "False" [])
#guard effectCase "RootFirst" == effectCase "Short"

-- After the left visit exposes False, retry the enclosing redex and skip
-- the effect on the right. A written empty word stops at the original And.
private def nestedAnd :=
  Pattern.apply "And" [.apply "And" [.apply "False" [],.apply "Loop" []],.apply "Loop" []]

private def nestedCase (key : String) := do
  let p ← (compileLocal Words.library Words.document key (some "bools.Bool")).toOption
  trace p key nestedAnd 120

#guard (nestedCase "RootFirst").map (fun (events,v) => (events.length,v)) == some (2,.apply "False" [])
#guard (nestedCase "Eager").map (fun (events,v) => (events.length,v)) == some (4,.apply "False" [])
#guard nestedCase "FreezeAnd" == some ([],nestedAnd)

private def retry (x y : String) := do
  let p ← (compileLocal Words.library Words.document "Retry" (some "data.Before")).toOption
  let t := Pattern.apply "Same" [.apply "Pair" [.apply x [],.apply y []]]
  trace p "Retry" t 150

#guard (retry "Tick" "Ok").map (·.1) ==
  some [.apply "Tick" [],.apply "Same" [.apply "Pair" [.apply "Ok" [],.apply "Ok" []]]]
#guard (retry "Tick" "Tick").map (·.1) ==
  some [.apply "Same" [.apply "Pair" [.apply "Tick" [],.apply "Tick" []]],.apply "Tick" []]

private def projected := do
  let c ← (EvaluationStructuralValues.compileLocal Words.library Words.document "Data" (some "data.Before")).toOption
  let ⟨_,out⟩ ← (EvaluationStructuralValues.lowerLocal Words.library Words.document "Data" [] (some "data.Before")).toOption
  let p ← (compileLocal Words.library Words.document "Data" (some "data.Before")).toOption
  let printed ← (p.explain "data.Before" "Data").toOption
  let copy := {Words.document with strategies := [printed]}
  let again ← (compileLocal Words.library copy "Data" (some "data.Before")).toOption
  let original := Pattern.apply "Pick" [.apply "Pair" [.apply "Ok" [],.apply "Note" []]]
  return (c.code.demand.order "Pair",c.code.demand.order "Envelope",c.code.demand.order "Pick",
    out.clauses.isEmpty,trace p "Data" original 64 == trace again "Data" original 64,
    (again.explain "data.Before" "Data").toOption == some printed)

#guard projected == some ([0,1],[0],[],false,true,true)

section
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/examples/evaluation/ReorderedApplication.module" as Reversed
end

/-- Only the imported presentation changes. The seven strategy blocks
belong to Words.document in both executions. -/
private def reversedLibrary := Words.library.map fun (file,src) =>
  if file == "CallByValue.module" then (file,Reversed.document.presentation) else (file,src)

private def qualifySeven (s : Bool) :=
  SestoftAgreement.modes.all fun m => (SestoftAgreement.qualifyLocal (if s then reversedLibrary else Words.library)
    Words.document "calculus.Lambda" m s).toOption.isSome

#guard qualifySeven false && qualifySeven true
#guard (SestoftAgreement.qualifyLocal Words.library Words.document "calculus.Lambda" .byName true).toOption.isNone
#guard (SestoftAgreement.qualifyLocal reversedLibrary Words.document "calculus.Lambda" .normal false).toOption.isNone

private def flatRejected := do
  let p ← flatMachine.toOption
  let some alternate := p.catalogue.lookup "FlatHybrid" | none
  let some original := (parsed "HybridApplicative").toOption | none
  let changed := {original with catalogue := original.catalogue.map fun (key,c) =>
    (key,if key = "HybridApplicative" then alternate else c)}
  return (SestoftAgreement.qualify .hybridApplicative false changed).toOption.isNone

#guard flatRejected == some true

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Controls

namespace Mettapedia.GSLT.Control.LocalStrategy.RootRestriction.Controls
inductive Term where
  | raw | ready | box (contents : Term) | published
  deriving DecidableEq

inductive Event where | prepare | publish deriving DecidableEq

def language : Language Term Unit Unit Event where
  word _ t := match t with | .box _ => [.field (),.root] | .raw => [.root] | _ => []
  locate t _ := match t with | .box x => some ⟨x,.box⟩ | _ => none
  readback := by intro t _ p got; cases t <;> cases got; rfl
  hasHead t h := match t with | .raw => h == "raw" | .ready => h == "ready" | .box _ => h == "box" | .published => h == "published"
  roots t := match t with | .raw => [(.prepare,.ready)] | .box .ready => [(.publish,.published)] | _ => []
  closed _ := true
  accepts _ t := match t with | .ready | .box .ready | .published => true | _ => false

def waitForChild : Term → Bool | .box .raw => true | _ => false

theorem permission_changes_on_return : ¬ stable language waitForChild := by
  intro valid
  have bad := valid (.box .raw) () ⟨.raw,.box⟩ rfl .ready
  cases bad

/-- An entrance-time decision loses a publication that becomes enabled
after the completed child returns to its parent. -/
theorem live_permission :
    Evaluates (restrict language waitForChild) () (.box .raw) (language.word () (.box .raw))
      [.prepare,.publish] .published ∧
    ¬ Evaluates (specialize language waitForChild) () (.box .raw)
      ((specialize language waitForChild).word () (.box .raw)) [.prepare,.publish] .published := by
  constructor
  · exact Depth.run_sound 5 _ _ _ _ (by decide)
  · intro got
    let l := specialize language waitForChild
    have single (t : Term) : (l.roots t).length ≤ 1 := by cases t with
      | box u => cases u <;> simp [l,specialize,language]
      | _ => decide
    obtain ⟨n,found⟩ := (Depth.run_iff l single ..).mpr got
    have other : Depth.run l 5 () (.box .raw) = some ([.prepare],.box .ready) := by decide
    have one := Depth.run_mono l (Nat.le_max_left n 5) () (.box .raw) _ found
    have two := Depth.run_mono l (Nat.le_max_right n 5) () (.box .raw) _ other
    cases one.symm.trans two

end Mettapedia.GSLT.Control.LocalStrategy.RootRestriction.Controls
