module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralSource
public meta import Mettapedia.GSLT.Compilation.EvaluationStructuralSource
public import Mettapedia.GSLT.Compilation.EvaluationStructuralLowering
public meta import Mettapedia.GSLT.Compilation.EvaluationStructuralLowering
public import Mettapedia.GSLT.Compilation.EvaluationStructuralQueries
public meta import Mettapedia.GSLT.Compilation.EvaluationStructuralQueries
public import Mettapedia.GSLT.Compilation.EvaluationStructuralFrames
public meta import Mettapedia.GSLT.Compilation.EvaluationStructuralFrames
public import Mettapedia.GSLT.Control.StructuralValueDepth
public meta import Mettapedia.GSLT.Control.StructuralValueDepth
public import Mettapedia.GSLT.Control.StructuralValueCost
public meta import Mettapedia.GSLT.Control.StructuralValueCost
public import Mettapedia.GSLT.Compilation.ModuleReachability
public meta import Mettapedia.GSLT.Compilation.ModuleReachability
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public meta import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public import Mettapedia.GSLT.Control.PatternTerms
public meta import Mettapedia.GSLT.Control.PatternTerms
public import Mettapedia.GSLT.Core.PrefixVerdicts
public meta import Mettapedia.GSLT.Core.PrefixVerdicts
public import Mettapedia.GSLT.Compilation.EvaluationMachineLowering
public meta import Mettapedia.GSLT.Compilation.EvaluationMachineLowering

/-! # Recursive and wildcard fields in the public module reader and frame machine -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Controls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.StructuralValues (recognizes publications)
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/examples/evaluation/RecursiveValues.module" as DataValues
#module_roundtrip RecursiveValues

private def program (key : String) := compileLocal DataValues.library DataValues.document key
private def atom (c : String) : Pattern := .apply c []
private def pair (left right : Pattern) := Pattern.apply "Pair" [left,right]
private def envlp (v ignored : Pattern) := Pattern.apply "Envelope" [v,ignored]
private def ok := atom "Ok"
private def tick := atom "Tick"
private def stuck := atom "Stuck"

private def grammar (key : String) := do
  let p ← (program key).toOption
  let val := recognizes (V := Control.TermView.ofPattern) p.code.fields
  return (p.code.demand.order "Pair",
    [val (pair ok (pair ok ok)),val (pair ok (pair tick ok)),val (envlp ok stuck),val (envlp stuck ok),
     val (.fvar "free"),val (pair ok (.fvar "free")),val (envlp ok (.fvar "free"))])

#guard grammar "RightFirst" == some ([1,0],[true,false,true,false,false,false,true])
#guard grammar "LeftFirst" == some ([0,1],[true,false,true,false,false,false,true])
#guard grammar "Inherited" == grammar "LeftFirst"
#guard (program "Inherited").toOption.map (fun p => p.code.demand.order "Envelope") == some [0]
#guard match program "Incomplete" with
  | .error message => message.endsWith "Pair: recursive value fields [left, right], declared visits [left]"
  | .ok _ => false
#guard (program "BadBinder").toOption.isNone

private def result (key : String) (t : Pattern) : Option (List (List (Option Nat) × Pattern)) := do
  let p ← (program key).toOption
  let answers := (p.ask Engine.RelationEnv.empty t 45 .all).answers
  return answers.map fun (es,v) =>
    ((es : List ReferenceStep.Witness).map (fun e => match e with | .rule i .. => some i | _ => none),v)

private def fork (q : Control.AuthoredEvaluation.AnswerDemand) := do
  let p ← (program "RightFirst").toOption
  let seen := p.ask Engine.RelationEnv.empty (pair (atom "Fork") ok) 35 q
  return (seen.answers.map Prod.snd,seen.status)

#guard fork .first == some ([pair ok ok],.satisfied)
#guard fork .all == some ([pair ok ok],.pending)

#guard result "RightFirst" (pair tick (pair ok tick)) == some [([some 0,some 0],pair ok (pair ok ok))]
#guard result "LeftFirst" (envlp tick stuck) == some [([some 0],envlp ok stuck)]
#guard result "RightFirst" (.apply "Use" [pair ok tick]) == some [([some 0,some 1],ok)]
#guard result "RightFirst" (.apply "Use" [pair ok stuck]) == some []

#guard result "RightFirst" (pair tick (atom "Tock")) == some [([some 2,some 0],pair ok ok)]
#guard result "LeftFirst" (pair tick (atom "Tock")) == some [([some 0,some 2],pair ok ok)]
#guard result "RightFirst" (pair (atom "Flip") ok) ==
    some [([some 3],pair ok ok),([some 4],pair ok ok)]

private def tagged (f t : Pattern) := Pattern.apply "Tagged" [f,t]

#guard result "Mixed" (tagged (atom "Raise") tick) == some [([some 0,some 5],tagged (atom "Good") ok)]
#guard result "Mixed" (.apply "Lam" [.lambda none stuck]) == some [([],.apply "Lam" [.lambda none stuck])]

#guard (do
  let p ← (program "RightFirst").toOption
  let cost := Control.StructuralValues.valueCost (p.code.strategy p.language Engine.RelationEnv.empty)
  return [cost ok,cost (pair ok ok),cost (envlp ok stuck),cost (envlp ok (pair (pair tick stuck) tick))]) ==
    some [2,10,6,6]

private def typed (sort : String) (term : Pattern) (q : Control.AuthoredEvaluation.AnswerDemand := .all) :=
  askLocal DataValues.library DataValues.document "Mixed" Engine.RelationEnv.empty
    LanguageDef.WellSorted.FreeTypeContext.empty [] (.base sort) term 45 q

#guard (typed "Term" (tagged (atom "Raise") tick)).toOption.map (fun r => r.answers.map Prod.snd) ==
    some [tagged (atom "Good") ok]
#guard (typed "Flag" (tagged (atom "Raise") tick)).toOption.isNone
#guard (typed "Term" (.apply "Ok" [tick]) (.take 0)).toOption.isNone
#guard (typed "Term" (tagged ok (atom "Good"))).toOption.isNone

private def targetAnswers := do
  let ⟨code,out⟩ ← (lowerLocal DataValues.library DataValues.document "RightFirst" []).toOption
  let asks (start final_ : Pattern) := out.reach Engine.RelationEnv.empty []
    (EvaluationMachineLowering.load code.layout "Term" start)
    (EvaluationMachineLowering.value code.layout "Term" final_) 100 48
  return [asks (pair tick (pair ok tick)) (pair ok (pair ok ok)),
          asks (envlp tick stuck) (envlp ok stuck),
          asks (pair tick stuck) (pair tick stuck),
          asks (.apply "Use" [pair ok stuck]) ok]

#guard targetAnswers == some [.yes,.yes,.no,.no]

#guard (do
  let ⟨code,out⟩ ← (lowerLocal DataValues.library DataValues.document "Mixed" []).toOption
  return out.reach Engine.RelationEnv.empty []
    (EvaluationMachineLowering.load code.layout "Term" (tagged (atom "Raise") tick))
    (EvaluationMachineLowering.value code.layout "Term" (tagged (atom "Good") ok)) 100 48) == some .yes

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Controls
