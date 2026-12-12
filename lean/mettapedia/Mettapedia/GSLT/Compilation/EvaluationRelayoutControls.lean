module

public import Mettapedia.GSLT.Compilation.EvaluationRelayoutOrder
public meta import Mettapedia.GSLT.Compilation.EvaluationRelayoutOrder
public import Mettapedia.GSLT.Compilation.EvaluationStructuralLowering
public meta import Mettapedia.GSLT.Compilation.EvaluationStructuralLowering
public import Mettapedia.GSLT.Compilation.ModuleReachability
public meta import Mettapedia.GSLT.Compilation.ModuleReachability
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public meta import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public import Mettapedia.GSLT.Core.PrefixVerdicts
public meta import Mettapedia.GSLT.Core.PrefixVerdicts
public import Mettapedia.GSLT.Control.StructuralFieldLayout
public meta import Mettapedia.GSLT.Control.StructuralFieldLayout

/-! # Rebinding recursive values on two authored layouts

Both presentations exchange the fields of Pair and Envelope. Each test
executes the computed block. Separate declarations in the fixture give
the expected printable output to the native implementation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout.Controls
open Mettapedia.OSLF.MeTTaIL Syntax
open Control.AuthoredEvaluation.Named
open LanguageDef.ModuleSource
section
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/examples/evaluation/RelocatedFields.module" as Relocated
#module_roundtrip RelocatedFields
end

private def language (side : String) := do
  let some src := Relocated.document.atTheory (some side) | throw "missing local theory"
  (elaborate Relocated.library src).mapError reprStr

private def transfer (key : String) := transportLocal Relocated.library Relocated.document "Before" key
    Relocated.library Relocated.document "After"

private def transported (key : String) := (transfer key).map Transfer.block

private def agrees (key : String) := do
  let after ← (transported key).toOption
  let written ← (selectStrategy Relocated.document.strategies "After" key).toOption
  let back ← (transportBlock "After" "Before" (← (language "After").toOption) (← (language "Before").toOption) after).toOption
  let original ← (selectStrategy Relocated.document.strategies "Before" key).toOption
  return after == written && back == original

#guard agrees "ByName" == some true
#guard agrees "ByFocus" == some true

private def doc (key side : String) : Except String Document := do
  let block ← if side = "After" then transported key
              else (selectStrategy Relocated.document.strategies side key).mapError reprStr
  return { Relocated.document with strategies := [block] }

private def input (side : String) (payload annotation right : Pattern) := Id.run do
  if side = "Before" then return Pattern.apply "Pair" [.apply "Envelope" [payload,annotation],right]
  return Pattern.apply "Pair" [right,.apply "Envelope" [annotation,payload]]

private def atom (h : String) := Pattern.apply h []

private def results (key side : String) (demand : Control.AuthoredEvaluation.AnswerDemand := .all) (budget : Nat := 4) := do
  let d ← (doc key side).toOption
  let term := input side (atom "Tick") (atom "Stuck") (atom "Tock")
  let expected := input side (atom "Ok") (atom "Stuck") (atom "Ok")
  let reply ← (askAt .guestContraction Relocated.library d key Engine.RelationEnv.empty
    LanguageDef.WellSorted.FreeTypeContext.empty [] (.base "Term") term budget demand (some side)).toOption
  return (reply.answers.map (fun (word,value) =>
    ((word : List ReferenceStep.Witness).map (fun (e : ReferenceStep.Witness) => match e with | ReferenceStep.Witness.rule i .. => some i | _ => none),value == expected)),reply.status)

#guard results "ByName" "Before" == some ([([some 2,some 0],true),([some 2,some 1],true)],.exhausted)
#guard results "ByName" "After" == results "ByName" "Before"
#guard results "ByFocus" "Before" == some ([([some 0,some 2],true),([some 1,some 2],true)],.exhausted)
#guard results "ByFocus" "After" == results "ByFocus" "Before"

#guard results "ByName" "After" .first == some ([([some 2,some 0],true)],.satisfied)
#guard results "ByFocus" "After" (.take 2) == some ([([some 0,some 2],true),([some 1,some 2],true)],.satisfied)
#guard results "ByFocus" "After" .all 2 == some ([],.pending)
#guard results "ByFocus" "After" (.take 0) 0 == some ([],.satisfied)

private def physical (key side : String) := do
  let d ← (doc key side).toOption
  let ⟨p,out⟩ ← (lowerLocal Relocated.library d key [] (some side)).toOption
  let check (v note : String) := out.reach Engine.RelationEnv.empty []
    (EvaluationMachineLowering.load p.layout "Term" (input side (atom v) (atom note) (atom "Tock")))
    (EvaluationMachineLowering.value p.layout "Term" (input side (atom "Ok") (atom note) (atom "Ok"))) 120 48
  return [check "Tick" "Stuck",check "Stuck" "Tick"]

#guard physical "ByName" "After" == some [.yes,.no]
#guard physical "ByFocus" "After" == some [.yes,.no]

private def qualified (key side : String) := do
  let d ← (doc key side).toOption
  let p ← (compileLocal Relocated.library d key (some side)).toOption
  let ⟨code,out⟩ ← (lowerLocal Relocated.library d key [] (some side)).toOption
  let start := input side (atom "Tick") (atom "Stuck") (atom "Tock")
  let stop := input side (atom "Ok") (atom "Stuck") (atom "Ok")
  return Physical.closedQuery p code out Relocated.library d (some side) [] .nominal "Term" start stop

#guard ["ByName","ByFocus"].all (fun key =>
  ["Before","After"].all (fun side => qualified key side == some true))

private def stale := do
  let l ← (language "After").toOption
  let b ← (selectStrategy Relocated.document.strategies "Before" "ByName").toOption
  let old := StrategyBlock.ofPatterns b.label "After" b.patterns b.directives
  let bad ← (readCode "After" l old).toOption
  let wrong := StrategyBlock.ofPatterns b.label "After" b.patterns (.seq [("Envelope",["annotation"]),("Pair",["right","left"])])
  let p ← (compile l (← (readCode "After" l wrong).toOption)).toOption
  let answers := p.askGuest Engine.RelationEnv.empty (input "After" (atom "Tick") (atom "Stuck") (atom "Tock")) 4 .all
  return ((bad.checkOrders l).toOption.isNone, answers.answers.isEmpty, answers.status)

#guard stale == some (true,true,.exhausted)
#guard (inferFields [.simple "payload" (.base "Term")] [.simple "payload" (.base "Flag")]).isNone
#guard (inferFields [.simple "payload" (.base "Term")] [.abstraction "payload" (.base "Term")]).isNone
private def p := TermParam.simple "payload" (.base "Term")
private def a := TermParam.simple "annotation" (.base "Term")
#guard (inferFields [p,p,a] [a,p,p]).isNone
#guard (inferFields [p,p,a] [p,p,a]).isSome

private def literalChecks (key : String) := do
  let tr ← (transfer key).toOption
  let permutation := slots tr.source.language tr.target.language
  let x := input "Before" (atom "Ok") (atom "Stuck") (atom "Ok")
  let y := input "After" (atom "Ok") (atom "Stuck") (atom "Ok")
  let wrong := input "After" (atom "Stuck") (atom "Ok") (atom "Ok")
  let isValue := Control.StructuralValues.recognizes (V := Control.TermView.ofPattern)
  let src := tr.source.language
  let dst := tr.target.language
  let some sourceRule := src.rewrites.getLast? | none
  let some translated := dst.rewrites.getLast? | none
  let staleLeft := { dst with rewrites := dst.rewrites.dropLast ++ [{translated with left := sourceRule.left}] }
  let staleRight := { dst with rewrites := dst.rewrites.dropLast ++ [{translated with right := sourceRule.right}] }
  return (Control.StructuralValues.Layout.aligned permutation x y,
    Control.StructuralValues.Layout.aligned permutation x wrong,
    isValue tr.source.code.fields x,isValue tr.target.code.fields y,isValue tr.target.code.fields wrong,
    groundTable permutation src staleLeft,groundTable permutation src staleRight,
    groundTable permutation src {dst with rewrites := dst.rewrites.dropLast})

#guard literalChecks "ByName" == some (true,false,true,true,false,false,false,false)
#guard literalChecks "ByFocus" == some (true,false,true,true,false,false,false,false)

/-- Two open rule patterns read the same named arguments and yield the
same result. Their reference witnesses expose the order of the captures. -/
private def capturedWords := do
  let tr ← (transfer "ByName").toOption
  let left := tr.source
  let right := tr.target
  let pair (x y : Pattern) := Pattern.apply "Pair" [x,y]
  let wrap (x : Pattern) := Pattern.apply "Unpack" [x]
  let rule (x y : String) : RewriteRule :=
    { name := "First", typeContext := [("x",.base "Term"),("y",.base "Term")], premises := [],
      left := wrap (pair (.fvar x) (.fvar y)), right := .fvar "x" }
  let a := {left.language with rewrites := [rule "x" "y"]}
  let b := {right.language with rewrites := [rule "y" "x"]}
  let p ← (compile a left.code).toOption
  let dst ← (compile b right.code).toOption
  let t := wrap (pair (atom "Ok") (atom "Stuck"))
  let u := wrap (pair (atom "Stuck") (atom "Ok"))
  let [([w],v)] := (p.askGuest Engine.RelationEnv.empty t 3 .all).answers | none
  let [([w'],v')] := (dst.askGuest Engine.RelationEnv.empty u 3 .all).answers | none
  let .rule 0 bs [] := w | none
  let .rule 0 cs [] := w' | none
  return (v == atom "Ok" && v' == v,bs.map Prod.fst,cs.map Prod.fst,
    (ReferenceStep.checkStep Engine.RelationEnv.empty b u w).isNone,
    groundTable (slots a b) a b)

#guard capturedWords == some (true,["y","x"],["x","y"],true,false)

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout.Controls
