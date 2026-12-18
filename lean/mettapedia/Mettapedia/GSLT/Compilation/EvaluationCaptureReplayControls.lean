module

public import Mettapedia.GSLT.Compilation.EvaluationCaptureQueries
public meta import Mettapedia.GSLT.Compilation.EvaluationCaptureQueries
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Mettapedia.GSLT.Compilation.ModuleReachability
public meta import Mettapedia.GSLT.Compilation.ModuleReachability
public import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public meta import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public import Mettapedia.GSLT.Core.PrefixVerdicts
public meta import Mettapedia.GSLT.Core.PrefixVerdicts

/-! # Replaying open and repeated captures across two authored presentations -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout.Captures.Controls
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.StructuralValues
open LanguageDef.ModuleSource
section
open scoped LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/examples/evaluation/RelocatedCaptures.module" as Inputs
#module_roundtrip RelocatedCaptures
end

private def tr := Captures.transportLocal Inputs.library Inputs.document "Before" "Run" Inputs.library Inputs.document "After"
private def atom (h : String) := Pattern.apply h []
private def request (op : String) (x y : Pattern) := Pattern.apply op [.apply "Pair" [x,y]]
private def witnesses (ws : List Witness) := ws.map fun w => match w with | .rule i .. => some i | _ => none
private def env := Engine.RelationEnv.empty

private def evidence (answers : List (List Witness × Pattern)) := answers.mapM fun (entry : List Witness × Pattern) => do
  let (word,v) := entry
  let events ← word.mapM fun
    | Witness.rule i bs [] => some (i,bs)
    | _ => none
  return (events,v)

/-- Compare the native-order proof lists in the two Lean compilers by
replaying every source word in both directions. -/
private def checkWord (t : Pattern) (q : Control.AuthoredEvaluation.AnswerDemand := .all) (budget : Nat := 7) := do
  let info ← tr.toOption
  let p := info.layout
  let src := info.source.language
  let dst := info.target.language
  let u ← Layout.image (V := Control.TermView.ofPattern) p t
  let forward := info.source.askGuest env t budget q
  let target := info.target.askGuest env u budget q
  let move (one : List Witness × Pattern) := do
    return (← one.1.mapM (replay p src dst env),← Layout.image (V := Control.TermView.ofPattern) p one.2)
  let back (one : List Witness × Pattern) := do
    return (← one.1.mapM (replay (fun c => (p c).symm) dst src env),
      ← Layout.image (V := Control.TermView.ofPattern) (fun c => (p c).symm) one.2)
  let xs ← forward.answers.mapM move
  let ys ← target.answers.mapM back
  let copied ← evidence xs
  let original ← evidence ys
  return (some copied == evidence target.answers && some original == evidence forward.answers && forward.status == target.status,
    xs.map (fun (x : List Witness × Pattern) => witnesses x.1),target.status)

#guard checkWord (request "Pick" (atom "Tick") (atom "Note")) ==
    some (true,[[some 0,some 4],[some 1,some 4]],.exhausted)
#guard checkWord (request "Pick" (atom "Tick") (atom "Note")) .first ==
    some (true,[[some 0,some 4]],.satisfied)
#guard checkWord (request "Pick" (atom "Tick") (atom "Note")) .all 2 == some (true,[],.pending)
#guard checkWord (request "Same" (atom "Tick") (atom "Tick")) == some (true,[[some 2,some 4]],.exhausted)
#guard checkWord (request "Same" (atom "Tick") (atom "Ok")) == some (true,[],.exhausted)
#guard checkWord (request "Copy" (atom "Tick") (atom "Note")) == some (true,[[some 3,some 4,some 4]],.exhausted)
#guard checkWord (request "Pick" (.apply "Lam" [.lambda none (.bvar 0)]) (atom "Note")) ==
    some (true,[[some 0],[some 1]],.exhausted)
#guard checkWord (request "Pick" (.apply "Envelope" [atom "Tick",atom "Note"]) (atom "Note")) ==
    some (true,[[some 0,some 4],[some 1,some 4]],.exhausted)

private def replayedBindings := do
  let info ← tr.toOption
  let t := request "Pick" (atom "Ok") (atom "Note")
  let u ← Layout.image (V := Control.TermView.ofPattern) info.layout t
  let some ((w :: _),_) := (info.source.askGuest env t 4 .first).answers.head? | none
  let (new,z) ← replayAt info.layout info.source.language info.target.language env t u w
  let .rule _ bs [] := w | none
  let .rule _ ds [] := new | none
  let stale := checkStep env info.target.language u w
  let forged := Witness.rule 0 [("x",atom "Note")] []
  return (bs.map Prod.fst,ds.map Prod.fst,z == atom "Ok",stale.isNone,
    (replayAt info.layout info.source.language info.target.language env t u forged).isNone,
    (replayAt info.layout info.source.language info.target.language env t t w).isNone)

#guard replayedBindings == some (["y","x"],["x","y"],true,true,true,true)

/-- Two occurrences of the same abstraction may have different
display names. The permutation exchanges their order. The scoped rule
accepts both and may return different spellings. A literal rematch
requires canonical input for this repeated variable. -/
private def namedPair (other : Pattern) := do
  let info ← tr.toOption
  let left := Pattern.apply "Lam" [.lambda (some "u") (.bvar 0)]
  let right := Pattern.apply "Lam" [other]
  let t := request "Same" left right
  let u ← Layout.image (V := Control.TermView.ofPattern) info.layout t
  let a := info.source.language
  let b := info.target.language
  let r ← a.rewrites[2]?
  let s ← b.rewrites[2]?
  let [bs] := ReferenceStep.Inputs.schematic.matchLeft r t | return (false,false,false,false)
  let [ds] := ReferenceStep.Inputs.schematic.matchLeft s u | none
  let w := Witness.rule 2 bs []
  let w' := Witness.rule 2 ds []
  let out ← checkStep env a t w
  let result ← checkStep env b u w'
  let project := Correctness.BinderProjection.witness
  let (seen,z) ← replayAt info.layout a b env t.eraseBinderMetadata u.eraseBinderMetadata (project w)
  return (true, (replayAt info.layout a b env t u w).isNone,
    evidence [([seen],z)] == evidence [([project w'],result.eraseBinderMetadata)],
    !Layout.aligned (V := Control.TermView.ofPattern) info.layout out result &&
      Layout.aligned (V := Control.TermView.ofPattern) info.layout out.eraseBinderMetadata result.eraseBinderMetadata)

#guard namedPair (.lambda (some "v") (.bvar 0)) == some (true,true,true,true)
#guard namedPair (.lambda (some "u") (.bvar 0)) == some (true,false,true,false)
#guard namedPair (.lambda (some "u") (.fvar "u")) == some (false,false,false,false)

private def physical (side : String) := do
  let info ← tr.toOption
  let d := if side == "After" then {Inputs.document with strategies := [info.block]} else Inputs.document
  let p ← (compileLocal Inputs.library d "Run" (some side)).toOption
  let ⟨code,out⟩ ← (lowerLocal Inputs.library d "Run" [] (some side)).toOption
  let t := request "Pick" (atom "Ok") (atom "Note")
  let u ← if side == "Before" then some t else Layout.image (V := Control.TermView.ofPattern) info.layout t
  let cert := Physical.closedQuery p code out Inputs.library d (some side) [] .nominal "Term" u (atom "Ok")
  return (cert,out.reach env [] (EvaluationMachineLowering.load code.layout "Term" u)
    (EvaluationMachineLowering.value code.layout "Term" (atom "Ok")) 120 48)

#guard physical "Before" == some (true,.yes)
#guard physical "After" == some (true,.yes)

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Relayout.Captures.Controls
