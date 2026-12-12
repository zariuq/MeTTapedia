module

public import Mettapedia.GSLT.Compilation.EvaluationAddressedExecution
public meta import Mettapedia.GSLT.Compilation.EvaluationAddressedExecution
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public meta import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
public import Mettapedia.GSLT.Control.EvaluationAnswerDemand
public meta import Mettapedia.GSLT.Control.EvaluationAnswerDemand

/-! # Body and argument reads in the authored beta rule -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.CaptureControls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation.Examples (CallByValue.module cbv cbn)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Publication
open scoped LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/examples/evaluation/SharedLambdaBody.module"

private def lam (p : Pattern) := Pattern.apply "Lam" [.lambda none p]
private def app (f x : Pattern) := Pattern.apply "App" [f,x]
private def ok := Pattern.apply "Ok" []
private def idTerm := lam (.bvar 0)

private def step (text : String) (term : Pattern) : Option (List (Nat × List Nat × List (List Nat) × Pattern × Nat)) := do
  let p ← (compile [] CallByValue.module text).toOption
  let w ← p.load? [(.base "Term",term)]
  return (w.offers 0 (fun _ => true)).map (fun h => (h.ordinal,h.taken.2,h.reads.map Prod.snd,h.answer,h.state.knowledge.length))

private def rootReads : List (List Nat) := [[1,1,1,1],[1,2,1]]
#guard step cbv (app (lam (lam (.bvar 1))) idTerm) == some [(0,[],rootReads,lam idTerm,3)]
#guard step cbv (app (lam (lam (.bvar 0))) idTerm) == some [(0,[],rootReads,idTerm,3)]
#guard step cbn (app (lam ok) (app ok ok)) == some [(0,[],rootReads,ok,3)]
#guard step cbv (app (lam ok) (app ok ok)) == some []
#guard step cbn (app (app idTerm idTerm) ok) ==
  some [(0,[1,1],rootReads.map (fun path => [1,1] ++ path),app idTerm ok,3)]

private def answers (text : String) (term : Pattern) (rounds : Nat) :
    Option (Control.AuthoredEvaluation.AnswerResult Pattern) := do
  let p ← (compile [] CallByValue.module text).toOption
  let w ← p.load? [(.base "Term",term)]
  return w.ask 0 (fun _ => true) .all rounds

private def ignored := app (lam ok) (app ok ok)
private def self := lam (app (.bvar 0) (.bvar 0))
#guard answers cbv ignored 3 == some ⟨[],.exhausted⟩
#guard answers cbn ignored 3 == some ⟨[ok],.exhausted⟩
#guard answers cbv (app self self) 4 == some ⟨[],.pending⟩
#guard answers cbv (app (lam (lam (.bvar 1))) idTerm) 2 == some ⟨[lam idTerm],.exhausted⟩

private def checks : Option (List Bool) := do
  let p ← (compile [] SharedLambdaBody.module "(evaluation (values \"Lam\" \"Ok\"))").toOption
  let yes := Pattern.apply "Agree" [idTerm,idTerm,ok]
  let no := Pattern.apply "Agree" [idTerm,lam ok,ok]
  let w ← p.load? [(.base "Term",yes),(.base "Term",no)]
  let allow : Write Nat → Bool := fun _ => true
  let denyRoot : Write Nat → Bool := fun | .put (_,p) _ => !p.isEmpty | _ => false
  let hits := w.advance 0 allow
  return [p.rows.map (fun r => r.plan.route) == [.captureSubstitution,.captureSubstitution],
    hits.map (fun x => x.1.ordinal) == [0,1], hits.all (fun e => e.1.answer == ok && e.1.reads.length == 3 &&
      e.2.knowledge.length == 4 && e.2.objects[1]? == some (.base "Term",no)),
    w.ask 0 allow .all 2 == ⟨[ok,ok],.exhausted⟩, w.ask 0 allow .first 2 == ⟨[ok],.satisfied⟩,
    w.ask 0 allow .all 1 == ⟨[],.pending⟩, (w.offers 1 allow).isEmpty, (w.offers 0 denyRoot).isEmpty]
#guard checks == some (List.replicate 8 true)

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.CaptureControls
