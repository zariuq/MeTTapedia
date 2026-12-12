module

public import Mettapedia.GSLT.Compilation.EvaluationStoredAnswerOrder
public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationControls
public import Mettapedia.GSLT.Compilation.EvaluationWireHeapReadback
public import Mettapedia.GSLT.Compilation.EvaluationWirePermission
public meta import Mettapedia.GSLT.Compilation.EvaluationStoredEquationControls
public meta import Mettapedia.GSLT.Compilation.EvaluationStoredSearch
public meta import Mettapedia.GSLT.Compilation.EvaluationWirePermission
public meta import Mettapedia.GSLT.Compilation.EvaluationStoredAnswerOrder
public meta import Mettapedia.GSLT.Compilation.EvaluationWireHeapReadback

/-! # The public evaluator, the installed heap and the path written by its stored rule -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationWirePaths.StoredEntryControls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Algorithms.Compression.FramedTree (encode)
private def strategy := "(evaluation (values \"Done\") (strict \"LeftFirst\" 0 1) (strict \"RightFirst\" 1 0))"
private def atom (name : String) : Pattern := .apply name []
private def pair (head a b : String) : Pattern := .apply head [atom a,atom b]

private def trial (head : String) : Option (List Nat × Pattern × Nat × Bool × Bool) := do
  let (p,w) ← prepareStored? [] OppositeOrders.PortOrders.module strategy "Term" [] .nominal (pair head "Work" "Work")
  let o := p.machine.language.rewrites.length
  let [r] := issueAt p.machine (directory p.machine) w o | none
  let dst ← w.values.findIdx? (fun x => encode x == encode (wire r.answer))
  let out ← commitHandle? p.machine (directory p.machine) w o r dst (fun _ => true)
  let result ← (out.sees o).bind readWire
  let wrongValue := (commitHandle? p.machine (directory p.machine) w o r (w.roots.target o) (fun _ => true)).isNone
  let denied := (commitHandle? p.machine (directory p.machine) w o r dst (fun _ => false)).isNone
  return (r.path,result,out.heap.length - w.heap.length,wrongValue,denied)

#guard trial "LeftFirst" == some ([0],pair "LeftFirst" "Done" "Work",2,true,true)
#guard trial "RightFirst" == some ([1],pair "RightFirst" "Work" "Done",3,true,true)
#guard (prepareStored? [] OppositeOrders.PortOrders.module strategy "Term" [] .nominal (atom "Unknown")).isNone

private def twoContractions (head : String) : Option (List Pattern) := do
  let (p,w) ← prepareStored? [] OppositeOrders.PortOrders.module strategy "Term" [] .nominal (pair head "Work" "Work")
  return explore p.machine (directory p.machine) p.machine.language.rewrites.length 2 (w,[])

#guard twoContractions "LeftFirst" == some [pair "LeftFirst" "Work" "Work",pair "LeftFirst" "Done" "Work",pair "LeftFirst" "Done" "Done"]
#guard twoContractions "RightFirst" == some [pair "RightFirst" "Work" "Work",pair "RightFirst" "Work" "Done",pair "RightFirst" "Done" "Done"]

open EvaluationStoredEquation.Controls (machine input result)
#guard explore machine (directory machine) 2 1 (loadProgram machine [input],[]) == [input,result,result]

private def duplicateQuery (request : Control.AuthoredEvaluation.AnswerDemand) (rounds : Nat) :=
  observeAnswers machine (directory machine) 2 (fun p => if p = result then some p else none)
    (loadProgram machine [input],[]) request rounds

#guard duplicateQuery .all 1 == ⟨[],.pending⟩
#guard duplicateQuery .first 2 == ⟨[result],.satisfied⟩
#guard duplicateQuery (.take 2) 2 == ⟨[result,result],.satisfied⟩
#guard duplicateQuery .all 2 == ⟨[result,result],.exhausted⟩

private def publicReport (s : Pattern) (rounds : Nat) :=
  askStored? [] OppositeOrders.PortOrders.module strategy "Term" [] .nominal s .all rounds some

#guard publicReport (atom "Work") 1 == some ⟨[],.pending⟩
#guard publicReport (atom "Work") 2 == some ⟨[.value (atom "Done")],.exhausted⟩
#guard publicReport (atom "Stuck") 1 == some ⟨[.unmatched (atom "Stuck")],.exhausted⟩
#guard (publicReport (atom "Unknown") 2).isNone

end Mettapedia.GSLT.Compilation.EvaluationWirePaths.StoredEntryControls
