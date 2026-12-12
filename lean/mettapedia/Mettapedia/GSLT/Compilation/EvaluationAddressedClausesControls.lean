module

public import Mettapedia.GSLT.Compilation.EvaluationAddressedExecution
public import Mettapedia.GSLT.Compilation.EvaluationAddressedCoverage
public import Mettapedia.GSLT.Compilation.EvaluationAddressedSource
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

import all Mettapedia.GSLT.Compilation.EvaluationAddressedExecution
import all Mettapedia.GSLT.Compilation.EvaluationAddressedCoverage
import all Mettapedia.GSLT.Compilation.EvaluationAddressedSource
import all Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
public import Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
public meta import Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRefusals
public meta import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRefusals
public meta import Mettapedia.GSLT.Compilation.EvaluationAddressedExecution
public meta import Mettapedia.GSLT.Compilation.EvaluationAddressedCoverage
public meta import Mettapedia.GSLT.Compilation.EvaluationAddressedSource
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
@[expose] public section

/-! # Mixed rule placements in one public evaluation session -/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Publication
local instance : DecidableEq Mettapedia.Algorithms.Compression.FramedTree.Tree :=
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains.Interchange.Ground.structuralEq
open scoped LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/examples/evaluation/MixedRulePlacements.module"

#module_file "../../../../../metta/gslt/examples/evaluation/FairAlternatives.module"
#module_file "../../../../../metta/gslt/examples/evaluation/ShortCircuit.module"

#module_file "../../../../../metta/gslt/examples/evaluation/CallByValue.module"
#module_file "../../../../../metta/gslt/examples/evaluation/RecursiveSteps.module"

private def strategy := "(evaluation (values \"A\" \"B\" \"Result\" \"Under\") (strict \"Pair\" 0 1))"
private def atom (n : String) := Pattern.apply n []
private def start (x : Pattern) := Pattern.apply "Start" [x]
private def result (x : Pattern) := Pattern.apply "Result" [x]
private def pair (x y : Pattern) := Pattern.apply "Pair" [x,y]

private def actions (x : Pattern) : Option (List Route × List (Nat × List Nat × List (List Nat) × Pattern × Nat)) := do
  let p ← (compile [] MixedRulePlacements.module strategy).toOption
  let input := pair (start x) (start (atom "A"))
  let w ← p.load? [(.base "Term",input),(.base "Term",input)]
  let moves := w.advance 0 (fun _ => true)
  let info := moves.map fun (entry : Hit Nat × Session p) => (entry.1.ordinal, entry.1.taken.2, entry.1.reads.map Prod.snd, entry.1.answer, entry.2.knowledge.length)
  return (p.rows.map (fun r => r.plan.route),info)

private def routes := [Route.literal,.scoped,.firstOrder,.literal,.scoped]

private def expected (ordinal : Nat) (reads : List (List Nat)) (value : Pattern) :=
  (ordinal,[1,1],reads,pair (result value) (start (atom "A")),1 + reads.length)

#guard actions (atom "A") == some (routes, [
  expected 0 [] (atom "A"), expected 1 [[1,1,1,1]] (atom "A"), expected 2 [] (atom "A")])
#guard actions (atom "B") == some (routes, [
  expected 1 [[1,1,1,1]] (atom "B"), expected 2 [] (atom "A"), expected 3 [] (atom "B")])

private def checks : Option (List Bool) := do
  let p ← (compile [] MixedRulePlacements.module strategy).toOption
  let input := start (atom "B")
  let w ← p.load? [(.base "Term", input),(.base "Term", input)]
  let allow : Write Nat → Bool := fun _ => true
  let onlyOther : Write Nat → Bool := fun
    | .put (o,_) _ => o == 1
    | _ => false
  let moves := w.advance 0 allow
  let a := result (atom "A")
  let b := result (atom "B")
  let body := Pattern.apply "Under" [.lambda none (.bvar 0)]
  let scope ← p.load? [(.base "Term",pair body (atom "B"))]
  let [scopedHit] := scope.offers 0 allow | none
  let held := w.store.label 1
  let stale : Session p := {w with objects := [(.base "Term",start (atom "A"))]}
  return [
    moves.map (fun entry => entry.1.ordinal) == [1,2,3],
    moves.all (fun (_,later) => decide (later.store.label 1 = held) && later.objects[1]? == some (.base "Term",input)),
    w.ask 0 allow .first 2 == ⟨[b],.satisfied⟩,
    w.ask 0 allow (.take 2) 2 == ⟨[b,a],.satisfied⟩,
    w.ask 0 allow .all 2 == ⟨[b,a,b],.exhausted⟩,
    w.ask 0 allow .all 1 == ⟨[],.pending⟩,
    (w.offers 0 onlyOther).isEmpty, (w.offers 1 onlyOther).length == 3,
    (stale.offers 0 allow).isEmpty, scopedHit.ordinal == 4, scopedHit.answer == body,
    scopedHit.reads.length == 1]
#guard checks == some (List.replicate 12 true)

private def fair : Option (List Bool) := do
  let p ← (compile [] FairAlternatives.module "(evaluation (values \"Answer\"))").toOption
  let w ← p.load? [(.base "Goal",atom "Start")]
  let allow : Write Nat → Bool := fun _ => true
  let answer := atom "Answer"
  return [(w.offers 0 allow).map (·.ordinal) == [0,1,2], w.ask 0 allow .first 2 == ⟨[answer],.satisfied⟩,
    w.ask 0 allow (.take 2) 2 == ⟨[answer,answer],.satisfied⟩,
    w.ask 0 allow .all 5 == ⟨[answer,answer],.pending⟩]
#guard fair == some [true,true,true,true]

private def andRun (order : String) : Option (List (Nat × Pattern) × List Pattern) := do
  let text := "(evaluation (values \"True\" \"False\" \"Boom\") (strict \"And\" " ++ order ++ "))"
  let p ← (compile [] ShortCircuit.module text).toOption
  let w ← p.load? [(.base "Exp",.apply "And" [atom "False",atom "Loop"])]
  let allow : Write Nat → Bool := fun _ => true
  return ((w.offers 0 allow).map (fun h => (h.ordinal,h.answer)), (w.ask 0 allow .all 3).answers)
#guard andRun "0" == some ([(1,atom "False")],[atom "False"])
#guard andRun "0 1" == some ([(2,.apply "And" [atom "False",atom "Boom"])],[atom "False"])

private def issues (m : LanguageDef.ModuleSource.Module) :=
  (ModuleProgram.read [] m).toOption.map (fun entry => admissionIssues (EvaluationAuthoredScopedRule.effective entry.language))

#guard issues MixedRulePlacements.module == some []
#guard issues CallByValue.module == some []
#guard issues RecursiveSteps.module == some []

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses.Controls

end
