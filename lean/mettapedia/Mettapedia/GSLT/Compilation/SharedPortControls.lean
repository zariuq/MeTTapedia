module

public import Mettapedia.GSLT.Compilation.SharedPortReceipts
public import Mettapedia.GSLT.Compilation.SharedIndexedPorts
public import Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls
public import Mettapedia.GSLT.Control.EvaluationObservationControls
public import Mettapedia.GSLT.Compilation.EvaluationSortedQueries
public meta import Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls
public meta import Mettapedia.GSLT.Core.PrefixVerdicts
public meta import Mettapedia.GSLT.Compilation.SharedPortReceipts
public meta import Mettapedia.GSLT.Compilation.SharedIndexedPorts
public meta import Mettapedia.GSLT.Control.EvaluationObservationControls
public meta import Mettapedia.GSLT.Compilation.EvaluationSortedQueries
-- kernel decide of the shared-port batch reaches these upstream bodies (hash-map memo, string order, Nat.repr, Nat.land, min/max factories)
import all Init.Data.ByteArray.Lex
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Bootstrap
import all Std.Data.DHashMap.Basic
-- kernel decide of the shared-port batch also reaches the hash-map internals
import all Init.Data.Nat.Power2.Basic
import all Init.Prelude
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Index

/-! # Shared nodes with different permissions, witnesses and provider revisions -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness stepsAt)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Control.QueryOccurrences (Fact Call provider)
open EvaluationMetagraphValues (tag tree term?)
open Control.AuthoredEvaluation.Examples (node)
open Mettapedia.GSLT.Control.AuthoredEvaluation (eagerAnd scan)
open Mettapedia.GSLT.Compilation.IndexedQueryWitnessControls (model lang facts)

protected def both (left right : Pattern) := Pattern.apply "And" [left,right]
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls (both)
protected def loop := node "Loop"
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls (loop)
protected def off_ := node "False"
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls (off_)
protected def boom := node "Boom"
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls (boom)
protected def start := node "Start"
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls (start)
protected def vals := [tree loop,tree off_,tree (both off_ loop),tree (both loop loop),tree start]
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls (vals)
protected def heap : Heap := [.node (tag "Loop") [],.node (tag "False") [],.node (tag "And") [1,0],
  .node (tag "And") [0,0],.node (tag "Start") []]
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls (heap)

protected def world : World Nat where
  heap := heap
  values := vals
  layout := ((((Layout.empty.push (r := .node (tag "Loop") []) (v := tree loop) rfl).push
    (r := .node (tag "False") []) (v := tree off_) rfl).push (r := .node (tag "And") [1,0]) (v := tree (both off_ loop)) rfl).push
    (r := .node (tag "And") [0,0]) (v := tree (both loop loop)) rfl).push
    (r := .node (tag "Start") []) (v := tree start) rfl
  roots := ⟨{0,1,2,3,4},fun o => if o = 0 then 2 else if o = 1 then 3 else 4⟩
  valid := by intro o _; dsimp [vals]; split <;> (try split) <;> decide
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls (world)

theorem physical_alias :
    follow? world.heap (world.roots.target 0) [1] = some 0 ∧
    follow? world.heap (world.roots.target 1) [0] = some 0 ∧
    follow? world.heap (world.roots.target 1) [1] = some 0 := by decide +kernel

protected def sharedRequests : List (Nat × Path) := [(0,[1]),(1,[1]),(1,[0]),(0,[1])]
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls (sharedRequests)
protected def armReads :=
  let cache := Memo.empty (candidates eagerAnd.language RelationEnv.empty) world.values
  let (out,after) := batch eagerAnd world sharedRequests cache
  (out.map (fun (e : (Nat × Path) × Witness × Tree) => (e.1,term? e.2.2)),after.entries.size)
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls (armReads)

/-- The three physical ports alias the very same node. The same candidate
changes a different enclosing value at each allowed occurrence. -/
theorem different_permissions : armReads =
    ([((0,[1]),some (both off_ boom)),((1,[0]),some (both boom loop)),((0,[1]),some (both off_ boom))],1) := by
  decide +kernel

private def ruleIndex : Witness → Option Nat
  | .rule i _ _ => some i
  | _ => none
private def duplicated :=
  let c := Memo.empty (candidates scan.language RelationEnv.empty) world.values
  let (out,after) := batch scan world [(2,[]),(3,[])] c
  (out.map (fun (e : (Nat × Path) × Witness × Tree) => (e.1.1,ruleIndex e.2.1,term? e.2.2)),after.entries.size)

#guard duplicated = ([(2,some 0,some (node "Spin")),(2,some 1,some (node "Answer")),(2,some 2,some (node "Answer")),
  (3,some 0,some (node "Spin")),(3,some 1,some (node "Answer")),(3,some 2,some (node "Answer"))],1)

protected def unrelated : Fact := ⟨"other",[node "Red"]⟩
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls (unrelated)
protected def receipt (rows : List Fact) := Receipt.capture (provider rows) lang 1 start
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls (receipt)

/-- Adding an unrelated fact retains the ordered ordinary answers.
An empty read, a duplicate removed from a table and a reordering of
two distinct rows all discriminate provider revisions. -/
theorem reads_and_misses :
    (receipt facts).current (provider (unrelated::facts)) = true ∧
    (receipt []).current (provider facts) = false ∧
    (receipt facts).current (provider (facts.take 2)) = false ∧
    (receipt facts).current (provider (facts.drop 1 ++ facts.take 1)) = false := by decide +kernel

private def restored (rows : List Fact) (handle : Nat) :=
  let env := provider rows
  let initial := Memo.empty (candidates lang env) world.values
  (Memo.restore? env initial handle (receipt facts)).map fun c =>
    let (result,final_) := atPort model env world 2 [] c
    (result.length,final_.entries.size)

#guard restored (unrelated::facts) 4 = some (3,1)
#guard restored facts 0 = none
#guard restored (facts.take 2) 4 = none

/-- A new arena may assign the same integer handle to a different
term. The provider can be unchanged in this example. -/
theorem handle_reused_in_other_arena :
    let env := provider facts
    let later := vals.take 4 ++ [tree loop]
    (Memo.restore? env (Memo.empty (candidates lang env) later) 4 (receipt facts)).isNone = true ∧
    (candidates lang env (tree start)).length = 3 ∧ (candidates lang env (tree loop)).isEmpty = true := by
  decide +kernel

protected def calls (_ : Nat) : List Call := [("sample",[.fvar "c"])]
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls (calls)
/-- A new trailing unrelated fact leaves the existing positions intact.
Prepending that same fact changes the indexed observer's answer. -/
theorem ordinal_checks :
    numberedCheck facts (facts ++ [unrelated]) lang calls start = true ∧
    numberedCheck facts (unrelated::facts) lang calls start = false := by decide +kernel

private def moveIndexed (new_ : List Fact) :=
  let prior := ((Memo.empty (indexedCandidates facts lang calls) world.values).fetch 4).2
  let now := Memo.empty (indexedCandidates new_ lang calls) world.values
  ((Memo.reuseNumbered? facts new_ prior now 4).map fun c => (c.fetch 4).1.map (fun e => e.1.1))

#guard moveIndexed (unrelated::facts) = none
#guard moveIndexed (facts ++ [unrelated]) = some [[0,0],[0,1],[0,2]]

protected def indexed (rows : List Fact) :=
  let c := Memo.empty (indexedCandidates rows lang calls) world.values
  let (word,final_) := batch model world [(2,[]),(3,[])] c
  (word.map (fun (e : (Nat × Path) × FactWitness × Tree) => (e.1.1,e.2.1.1)),final_.entries.size)
open Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls (indexed)

private def indexedWord (rows : List Fact) :=
  let here := replaceResults (tree start) [] (indexedCandidates rows lang calls (tree start))
  let output := here.map (fun x => (((2 : Nat),([] : Path)),x)) ++ here.map (fun x => (((3 : Nat),([] : Path)),x))
  (output.map (fun e => (e.1.1,e.2.1.1)),1)

private theorem indexed_word (rows : List Fact) : indexed rows = indexedWord rows := by
  have pick : selected model.spec.declaration start = some ([],start) :=
    selected_root model start ((Control.Declaration.ready_iff (d := model.spec.declaration) (t := start)).mpr (by decide_cbv)) (by decide_cbv)
  have h := shared_root_batch model world 2 3 start 4 rfl rfl pick rfl rfl rfl (indexedCandidates rows lang calls)
  dsimp only [indexed,indexedWord]
  rw [h.1,h.2]

/-- The two equal blue facts have different physical ordinals. Inserting a
fact before them shifts every ordinal, even when the ordinary receipt
continues to validate the answers. -/
theorem visible_fact_positions :
    indexed facts = ([(2,[0,0]),(2,[0,1]),(2,[0,2]),(3,[0,0]),(3,[0,1]),(3,[0,2])],1) ∧
    indexed (unrelated::facts) = ([(2,[0,1]),(2,[0,2]),(2,[0,3]),(3,[0,1]),(3,[0,2]),(3,[0,3])],1) := by
  rw [indexed_word,indexed_word]
  constructor <;> decide +kernel

/-- The two public declarations have the same final Boolean result.
The graph still exposes which operand effect the declaration permits. -/
private def publicRun (strategy : String) := do
  let p ← EvaluationMachineLowering.SortedExecution.prepare? [] Control.AuthoredEvaluation.Examples.ShortCircuit.module strategy "Exp" []
  let initial := both off_ loop
  let rows := (batch p.machine world [(0,[1]),(0,[])] (Memo.empty (candidates p.machine.language RelationEnv.empty) world.values)).1
  let value := p.out.target.reach RelationEnv.empty [] (EvaluationMachineLowering.load p.out.code.layout "Exp" initial)
    (EvaluationMachineLowering.value p.out.code.layout "Exp" off_) 16 15
  return (rows.map (fun (e : (Nat × Path) × Witness × Tree) => (e.1.2,term? e.2.2)),value)

#guard publicRun Control.AuthoredEvaluation.Examples.eager = some ([([1],some (both off_ boom))],.yes)
#guard publicRun Control.AuthoredEvaluation.Examples.short = some ([([],some off_)],.yes)

end Mettapedia.GSLT.Compilation.PositionedEvaluation.SharedControls
