module

public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedSession
public import Mettapedia.GSLT.Control.EvaluationAnswerDemand

/-! # Ordered answer requests on the live scoped evaluator

Each branch keeps its own physical state and accumulated knowledge.
One answer occurrence is reported for each derivation ending at a value.
The existing fair breadth-first query supplies first, k and all answers
and reports a pending frontier if exploration runs out of budget.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.MeTTaIL.Syntax
open Control.AuthoredEvaluation (AnswerDemand AnswerResult)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Publication (Write)
local instance : DecidableEq Mettapedia.Algorithms.Compression.FramedTree.Tree := RuleDomains.Interchange.Ground.structuralEq
variable {p : Compiled}

def Session.next (o : Nat) (can : Write Nat → Bool) (w : Session p) := (w.advance o can).map Prod.snd

/-- Report a source value only while its occurrence, encoding and knowledge
agree with the live store. Both scoped and mixed machines use this observer. -/
def WorldObjects.valueAt? (language : LanguageDef.Source) (spec : Control.AuthoredEvaluation.Spec) (table : List Nat) (objects : Inputs)
    (store : Publication.Store Nat) (knowledge : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.EquationStore Mettapedia.Algorithms.Compression.FramedTree.Tree) (o : Nat) : Option Pattern := do
  let (sort,s) ← objects[o]?
  guard (spec.declaration.isValue s)
  let t ← WorldObjects.object? (effective language) sort s
  guard (o ∈ store.live ∧ consistent? knowledge = true ∧ store.label o = WorldObjects.tree table t)
  return s

abbrev WorldObjects.value? (m : Control.AuthoredEvaluation.Machine) := WorldObjects.valueAt? m.language m.spec

def Session.value? (o : Nat) (w : Session p) : Option Pattern :=
  WorldObjects.value? p.machine w.table w.objects w.store w.knowledge o

def Session.ask (w : Session p) (o : Nat) (can : Write Nat → Bool) (request : AnswerDemand) (rounds : Nat) :
    AnswerResult Pattern := AnswerDemand.run (Session.next o can) (Session.value? o) rounds [w] request

theorem Session.ask_exact (w : Session p) (o : Nat) (can : Write Nat → Bool) (request : AnswerDemand) (rounds : Nat) :
    w.ask o can request rounds = request.observe
      (Mettapedia.GSLT.Control.FairOccurrenceEnumeration.prefixAnswers (Session.next o can) (Session.value? o) [w] rounds)
      (Mettapedia.GSLT.Control.FairOccurrenceEnumeration.status (Session.next o can) [w] rounds) :=
  AnswerDemand.run_exact ..

end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
