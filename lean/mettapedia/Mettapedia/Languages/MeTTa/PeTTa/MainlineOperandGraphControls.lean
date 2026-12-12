module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandGraph
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraphControls
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineRetainedGraphControls
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandGraph

/-! Source operand prefixes feeding the live reduction scheduler. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandGraphControls

open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceSignature (atom var predicate call compound list)
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open MainlineGraphReduceControls (callable encoding memory)
open MainlineGraphSourceControls (Value sourceWorld view)
open MainlineGraphResolutionControls (defaultHook)
open MainlineRetainedGraph (ReadRegistry)
open MainlineRetainedGraphControls (Pause Observation Outcome Seen Ending emit sourceWindow graphWindow observe)
open MainlineOperandGraph (PendingReduce Schedule)

def machine (registry : ReadRegistry) : Schedule Pause Observation :=
  ⟨encoding, registry, emit, sourceWindow, graphWindow, 180, 220, 48⟩

def run (program : SourceSignature.Program) (registry : ReadRegistry) (form : PendingReduce)
    (demand : Nat := 10) : Outcome :=
  let starting := sourceWorld (defaultHook :: program) (memory #[])
  observe (MainlineOperandGraph.runLate (machine registry) form) ⟨starting, 0⟩ demand

def headVar : SourceSignature.Term := var "Head" 0
def argumentVar : SourceSignature.Term := var "Argument" 1
def outputVar : SourceSignature.Term := var "Output" 2

def mark (text : String) : SourceSignature.Goal := call "format" [atom text, .const .nil]

def chooseOld : SourceSignature.Clause :=
  ⟨predicate "choose" [atom "old"], .succeed, .ordinary, none⟩

def chooseNew : SourceSignature.Clause :=
  ⟨predicate "choose" [atom "new"], call "nb_getval" [atom "reached", atom "yes"], .ordinary, none⟩

def supplyBad : SourceSignature.Clause :=
  ⟨predicate "supply" [atom "bad"], .succeed, .ordinary, none⟩

def writeThenRefuse : SourceSignature.Clause :=
  ⟨predicate "old" [argumentVar, outputVar],
    .conj (mark "old invocation") (.conj (call "nb_setval" [atom "reached", atom "yes"]) .fail),
    .ordinary, none⟩

def acceptOnlyBad : SourceSignature.Clause :=
  ⟨predicate "new" [atom "bad", atom "new-value"], mark "new invocation", .ordinary, none⟩

def registryAfterWrite : ReadRegistry := fun _ world name =>
  callable (name == "old" || (name == "new" && (world.globals.lookup (.atom "reached")).isSome)) [1]

def dynamic : PendingReduce :=
  ⟨.conj (call "choose" [headVar]) (mark "head"),
    .conj (call "supply" [argumentVar]) (mark "operand"), headVar, list [argumentVar], outputVar⟩

/-- The first reduction does not offer an answer, but its write enables
the next clause of the *already entered* source head producer. The
two operand goals then run again in source order. -/
def aFailedReductionRestoresTheOperandChoiceButNotTheWorld : Bool :=
  let result := run [chooseOld, chooseNew, supplyBad, writeThenRefuse, acceptOnlyBad] registryAfterWrite dynamic
  decide (result.values = [.symbol "new-value"] ∧ result.answers.map Seen.fromSource = [true] ∧
    result.output = ["head", "operand", "old invocation", "head", "operand", "new invocation"] ∧
    result.ending = .completed ∧ (result.reached.world.world.globals.lookup (.atom "reached")).isSome = true)
#guard aFailedReductionRestoresTheOperandChoiceButNotTheWorld

def knownUnary (target : String) : ReadRegistry := fun _ _ name => callable (name == target) [1]

def showBody : SourceSignature.Clause :=
  ⟨predicate "body" [argumentVar, atom "not-reached"], mark "body", .ordinary, none⟩

def aPrefixFaultIsNotCaughtByTheFutureInvocation : Bool :=
  let form : PendingReduce :=
    ⟨.conj (mark "head") (.throw (atom "prefix-error")), mark "operand", atom "body", list [atom "a"], outputVar⟩
  let result := run [showBody] (knownUnary "body") form
  decide (result.values = [] ∧ result.output = ["head"] ∧ result.ending = .raised)
#guard aPrefixFaultIsNotCaughtByTheFutureInvocation

def operandFailureDoesNotEnterTheGraph : Bool :=
  let form : PendingReduce :=
    ⟨mark "head", .conj (mark "operand") .fail, atom "body", list [atom "a"], outputVar⟩
  let result := run [showBody] (knownUnary "body") form
  decide (result.values = [] ∧ result.output = ["head", "operand"] ∧ result.ending = .completed)
#guard operandFailureDoesNotEnterTheGraph

def aliasedOutput (input output : String) : SourceSignature.Clause :=
  ⟨predicate "same" [atom input, atom output], .succeed, .ordinary, none⟩

def aMaterializedPortSharesTheSourceVariable : Bool :=
  let form : PendingReduce :=
    ⟨.unify headVar (atom "same"), .succeed, headVar, list [argumentVar], argumentVar⟩
  let result := run [aliasedOutput "a" "b", aliasedOutput "c" "c", aliasedOutput "c" "c"] (knownUnary "same") form
  decide (result.values = [.symbol "c", .symbol "c"] ∧ result.ending = .completed)
#guard aMaterializedPortSharesTheSourceVariable

def identityClause : SourceSignature.Clause :=
  ⟨predicate "identity" [argumentVar, argumentVar], .succeed, .ordinary, none⟩

def aProducedRationalOperandReachesTheGraphWithoutReadback : Bool :=
  let form : PendingReduce :=
    ⟨.unify headVar (atom "identity"), .unify argumentVar (compound "ring" [argumentVar]),
      headVar, list [argumentVar], outputVar⟩
  let result := run [identityClause] (knownUnary "identity") form
  match result.values with
  | [.rational _] => decide (result.ending = .completed ∧ result.answers.map Seen.fromSource = [true])
  | _ => false
#guard aProducedRationalOperandReachesTheGraphWithoutReadback

end Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandGraphControls
