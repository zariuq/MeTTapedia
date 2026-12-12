module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveRegistryGraph
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandGraphControls
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveRegistryGraph
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineOperandGraphControls

/-!
Separating examples of the live Prolog registry, including effects before
the first registered length and unbounded or faulting metadata.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveRegistryControls

open Mettapedia.Logic.LP (Term)
open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceRuntime (Sigma)
open Mettapedia.Logic.Prolog.SourceSignature (atom call compound integer list predicate var)
open MainlineGraphReduceControls (encoding memory)
open MainlineGraphResolutionControls (defaultHook)
open MainlineGraphSourceControls (sourceWorld)
open MainlineLiveRegistryGraph (Schedule)
open MainlineOperandGraph (PendingReduce)
open MainlineOperandGraphControls (argumentVar mark outputVar)
open MainlineRetainedGraph (Session Stop)
open MainlineRetainedGraphControls (Observation Outcome Pause Seen emit graphWindow observe sourceWindow)

def schedule (operators : ReaderOperator.Table := []) (fuel : Nat := 400) : Schedule Pause Observation :=
  ⟨encoding, operators, emit, sourceWindow, graphWindow, 150, fuel, 300, 48⟩

def rule (name : String) (args : List SourceSignature.Term) (body : SourceSignature.Goal) : SourceSignature.Clause :=
  ⟨predicate name args, body, .ordinary, none⟩

def fact (name : String) (args : List SourceSignature.Term) : SourceSignature.Clause := rule name args .succeed

def f : SourceSignature.Term := atom "f"

def form (arguments : SourceSignature.Term) : PendingReduce :=
  ⟨.succeed, .succeed, f, arguments, outputVar⟩

def start (program : SourceSignature.Program) : Session :=
  ⟨⟨sourceWorld (defaultHook :: program) (memory #[]), 0⟩, 1⟩

def run (program : SourceSignature.Program) (arguments : SourceSignature.Term) (demand : Nat := 10)
    (operators : ReaderOperator.Table := []) (fuel : Nat := 400) : Outcome :=
  observe (MainlineLiveRegistryGraph.runLate (schedule operators fuel) (form arguments)) (start program).world demand

def registration : SourceSignature.Clause := fact "fun" [f]

def exactArity (arity : Int) : SourceSignature.Clause := fact "arity" [f, integer arity]

def unary : SourceSignature.Clause := rule "f" [argumentVar, atom "unary"] (mark "unary")

def withdrawn : SourceSignature.Clause :=
  rule "f" [atom "first"]
    (.conj (mark "nullary")
      (.conj (.once (call "retract" [compound "fun" [f]]))
        (.conj (call "assertz" [compound "arity" [f, integer 2]])
          (call "nb_setval" [atom "init", atom "kept"]))))

def later : SourceSignature.Clause := rule "f" [argumentVar, outputVar] (call "nb_getval" [atom "init", outputVar])

def reachesNewArityAfterWithdrawal : Bool :=
  match ReaderSource.classify (compound "fun" [f]) with
  | .ok (.clause authored) =>
    let result := run [authored, exactArity 1, withdrawn, later] (var "Tail" 3) 2
    let program := result.reached.world.world.database.visibleClauses.map (fun occurrence => occurrence.2.head.symbol.name)
    decide (result.values = [.symbol "first", .symbol "kept"] ∧ result.answers.map Seen.fromSource = [true, true] ∧
      result.output = ["nullary"] ∧ result.ending = .stopped ∧ "fun" ∉ program)
  | _ => false
#guard reachesNewArityAfterWithdrawal

def failingRegistrationIsNotAStoredFact : Bool :=
  let failure := rule "fun" [f] (.conj (mark "checked") .fail)
  let result := run [failure, exactArity 2, unary] (list [atom "a"])
  decide (result.answers.map Seen.fromSource = [false] ∧ result.output = ["checked"] ∧ result.ending = .completed)
#guard failingRegistrationIsNotAStoredFact

def unfinishedRegistrationDoesNotPublishData : Bool :=
  let loop := rule "fun" [f] (call "fun" [f])
  let result := run [loop, exactArity 2, unary] (list [atom "a"]) 10 [] 24
  decide (result.answers.isEmpty = true ∧ result.output = [] ∧ result.ending = .sourceBudget)
#guard unfinishedRegistrationDoesNotPublishData

def unfinishedArityDoesNotPublishAPartial : Bool :=
  let wanted := var "Count" 1
  let loop := rule "arity" [f, wanted] (call "arity" [f, wanted])
  let result := run [registration, loop, unary] (list [atom "a"]) 10 [] 36
  decide (result.answers.isEmpty = true ∧ result.output = [] ∧ result.ending = .sourceBudget)
#guard unfinishedArityDoesNotPublishAPartial

def aSourceWindowDoesNotReplayItsEffects : Bool :=
  let working := rule "fun" [f] (mark "checked")
  let program := [working, exactArity 2, unary]
  let spaced := {schedule [] 400 with queryFuel := 7, sourceWindow := ReachedQuery.offer emit sourceWindow 393}
  let result := observe (MainlineLiveRegistryGraph.runLate spaced (form (list [atom "a"]))) (start program).world 10
  decide (result.values = [.symbol "unary"] ∧ result.output = ["checked", "unary"] ∧ result.ending = .completed)
#guard aSourceWindowDoesNotReplayItsEffects

def aRegistrationRaiseIsOutsideThePredicateCatch : Bool :=
  let raises := rule "fun" [f] (.conj (mark "checked") (.throw (atom "registration-error")))
  let result := run [raises, exactArity 2, unary] (list [atom "a"])
  decide (result.answers.isEmpty = true ∧ result.output = ["checked"] ∧ result.ending = .raised)
#guard aRegistrationRaiseIsOutsideThePredicateCatch

def native : SourceSignature.Clause := fact "native_function" [f]
def retired : SourceSignature.Clause := fact "no_equations_clause" [f, integer 2, atom "marker"]

def returnsPartial (result : Outcome) : Bool :=
  match result.answers with
  | [seen] =>
    match MainlineGraphReduce.readHead encoding seen.publication.memory.heap seen.publication.root with
    | .ok (.captured ..) => result.ending == .completed
    | _ => false
  | _ => false

def retirementOnlyVetoesTheNativeRoute : Bool :=
  let input := list [atom "a"]
  let allowed := run [registration, native, unary] input
  let blocked := run [registration, native, retired, unary] input
  let exact := run [registration, exactArity 2, native, retired, unary] input
  let noPredicate := run [registration, native] input
  decide (allowed.values = [.symbol "unary"] ∧ allowed.output = ["unary"] ∧
    exact.values = [.symbol "unary"] ∧ blocked.output = [] ∧ noPredicate.output = []) &&
    returnsPartial blocked && returnsPartial noPredicate
#guard retirementOnlyVetoesTheNativeRoute

def blockedOperatorStillExhaustsTheExactCandidates : Bool :=
  let observedNative := rule "native_function" [f] (.conj (mark "native probe") .fail)
  let program := [registration, exactArity 2, observedNative, unary]
  let input := list [atom "a"]
  let unrestricted := run program input
  match ReaderOperator.declare 500 .yf "f" [] with
  | .error _ => false
  | .ok table =>
    let blocked := run program input 10 table
    let larger := run [registration, exactArity 3, fact "f" [atom "a", atom "b", atom "larger"]]
      (list [atom "a", atom "b"]) 10 table
    decide (unrestricted.output = ["unary"] ∧ blocked.output = ["native probe"] ∧ larger.values = [.symbol "larger"]) &&
      returnsPartial blocked
#guard blockedOperatorStillExhaustsTheExactCandidates

def phaseError (program : SourceSignature.Program) (inputs : Nat) : Option (Term Sigma.scoped) :=
  MainlineSourceRegistry.offer (.phase [] "f" inputs) (fun _ result => result)
    (Pause := Unit) (Result := Option (Term Sigma.scoped))
    (fun _ _ _ _ pause cursor => pause () cursor) 400
    (fun _ _ => none) (fun reason _ => match reason with
      | .source (.source (.raised packet)) => some packet.term
      | _ => none) (fun _ _ => none) (start program)

def arityErrorUsesSignedSortedSourceArities : Bool :=
  let received := phaseError [exactArity 1, exactArity 0, exactArity 1] 2
  let expected := compound "error" [compound "domain_error"
    [compound "function_input_arities" [f, list [integer (-1), integer 0]], integer 2], atom "none"]
  decide (received = some (expected.renameVars (Mettapedia.Logic.LP.ScopedVar.at 1)))
#guard arityErrorUsesSignedSortedSourceArities

end Mettapedia.Languages.MeTTa.PeTTa.MainlineLiveRegistryControls
