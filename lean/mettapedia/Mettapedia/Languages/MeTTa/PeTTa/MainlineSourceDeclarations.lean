module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSource
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationRead
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceRegistry
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceArityFacts

import all Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSource
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineDeclarationRead
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceRegistry
import all Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceArityFacts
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
@[expose] public section

/-!
# PeTTa call planning from source declaration queries

The translated single-pattern match on `(: F T)` calls `Space/3`. The
source rejects cyclic outputs and catches a language raise inside the
generator. The call planner sees the resulting `findall` word, not its
prefix and not a prefiltered list of arrows. A copied import is already in
the queried space; this query does not add a live linked-import search.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceDeclarations

open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceSignature (atom call var)
open Mettapedia.Machines.OrderedProtocol.Offers (bind yieldOne readWorld pureTrace raise)
open IntrinsicTypeFacts (TypeTerm named)
open IndependentTypeOutput (elements)
open MainlineDeclarationPlanning (Call)
open MainlineOpenApplication (Exit Plan)
open MainlineRetainedGraph (World)
open MainlineTypedSearch (Flow)
open MainlineTypedSource (Schedule Request)

def answerWord : SourceSignature.Variable := ⟨"Assignments", 2⟩

def request (space : String) (head : SourceSignature.Term) : Request :=
  let candidate := var "Assignment" 0
  let generator := .conj (call space [atom ":", head, candidate]) (.neg (call "cyclic_term" [candidate]))
  ⟨.findall candidate (.catch generator (var "Exception" 1) .fail) (.var answerWord), answerWord, []⟩

variable {Code Fault Result : Type}

def sourceCollection (schedule : Schedule Fault Result) (lookup : Request) (live : List TypeTerm) :
    Flow MainlineSourceAnswer.Refined World Fault Result :=
  fun success pending _ fault pause current =>
    let stopped : MainlineRetainedGraph.Fault → Exit World Fault := fun issue => .source (schedule.sourceIssue (.source issue))
    match MainlineTypedSource.openAt lookup (MainlineSourceRegistry.withScope current) with
    | .error issue => fault (stopped (.runtime issue)) current
    | .ok started =>
      MainlineSourceRegistry.readFirst (fun reached scope answer =>
        (MainlineSourceAnswer.observe scope reached.nextName live lookup.ports lookup.result answer).mapError
          (fun issue => .source (schedule.observationIssue issue))) stopped schedule.emit schedule.window schedule.budget
        (.active started) (fun selected reached => success selected pending {reached with nextName := max reached.nextName selected.nextName})
        fault pause current

def word (schedule : Schedule Fault Result) (space : String) (head : TypeTerm) (live : List TypeTerm) :
    Flow (List TypeTerm) World Fault Result :=
  match MainlineSourceAnswer.encode head with
  | .error issue => raise (.source (schedule.observationIssue issue))
  | .ok encoded => bind (sourceCollection schedule (request space encoded) (head :: live)) fun reached =>
      match elements reached.value with
      | none => raise (.source (schedule.observationIssue .nonListTail))
      | some values => yieldOne values

def prepareWord (collected : List TypeTerm) (window : Nat) (entry : Call)
    (live : List TypeTerm) (headGoals : Option Code) (ordinary : Code) : Flow (Plan Code) World Fault Result :=
  readWorld fun reached =>
    pureTrace (MainlineDeclarationRead.compileCompleted (.openDeclaration reached.world) window entry
      (.var reached.nextName :: live) headGoals ordinary collected)

def planAfter (declarations : Flow (List TypeTerm) World Fault Result) (window : Nat)
    (entry : Call) (live : List TypeTerm) (headGoals : Option Code) (ordinary : Code) : Flow (Plan Code) World Fault Result :=
  bind declarations fun collected => prepareWord collected window entry live headGoals ordinary

def plan (schedule : Schedule Fault Result) (space : String) (window : Nat) (entry : Call)
    (live : List TypeTerm) (headGoals : Option Code) (ordinary : Code) : Flow (Plan Code) World Fault Result :=
  planAfter (word schedule space entry.head.carrier.base live) window entry live headGoals ordinary

def registration (schedule : Schedule Fault Result) (name : String) : Flow Bool World Fault Result :=
  fun success pending _ fault pause current =>
    MainlineSourceRegistry.offer (.isRegistered name) schedule.emit schedule.window schedule.budget
      (fun registered reached => success registered pending reached)
      (fault ∘ MainlineTypedSource.translateStop schedule) pause current

/-- A written registered call queries declarations before its arity test.
Here `arity/2` is the ordinary fact-backed source registry. This is not the
late dispatcher's native-fallback phase test. -/
def written (schedule : Schedule Fault Result) (badArity : MainlineSourceArityFacts.Issue → Fault)
    (space : String) (window : Nat) (name : String) (arguments live : List TypeTerm)
    (headGoals : Option Code) (ordinary : Code) : Flow (Plan Code) World Fault Result :=
  bind (registration schedule name) fun registered =>
    if !registered then yieldOne (.ordinary ordinary)
    else bind (word schedule space (named name) live) fun collected => readWorld fun reached =>
      match MainlineSourceArityFacts.read reached.world.world name with
      | .error issue => raise (.source (badArity issue))
      | .ok arities => prepareWord collected window ⟨.written (named name), arguments, arities⟩ live headGoals ordinary

theorem no_plan_from_a_paused_collection (window : Nat) (entry : Call) (live : List TypeTerm)
    (headGoals : Option Code) (ordinary : Code) (reason : Mettapedia.Logic.LP.FiniteUnificationBoundary.Delay) :
    (planAfter (Fault := Fault) (Result := Result) (fun _ _ _ _ pause session => pause reason session)
      window entry live headGoals ordinary) = fun _ _ _ _ pause session => pause reason session := rfl

theorem no_plan_from_a_faulted_collection (window : Nat) (entry : Call) (live : List TypeTerm)
    (headGoals : Option Code) (ordinary : Code) (reason : MainlineOpenApplication.Exit World Fault) :
    planAfter (Result := Result) (raise reason) window entry live headGoals ordinary = raise reason := rfl

end Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceDeclarations

end
