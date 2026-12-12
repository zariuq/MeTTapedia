module

public import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceDeclarations
public import Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSourceControls
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceDeclarations
public meta import Mettapedia.Languages.MeTTa.PeTTa.MainlineTypedSourceControls

/-! Separating executions of the actual source declaration collection. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceDeclarationsControls

open Mettapedia.Logic.Prolog
open Mettapedia.Logic.Prolog.SourceSignature (atom call list var)
open Mettapedia.Logic.ConstraintTypes (Trace)
open Mettapedia.Machines.OrderedProtocol.Offers (observe)
open IntrinsicTypeFacts (TypeTerm named)
open IndependentTypeOutput (elements)
open MainlineRetainedGraph (World Session)
open MainlineTypedSourceControls (Fault rule)
open MainlineOpenApplication (Exit)
open MainlineGraphSourceControls (sourceWorld)
open MainlineGraphReduceControls (memory)
open MainlineOperandGraphControls (mark)

abbrev Result := Trace (List TypeTerm) (Exit World Fault) String

def raw (program : SourceSignature.Program) (space name : String) (fuel : Nat := 400) : Result :=
  let schedule : MainlineTypedSource.Schedule Fault Result :=
    ⟨Trace.effect, fun _ _ _ _ pause cursor => pause .graphStillRunning cursor, fuel, .source, .observation⟩
  observe (fun value (_ : Session) => value) (fun paused current => .constraintDelay current.world paused)
    (MainlineSourceDeclarations.word schedule space (named name) [])
    ⟨⟨sourceWorld program (memory #[]), 0⟩, 1⟩

def assignment (space name : String) (value : SourceSignature.Term) (body : SourceSignature.Goal := .succeed) :
    SourceSignature.Clause := rule space [atom ":", atom name, value] body

def scopedReadKeepsOnlyTheChosenSpaceAndHead : Bool :=
  let program := [assignment "&library" "f" (atom "Foreign"),
    assignment "&self" "g" (atom "WrongHead"),
    assignment "&self" "f" (atom "First"),
    assignment "&self" "f" (atom "Second")]
  let own := raw program "&self" "f"
  let foreign := raw program "&library" "f"
  let absent := raw program "&missing" "f"
  decide (own.answers = [[named "First", named "Second"]] ∧ own.terminalFault.isNone = true ∧
    foreign.answers = [[named "Foreign"]] ∧ absent.answers = [[]] ∧ absent.terminalFault.isNone = true)
#guard scopedReadKeepsOnlyTheChosenSpaceAndHead

def independentOpenCopiesAndRawDuplicates : Bool :=
  let localName := var "Parameter" 0
  let shared := assignment "&self" "f" (list [atom "->", localName, localName])
  let rawAtom := assignment "&self" "f" (atom "Symbol")
  let result := raw [shared, rawAtom, shared, rawAtom] "&self" "f"
  match result.answers with
  | [[first, firstAtom, second, secondAtom]] =>
    match elements first, elements second with
    | some [arrow, .var i, .var j], some [other, .var p, .var q] =>
      decide (arrow = named "->" ∧ other = arrow ∧ i = j ∧ p = q ∧ i ≠ p ∧
        firstAtom = named "Symbol" ∧ secondAtom = firstAtom ∧ result.terminalFault.isNone = true)
    | _, _ => false
  | _ => false
#guard independentOpenCopiesAndRawDuplicates

def cyclicAssignmentsAreSkippedWithoutLosingLaterOnes : Bool :=
  let value := var "Cycle" 0
  let cycle := assignment "&self" "f" value (.unify value (list [atom "loop", value]))
  let reached := raw [cycle, assignment "&self" "f" (atom "Finite")] "&self" "f"
  decide (reached.answers = [[named "Finite"]] ∧ reached.terminalFault.isNone = true)
#guard cyclicAssignmentsAreSkippedWithoutLosingLaterOnes

def caughtGeneratorRaisePreservesTheCollectedPrefix : Bool :=
  let first := assignment "&self" "f" (atom "First") (mark "first")
  let raised := assignment "&self" "f" (atom "NoAnswer") (.conj (mark "raises") (.throw (atom "source-raise")))
  let pruned := assignment "&self" "f" (atom "Pruned") (mark "pruned")
  let reached := raw [first, raised, pruned] "&self" "f"
  decide (reached.answers = [[named "First"]] ∧ reached.effects = ["first", "raises"] ∧
    reached.terminalFault.isNone = true)
#guard caughtGeneratorRaisePreservesTheCollectedPrefix

def unfinishedCollectionDoesNotPublishItsPrefix : Bool :=
  let first := assignment "&self" "f" (atom "First") (mark "first")
  let looping := rule "never" [] (call "never" [])
  let rest := assignment "&self" "f" (atom "NotYet") (call "never" [])
  let reached := raw [first, rest, looping] "&self" "f" 75
  match reached.terminalFault with
  | some (.constraintDelay _ .graphStillRunning) => decide (reached.answers = [] ∧ reached.effects = ["first"])
  | _ => false
#guard unfinishedCollectionDoesNotPublishItsPrefix

def evaluatorFaultIsNotCaughtAsLanguageFailure : Bool :=
  let malformed := assignment "&self" "f" (atom "NoAnswer") (call "current_predicate" [atom "not-an-indicator"])
  let reached := raw [malformed, assignment "&self" "f" (atom "NotRead")] "&self" "f"
  match reached.terminalFault with
  | some (.source (.source (.source (.runtime .invalidPredicateIndicator)))) => reached.answers.isEmpty
  | _ => false
#guard evaluatorFaultIsNotCaughtAsLanguageFailure

end Mettapedia.Languages.MeTTa.PeTTa.MainlineSourceDeclarationsControls
