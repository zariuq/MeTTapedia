module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaSpecialization
import all Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaSpecialization
public import Mettapedia.Machines.TIsa.Derivation.Conditions.CapturedAskCompilation
import all Mettapedia.Machines.TIsa.Derivation.Conditions.CapturedAskCompilation
public import Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredTheory
import all Mettapedia.Machines.TIsa.Derivation.Conditions.EnteredTheory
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
import all Mathlib.Data.Multiset.Defs
/-!
# One PeTTa invocation across a definition edit

PeTTa encodes the invocation's space in its configuration. That atom is already a
part of the application question's key, so this condition needs no implicit reads of
the live space. To see an edit, a later invocation must encode the new space before
dispatch. Both invocations use the evaluator's own rules and completion test.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEnteredTheory

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (labelCode)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (reports completed)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Demand Result observe)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.ProgramReplay
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (Tm)
open NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open EnteredTheory FiringSchedule
open Mettapedia.Machines.VersionedValidation
open Rows (Bindings matcher answers)
open MachineReports.Enumerations.PeTTaLookup (program call lookup storeAt done)
open MachineReports.Enumerations.PeTTaRows (enumeration)
open PeTTaSpecialization (Rule changedState knownEntries checkCompiled checkCompiled_eq)
open PeTTaCompiledReports (readReturned)
open EvaluationObservations (pettaView pettaEmit)

def theory (snapshot : Cut 1) : Effects.State := if snapshot.val = 0 then program else changedState

def history : History 1 Unit Effects.State := fun cut _ => theory cut

def query : Query Nat Tm Bindings Expr Unit Effects.State := fun key => .pure (enumeration key.condition key.2)

def version : Cut 1 → Unit → Nat := fun cut _ => cut.val

theorem version_valid : IsVersioning history id version :=
  IsVersioning.of_laws (fun i _ => i.castSucc_lt_succ.le) (fun i _ _ => i.castSucc_lt_succ)

abbrev PeTTaWorld := World 1 Nat Tm Expr Bindings Unit Effects.State Unit
abbrev Call := Entered 1 Nat Tm Expr Bindings

def world (rules : List Rule) : PeTTaWorld where
  matcher := Rows.matcher
  table := (answers enumeration).table
  rules := rules
  query := query
  history := history
  classOf := id
  version := version
  discipline := version_valid
  compiledAt := 0
  cache := (StampedAsks.compileKnown matcher (answers enumeration).table query history id version 0
    (fun key => key.condition.name == labelCode "petta-application") (knownEntries rules (storeAt 1 lookup))).cache
  permit := fun _ _ => true

def callAt (cut : Cut 1) : Eval.Configuration := { call with state := history cut () }

def startAt (cut : Cut 1) : Config Nat Tm Expr Bindings := .run 6 (storeAt 0 (callAt cut))

def invocation (rules : List Rule) : Call :=
  edit ((world rules).advance 512 [] (begin 0 .compiled (startAt 0) [.publish, .publish])) 1

def resumed (rules : List Rule) : Call :=
  (world rules).advance 512 (List.replicate 4 .publish) (handback (invocation rules))

def fresh (rules : List Rule) : Call :=
  (world rules).advance 512 [] (nextCall (invocation rules) .compiled startAt (List.replicate 6 .publish))

def report (demand : Demand) (packet : Packet Nat Tm Expr Bindings) : Option (Result Atom demand) :=
  FiringSequence.report? packet readReturned Option.isSome pettaEmit demand

def ordered (state : Call) : Option (List Atom) := report .ordered state.packet

def changed : Atom := .symbol "changed"

private theorem ordinary_suffix (rules : List Rule) (fuel : Nat) (more : List Select) (state : Call) :
    (world rules).slice fuel more state =
      follow (FiringCursor.ordinary matcher (answers enumeration) rules) fuel (fun _ => true)
        (state.packet.todo ++ more) state.packet.rest := by
  rw [World.slice_exact]
  rfl

private theorem opening_follow (rules : List Rule) (snapshot : Cut 1) (commands : List Select) :
    ((world rules).advance 512 [] (begin snapshot .compiled (startAt snapshot) commands)).packet =
      follow (FiringCursor.ordinary matcher (answers enumeration) rules) 512 (fun _ => true)
        commands (startAt snapshot) := by
  unfold World.advance
  rw [ordinary_suffix]
  simp only [begin, List.append_nil, World.appendPacket, List.nil_append, Nat.zero_add]

private theorem prefix_eq (rules : List Rule) : (invocation rules).packet = PeTTaSpecialization.lookupPrefix rules := by
  unfold invocation
  rw [(edit_retains _ _).2, opening_follow]
  unfold PeTTaSpecialization.lookupPrefix
  rw [FiringCursor.compiled_eq]
  rfl

private theorem resumed_eq :
    (resumed PeTTaLiveOnTheStep.rules).packet = PeTTaSpecialization.lookupHandback PeTTaLiveOnTheStep.rules := by
  unfold resumed World.advance
  rw [ordinary_suffix]
  simp only [handback, prefix_eq, PeTTaSpecialization.handback_boundaries.1.2, List.nil_append]
  rfl

private def freshReference (rules : List Rule) : Packet Nat Tm Expr Bindings :=
  follow (FiringCursor.ordinary matcher (answers enumeration) rules) 512 (fun _ => true)
    (List.replicate 6 .publish) (startAt 1)

private theorem fresh_eq (rules : List Rule) : (fresh rules).packet = freshReference rules := by
  change ((world rules).advance 512 [] (begin 1 .compiled (startAt 1) (List.replicate 6 .publish))).packet = _
  rw [opening_follow, freshReference]

private def newLookup : Eval.Configuration := { lookup with state := changedState }
private def newSelected : Eval.Configuration := PeTTaSpecialization.changedSelected
private def newEntered : Eval.Configuration := { callAt 1 with control := .evaluate [] changed, frames := [.sequence [] []] }
private def newAnswered : Eval.Configuration := { newEntered with control := .returned [changed] }
private def newCollected : Eval.Configuration := { callAt 1 with control := .sequence [] [changed] }
private def newReturned : Eval.Configuration := { callAt 1 with control := .returned [changed] }

private def newStores : List (Mettapedia.Machines.TIsa.Derivation.Store Expr) :=
  [storeAt 0 (callAt 1), storeAt 1 newLookup, storeAt 2 newSelected, storeAt 3 newEntered,
    storeAt 4 newAnswered, storeAt 5 newCollected, storeAt 6 newReturned]

private def settled : Config Nat Tm Expr Bindings → Option (Mettapedia.Machines.TIsa.Derivation.Store Expr)
  | .run 0 s => some s
  | _ => none

private theorem settled_eq {state : Config Nat Tm Expr Bindings} {store : Mettapedia.Machines.TIsa.Derivation.Store Expr}
    (found : settled state = some store) : state = .run 0 store := by
  cases state with
  | run allowance actual => cases allowance <;> simp_all [settled]
  | _ => simp [settled] at found

private def referenceTraceCheck (rules : List Rule) : Bool :=
  let packet := freshReference rules
  (settled packet.rest == some (storeAt 6 newReturned) && packet.todo.isEmpty) &&
    PeTTaSpecialization.transitions packet == newStores.zip (newStores.drop 1)

private theorem referenceCheck : checkCompiled referenceTraceCheck = true := by
  decide +kernel

private theorem readsNew (i : Nat) (config : Eval.Configuration) (same : config.state = changedState) :
    readReturned (storeAt i config) = pettaView config := by
  apply PeTTaCompiledReports.readReturned_eq
  refine ⟨[], ?_, ?_, rfl⟩
  · rw [same]
    exact NamedSpaces.Store.new_emptyTail _ _
  · intro name _
    rw [same]
    rfl

private theorem newEffects : (newStores.zip (newStores.drop 1)).map
    (fun p => PeTTaSpecialization.observedTransition p.1 p.2) = [[], [], [], [], [], [changed]] := by
  change [PeTTaSpecialization.observedTransition (storeAt 0 (callAt 1)) (storeAt 1 newLookup),
    PeTTaSpecialization.observedTransition (storeAt 1 newLookup) (storeAt 2 newSelected),
    PeTTaSpecialization.observedTransition (storeAt 2 newSelected) (storeAt 3 newEntered),
    PeTTaSpecialization.observedTransition (storeAt 3 newEntered) (storeAt 4 newAnswered),
    PeTTaSpecialization.observedTransition (storeAt 4 newAnswered) (storeAt 5 newCollected),
    PeTTaSpecialization.observedTransition (storeAt 5 newCollected) (storeAt 6 newReturned)] = _
  simp only [PeTTaSpecialization.observedTransition, readsNew 0 (callAt 1) rfl, readsNew 1 newLookup rfl,
    readsNew 2 newSelected rfl, readsNew 3 newEntered rfl, readsNew 4 newAnswered rfl,
    readsNew 5 newCollected rfl, readsNew 6 newReturned rfl]
  rfl

private theorem referenceReports (demand : Demand) :
    report demand (freshReference PeTTaLiveOnTheStep.rules) =
      some (observe demand ([[], [], [], [], [], [changed]] : List (List Atom))) := by
  have checked := referenceCheck
  rw [checkCompiled_eq] at checked
  simp only [referenceTraceCheck, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at checked
  unfold report
  refine (FiringSequence.report?_exact ..).mpr ⟨0, storeAt 6 newReturned, settled_eq checked.1.1, checked.1.2, ?_, ?_⟩
  · rw [readsNew 6 newReturned rfl]
    rfl
  · have word := congrArg (List.map fun p => PeTTaSpecialization.observedTransition p.1 p.2) checked.2
    rw [newEffects] at word
    simp only [PeTTaSpecialization.transitions, List.map_map, Function.comp_def] at word
    change observe demand ((freshReference PeTTaLiveOnTheStep.rules).effects.map
      (fun e => PeTTaSpecialization.observedTransition e.before e.after)) = _
    rw [word]

theorem retained_and_fresh_reports (demand : Demand) :
    let rules := PeTTaLiveOnTheStep.rules
    report demand (resumed rules).packet = some (observe demand ([[], [], [], [], [], [done]] : List (List Atom))) ∧
      report demand (fresh rules).packet = some (observe demand ([[], [], [], [], [], [changed]] : List (List Atom))) := by
  dsimp only
  rw [resumed_eq, fresh_eq]
  exact ⟨PeTTaSpecialization.handback_all_demands demand, referenceReports demand⟩

theorem same_call_and_next_call :
    ordered (resumed PeTTaLiveOnTheStep.rules) = some [done] ∧
    ordered (fresh PeTTaLiveOnTheStep.rules) = some [changed] :=
  retained_and_fresh_reports .ordered

theorem next_call_reports_in_the_source (demand : Demand) :
    reports (completed (sys := LiveRegistry.theory) pettaView (·.isSome = true) pettaEmit (callAt 1)) demand
      (observe demand ([[], [], [], [], [], [changed]] : List (List Atom))) := by
  let plan : PeTTaCompiledReports.Plan := (world PeTTaLiveOnTheStep.rules).planAt 1
  refine (PeTTaCompiledReports.compiled_reports_iff plan (callAt 1) []
    (NamedSpaces.Store.new_emptyTail _ _) (fun _ _ => rfl) demand _).mpr ?_
  refine ⟨6, 512, List.replicate 6 .publish, ?_⟩
  rw [FiringCursor.compiled_eq]
  exact referenceReports demand

#print axioms retained_and_fresh_reports
#print axioms same_call_and_next_call
#print axioms next_call_reports_in_the_source

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaEnteredTheory
