module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEInvocationOffers
public import Mettapedia.Languages.MeTTa.SpaceTheory.HECompletedNativeBatch
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEMinimalOffers
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEInvocationOffers
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HECompletedNativeBatch
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEMinimalOffers
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public meta import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
public meta import Mettapedia.Languages.MeTTa.HE.Spec.Eval

/-!
# Effectful grounded reply with a checked binding conflict

One producer edits its context and returns two compatible occurrences
around an incompatible one. Its caller already holds a compound value.
The machine keeps both valid occurrences and the producer's single edit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEGroundedInvocationPort.Examples

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open HEInvocationEntry (Input Mode)
open HESnapshotExamples (World code)
open RecursiveTasks.Contextual (Continuation)
open HEFocused (Parent)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (portPoints)

protected def name : Atom := .symbol "host-step"
open Mettapedia.Languages.MeTTa.SpaceTheory.HEGroundedInvocationPort.Examples (name)
private def binding := Bindings.empty.assign "q" (.symbol "learned")
private def conflict := Bindings.empty.assign "x" (.symbol "incompatible")
private def payload : Entry.Value := .expression .held [.symbol "Pair", .var "x", .var "q"]
private def compatible : Entry.Value × Bindings := (payload, binding)
private def incompatible : Entry.Value × Bindings := (.symbol "must-not-return", conflict)
private def prior : Result := (.var "seen", Frame.empty)
private def stack : List Continuation := [.tupleTail (.var "saved")]
private def activation : Frame := Spec.Eval.Completed.Controls.heldFrame
private def input : Input := ⟨[], [], .expression .active [.symbol "host-step"], activation⟩
private def mode : Mode := .typed (.symbol "Number")
private def start : World := (fun localSpace => if localSpace then [] else [.symbol "outside"], [])
private def touched (world : World) (space : Bool) : World :=
  (Function.update world.1 space (world.1 space ++ [.symbol "visited"]), world.2)

private def fetch : GroundedList Bool World :=
  fun scope world _ _ _ value =>
    if scope && value.erase == input.value.erase then
      [(.ok [compatible, incompatible, compatible], touched world scope), (.noReduce, world)]
    else []

protected def dispatch : Spec.Eval.GroundedDispatch where
  executable := fun op => op = name
  outcome := fun _ _ _ => False
  valueProvenance := fun _ _ => .completed
  bindingMode := fun _ _ => .materialized
open Mettapedia.Languages.MeTTa.SpaceTheory.HEGroundedInvocationPort.Examples (dispatch)

protected def base : WorldEnvironment Bool World := { HESnapshotExamples.env with dispatch := dispatch }
open Mettapedia.Languages.MeTTa.SpaceTheory.HEGroundedInvocationPort.Examples (base)
private def env := listEnvironment base fetch
private def reader := Reader.ofList base.services fetch

private def prepare (scope : Bool) (allowance : Nat) :
    Option (Σ call : Call env.dispatch input mode,
      Catalogue env.services env.dispatch .ready start scope input mode call) := do
  let call ← recognize env.dispatch (fun op => inferInstanceAs (Decidable (op = name))) input mode
  let catalogue ← compile env.services env.dispatch reader .ready start scope input mode call allowance
  return ⟨call, catalogue⟩

private def valueOK (result : Result) : Bool :=
  match result.1 with
  | .expression .held [.symbol "Pair", .expression .held _, .symbol "learned"] =>
    result.2.bindings.lookup "q" == some (.symbol "learned")
  | _ => false

private def twoRemain
    (selected : Σ call : Call env.dispatch input mode,
      Catalogue env.services env.dispatch .ready start true input mode call) : Bool :=
  match selected.2.packets with
  | [first, refused] =>
    match first.plan, refused.plan with
    | .resume [left, right], .done [original] =>
      valueOK left && valueOK right && first.raw.2.1 true == [.symbol "visited"] &&
        first.raw.2.1 false == [.symbol "outside"] && original.1.erase == input.value.erase
    | _, _ => false
  | _ => false

#guard (prepare true 24).map twoRemain == some true
#guard (prepare true 0).isNone
#guard (prepare false 24).map (fun selected => selected.2.packets.isEmpty) == some true

private def noSurvivor (allowance : Nat) :=
  CheckedNativeOutcome.plan .ready env.dispatch name [] input.value mode.expected activation allowance (.ok [incompatible])

#guard (noSurvivor 24).map (fun solution =>
  match solution.val with
  | .done [value] => value.1.erase == Atom.empty
  | _ => false) == some true

private def runs (selected : Σ call : Call env.dispatch input mode,
    Catalogue env.services env.dispatch .ready start true input mode call) : Bool :=
  match selected.2.packets with
  | [] => false
  | first :: _ =>
    let service := Rows.answers (portPoints
      (offers code env .ready start true input mode selected.1 selected.2))
    let initial := HEControlOnTransform.encodeFocus code (entry start true input mode stack [] [prior])
    let target := HEControlOnTransform.encodeFocus code
      (reached env.dispatch first.raw.2 true input mode selected.1 first.plan stack [] [prior])
    let scheduled := FiringSchedule.follow (FiringCursor.ordinary Rows.matcher service HEControlOnTransform.rules)
      512 (fun _ => true) [.publish] (.run 1 (MachineReports.single initial))
    match scheduled.rest with
    | .run 0 store =>
      scheduled.todo.isEmpty && store.occurrences.map Prod.snd == [target]
    | _ => false

#guard (prepare true 24).map runs == some true

private def minimalMode : Mode := .raw none
private def parent : List (Parent Bool) := [⟨false, []⟩]

private def throughCompletedBatch : Option Bool := do
  let route := HEInvocationOffers.choose env.dispatch (fun op => inferInstanceAs (Decidable (op = name))) input minimalMode
  let compiled ← HEInvocationOffers.compile env reader .ready start true input [] 24 route
  let .grounded _ catalogue := compiled | some false
  match catalogue.packets with
  | first :: _ =>
    match first.plan with
    | .resume values =>
      let all := compiled.offers code ++
        HECompletedNativeBatch.offers code env .ready first.raw.2 true input.live input.scope none input.value values
      let service := Rows.answers (portPoints all)
      let before := HEControlOnTransform.encodeFocus code (entry start true input minimalMode [] parent [prior])
      let after := HEControlOnTransform.encodeFocus code ⟨first.raw.2, false, .returning [], [], [], prior :: values⟩
      let size := 3 + 5 * values.length
      let result := FiringSchedule.follow (FiringCursor.ordinary Rows.matcher service HEControlOnTransform.rules)
        1536 (fun _ => true) (List.replicate size .publish) (.run size (MachineReports.single before))
      return match result.rest with
      | .run 0 store => result.todo.isEmpty && result.effects.length == size &&
          values.length == 2 && first.raw.2.1 true == [.symbol "visited"] && store.occurrences.map Prod.snd == [after]
      | _ => false
    | _ => some false
  | [] => some false

#guard throughCompletedBatch == some true

private def heldInstruction : Entry.Value := .expression .held [.symbol "eval", .symbol "not-run"]
private def structuralInput : Input :=
  { input with value := .expression .active [.symbol "cons-atom", heldInstruction, .expression .held []] }

private def structural : Option Bool := do
  let choose := HEInvocationOffers.choose env.dispatch (fun op => inferInstanceAs (Decidable (op = name)))
  let compiled ← HEInvocationOffers.compile env reader .ready start true structuralInput [] 24 (choose structuralInput minimalMode)
  let [selected] := compiled.plans | some false
  let some (.work task, []) := HEInvocationEntry.continuation .ready env.dispatch (.invoke structuralInput minimalMode)
    selected.reply | some false
  let checked ← HEMinimalOffers.compile env.dispatch .ready 0 task
  let all := compiled.offers code ++ HEMinimalOffers.offers code env .ready task checked
  let entered := HEControlOnTransform.encodeFocus code (entry start true structuralInput minimalMode [] [] [prior])
  let answer : Result := (.expression .active [heldInstruction], activation)
  let expected := HEControlOnTransform.encodeFocus code ⟨start, true, .returning [], [], [], [prior, answer]⟩
  let replay := FiringSchedule.follow (FiringCursor.ordinary Rows.matcher (Rows.answers (portPoints all)) HEControlOnTransform.rules)
    1024 (fun _ => true) [.publish, .publish, .publish] (.run 3 (MachineReports.single entered))
  return match replay.rest with
  | .run 0 store => replay.todo.isEmpty && store.occurrences.map Prod.snd == [expected]
  | _ => false

#guard structural == some true

private def overriding : Spec.Eval.GroundedDispatch :=
  { dispatch with executable := fun op => op = .symbol "cons-atom" }

#guard match HEInvocationOffers.choose overriding
    (fun op => inferInstanceAs (Decidable (op = .symbol "cons-atom"))) structuralInput minimalMode with
  | .grounded _ => true
  | _ => false

private def fault : Input := { input with value := .expression .active [.symbol "Error", .symbol "bad"] }
private def errorHost : Spec.Eval.GroundedDispatch := { dispatch with executable := fun op => op = .symbol "Error" }

#guard match HEInvocationOffers.choose errorHost
    (fun op => inferInstanceAs (Decidable (op = .symbol "Error"))) fault mode with
  | .error .. => true
  | _ => false

/- A same-service renaming law in a producer with a real effect. Its
outputs retain the caller's supplied annotations and both occurrences;
the context controls the increment, independently of variable spelling. -/
protected def echoFetch : GroundedList Bool Nat := fun label world _ _ _ value =>
  [(.ok [(value, Bindings.empty), (value, Bindings.empty)], if label then world + 1 else world), (.noReduce, world)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HEGroundedInvocationPort.Examples (echoFetch)

private theorem echo_invariant (names : Equiv.Perm String) :
    renameList names (Equiv.refl Nat) echoFetch = echoFetch := by
  funext label world live scope frame value
  simp [renameList, echoFetch, renameProducer, renameProducerRow]

theorem echo_read_renames (names : Equiv.Perm String) (base : WorldServices Bool Nat)
    (label : Bool) (world : Nat) (live : List Atom) (scope : List String) (frame : Frame)
    (value : Entry.Value) (outcome : GroundedResult Entry.Value) (next : Nat) :
    (listService base echoFetch).groundedAt label world (live.map (Spec.Type.RuntimeRefinement.renameTypeVars names))
      (scope.map names) (frame.rename names) (value.rename names) (renameProducer names outcome) next ↔
    (listService base echoFetch).groundedAt label world live scope frame value outcome next := by
  simpa only [echo_invariant, Equiv.refl_apply] using
    renamed_read_iff names (Equiv.refl Nat) base echoFetch label world live scope frame value outcome next

#guard (echoFetch true 7 [] [] Frame.empty payload).map Prod.snd == [8, 7]

end Mettapedia.Languages.MeTTa.SpaceTheory.HEGroundedInvocationPort.Examples
