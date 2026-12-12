module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEProducerPresentation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotOffers
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReturnOffers
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEMinimalOffers
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEProducerPresentation
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotOffers
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEReturnOffers
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEMinimalOffers
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public meta import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule

/-!
# Completed typed values and snapshots on the same scheduler

The completed function-shaped result is cast at the reached view without
being run. Capture retains two occurrences with distinct handles. Restore
reuses those handles in the edited world without rolling it back.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEBodySnapshotExamples

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Completed
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied)
open Spec.Bindings.ScopeObservation (specBindingVars)
open RecursiveTasks.Contextual (Task)
open HESnapshotExamples (World Base code)
open HEFocused (Focus)
open HEControlOnTransform (encodeFocus rules)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer portPoints)

protected def env : WorldEnvironment Bool World := {HESnapshotExamples.env with lookup := scopedLookup}
private def provider : HESnapshotOffers.Provider HEBodySnapshotExamples.env.services :=
  ⟨_, rfl, CheckedSnapshotFrames.appendModel Bool Base⟩
private def selected (inventory : List Atom) : World := (fun label => if label then inventory else [], [])
private def emptyWorld := selected []
protected def savedFrame : Frame := Spec.Eval.Completed.Controls.heldFrame
open Mettapedia.Languages.MeTTa.SpaceTheory.HEBodySnapshotExamples (savedFrame)
private def earlier : Result := (.var "already", Frame.empty)

private abbrev Offered := Offer (HEControlOnTransform.operations code HEBodySnapshotExamples.env .unmarked)
private def run (choices : List Offered) (initial target : Focus Bool World) (count : Nat) : Bool :=
  let service := Rows.answers (portPoints choices)
  let scheduled := FiringSchedule.follow (FiringCursor.ordinary Rows.matcher service rules) 1024 (fun _ => true)
    (List.replicate count .publish) (.run count (MachineReports.single (encodeFocus code initial)))
  match scheduled.rest with
  | .run 0 store => scheduled.todo.isEmpty && scheduled.effects.length == count &&
      store.occurrences.map Prod.snd == [encodeFocus code target]
  | _ => false

private def functionData : Entry.Value :=
  .expression .active [.symbol "function", .expression .held [.symbol "return", .symbol "wrong-if-run"]]
private def original : Entry.Value := .expression .active [.symbol "native"]
private def demanded : Atom := .symbol "Number"
private def typeAssignment (type : Atom) : Atom := .expression [.symbol ":", functionData.erase, type]
private def reachedWorld := selected [typeAssignment demanded]
private def staleWorld := selected [typeAssignment (.symbol "Bool")]
private def completedBody : Task :=
  .boundary [] [] none (.native original (some demanded) .completed) functionData savedFrame

private def currentCompleted : Option Bool := do
  let accepted ← HEBodyOffers.compile [] (HEBodySnapshotExamples.env.view reachedWorld true) .unmarked completedBody 8
  match accepted.values with
  | [(.returning [value], [])] =>
    return value.1.erase == functionData.erase && value.1.status == .active &&
      (value.2.read .unmarked (.var "x")).status == .held &&
      run (HEBodyOffers.offers code HEBodySnapshotExamples.env rfl .unmarked completedBody reachedWorld true accepted)
        ⟨reachedWorld, true, .work completedBody, [], [], [earlier]⟩
        ⟨reachedWorld, true, .returning [], [], [], [earlier, value]⟩ 2
  | _ => some false

#guard currentCompleted == some true
#guard (HEBodyOffers.compile [] (HEBodySnapshotExamples.env.view staleWorld true) .unmarked completedBody 8).map (fun checked =>
  match checked.values with
  | [(.returning [value], [])] => isErrorAtom value.1.erase
  | _ => false) == some true

private def reversed := Spec.Eval.Completed.Controls.representedAliasFrame
private def repeated : Bindings := ⟨[], [("x", "y"), ("x", "y")]⟩
private theorem repeated_agrees : BindingSourceAgreement reversed.bindings repeated := by
  constructor
  · intro model
    simp [reversed, Spec.Eval.Completed.Controls.representedAliasFrame,
      Spec.Eval.Completed.Controls.representedAliasBindings, repeated, TypeBindingSatisfied, eq_comm]
  · intro name
    simp [reversed, Spec.Eval.Completed.Controls.representedAliasFrame,
      Spec.Eval.Completed.Controls.representedAliasBindings, repeated, specBindingVars, or_comm]
    tauto

private def returnsAt (frame : Frame) (expected : Atom) (allowance : Nat) : Option (List Result) := do
  let task := HEProducerPresentation.task [] [] none original expected functionData frame
  let accepted ← HEBodyOffers.compile [] (HEBodySnapshotExamples.env.view reachedWorld true) .unmarked task allowance
  match accepted.values with
  | [(.returning results, [])] =>
    if run (HEBodyOffers.offers code HEBodySnapshotExamples.env rfl .unmarked task reachedWorld true accepted)
        ⟨reachedWorld, true, .work task, [], [], [earlier]⟩
        ⟨reachedWorld, true, .returning [], [], [], earlier :: results⟩ (1 + results.length) then
      some results
    else none
  | _ => none

private def completedPresentations : Option Bool := do
  let first ← returnsAt reversed (.var "learned") 24
  let second ← returnsAt (reversed.represent repeated repeated_agrees) (.var "learned") 24
  let observe := fun (x : Result) => ContextualData.resultData (x.1, FramePresentation.canonical x.2)
  return first.map observe == second.map observe &&
    first.map ContextualData.resultData != second.map ContextualData.resultData &&
    second.length == 1 && second.all (fun x => x.1.erase == functionData.erase &&
      (x.2.read .unmarked (.var "learned")).erase == demanded)

#guard completedPresentations == some true
#guard (returnsAt reversed (.var "learned") 0).isNone
#guard (returnsAt reversed Atom.undefinedType 0).map (fun results => results.length) == some 1

private structure Path where
  choices : List Offered
  last : World
  finished : List Result
  ticks : Nat

/- This fixture assembles local checked offers. The scheduler below is
still responsible for every transition and its final encoded state. -/
private def snapshotPath : Nat → World → Task → Option Path
  | 0, _, _ => none
  | budget + 1, world, task => do
    let catalogue ← HESnapshotOffers.compile provider .unmarked world true 24 task
    let output ← catalogue.packets.head?
    let localOffers := HESnapshotOffers.offers code HEBodySnapshotExamples.env .unmarked world true task catalogue
    if output.front.isEmpty then
      match output.body with
      | .returning completed => return ⟨localOffers, output.next, completed, 1⟩
      | .work next =>
        let rest ← snapshotPath budget output.next next
        return ⟨localOffers ++ rest.choices, rest.last, rest.finished, rest.ticks + 1⟩
    else none

protected def value : Result := (.symbol "datum", savedFrame)
open Mettapedia.Languages.MeTTa.SpaceTheory.HEBodySnapshotExamples (value)
protected def vacant : Result := (Entry.Value.ofAtom Atom.empty, Frame.empty)
open Mettapedia.Languages.MeTTa.SpaceTheory.HEBodySnapshotExamples (vacant)
protected def batch := [value, vacant, value]

private def checkedRoundtrip : Option Bool := do
  let saved ← snapshotPath 4 emptyWorld (.capture HEBodySnapshotExamples.batch [] Frame.empty)
  let packed ← saved.finished.head?
  match packed.1 with
  | .expression _ pairs =>
    let captured := run (HEReturnOffers.offers code HEBodySnapshotExamples.env .unmarked (.collect Frame.empty) HEBodySnapshotExamples.batch ++ saved.choices)
      ⟨emptyWorld, true, .returning HEBodySnapshotExamples.batch, [.collect Frame.empty], [], [earlier]⟩
      ⟨saved.last, true, .returning [], [], [], earlier :: saved.finished⟩ (saved.ticks + 1 + saved.finished.length)
    let newBase : Base := Function.update saved.last.1 true [.symbol "edited"]
    let edited : World := (newBase, saved.last.2)
    let restoreTask := Task.restore pairs [] Frame.empty
    let restored ← snapshotPath 3 edited restoreTask
    let replay := run restored.choices ⟨edited, true, .work restoreTask, [], [], [earlier]⟩
      ⟨edited, true, .returning [], [], [], earlier :: restored.finished⟩ (restored.ticks + restored.finished.length)
    let handles := pairs.filterMap fun pair => match pair with
      | .expression _ [_, .grounded (.int index)] => some index
      | _ => none
    return captured && replay && handles == [0, 1] && saved.last.2.length == 2 && restored.finished.length == 2 &&
      restored.last.1 true == [.symbol "edited"] &&
      restored.finished.all (fun result => (result.2.read .ready (.var "x")).status == .held)
  | _ => some false

#guard checkedRoundtrip == some true

private def restoreIndex (serial : Int) : Task :=
  .restore [.expression .active [.symbol "item", .grounded (.int serial)]] [] Frame.empty

#guard (HESnapshotOffers.compile provider .unmarked (emptyWorld.1, [savedFrame]) true 24 (restoreIndex (-1))).map
  (fun cat => cat.packets.isEmpty) == some true
#guard (HESnapshotOffers.compile provider .unmarked (emptyWorld.1, [savedFrame]) true 0 (restoreIndex 0)).isNone
#guard (HEReturnOffers.compile {HEBodySnapshotExamples.env.services with snapshots := none} .unmarked HEBodySnapshotExamples.batch (.collect Frame.empty)).isNone

private def rejectedThenRestored : Option Bool := do
  let chosen ← CheckedNativeOutcome.renew .unmarked (Bindings.empty.assign "x" (.symbol "new")) Frame.empty 24
  match chosen with
  | .rejected _ => some false
  | .kept activation _ => do
    let pairs := [Entry.Value.expression .active [.symbol "conflict", .grounded (.int 0)],
      .expression .active [.symbol "kept", .grounded (.int 1)]]
    let current : World := ((selected [.symbol "present"]).1, [savedFrame, Frame.empty])
    let request := Task.restore pairs [] activation
    let checked ← snapshotPath 3 current request
    let published := run checked.choices ⟨current, true, .work request, [], [], [earlier]⟩
      ⟨current, true, .returning [], [], [], earlier :: checked.finished⟩ (checked.ticks + checked.finished.length)
    return published && checked.finished.map (fun result => result.1.erase) == [.symbol "kept"] &&
      checked.finished.all (fun result => (result.2.read .unmarked (.var "x")).erase == .symbol "new")

#guard rejectedThenRestored == some true

private def successful : Result := (.symbol "done", Frame.empty)
private def another : Result := (.symbol "next", Frame.empty)
private def diagnostic : Result := (.expression .active [.symbol "Error", .symbol "failed"], Frame.empty)

private def publishing (input selected : List Result) : Bool :=
  let initial : Atom := .symbol "source"
  let frame := RecursiveTasks.Contextual.Continuation.publish initial
  let delivered := selected.map (publishResult .unmarked initial ∘ readResult .unmarked)
  run (HEReturnOffers.offers code HEBodySnapshotExamples.env .unmarked frame input) ⟨emptyWorld, true, .returning input, [frame], [], [earlier]⟩
    ⟨emptyWorld, true, .returning [], [], [], earlier :: delivered⟩ (1 + delivered.length)

#guard publishing [diagnostic, successful, another, successful] [successful, another, successful]
#guard !(publishing [diagnostic, successful, another, successful] [successful, another])
#guard publishing [diagnostic, diagnostic] [diagnostic, diagnostic]

private def unification (target pattern yes : Entry.Value) (activation : Frame) : Task :=
  .minimal [] [] none (.expression .active [.symbol "unify", target, pattern, yes, .symbol "miss"]) activation

private def aliasBind := unification (.var "y") (.var "x") (.var "y") savedFrame
private def impossible := unification (.var "y") (.expression .active [.symbol "F", .var "y"]) (.var "y") Frame.empty
private def reflexiveAlias := unification (.var "restored") (.var "restored") (.var "restored") Frame.empty

private def firingUnify (task : Task) (observed : Result → Bool) : Option Bool := do
  let catalogue ← HEMinimalOffers.compile HEBodySnapshotExamples.env.dispatch .unmarked 24 task
  match catalogue.body with
  | .returning [result] =>
    return observed result && catalogue.front.isEmpty &&
      run (HEMinimalOffers.offers code HEBodySnapshotExamples.env .unmarked task catalogue)
        ⟨emptyWorld, true, .work task, [], [], [earlier]⟩
        ⟨emptyWorld, true, .returning [], [], [], [earlier, result]⟩ 2
  | _ => some false

#guard firingUnify aliasBind (fun result => result.1.status == .held &&
  (result.2.read .unmarked (.var "y")).erase == (savedFrame.read .unmarked (.var "x")).erase) == some true
#guard firingUnify impossible (fun result => result.1.erase == .symbol "miss") == some true
#guard firingUnify reflexiveAlias (fun result => result.1.erase == .var "restored" &&
  result.2.bindings.equalities.contains ("restored", "restored")) == some true
#guard (HEMinimalOffers.compile HEBodySnapshotExamples.env.dispatch .unmarked 0 aliasBind).isNone

end Mettapedia.Languages.MeTTa.SpaceTheory.HEBodySnapshotExamples
