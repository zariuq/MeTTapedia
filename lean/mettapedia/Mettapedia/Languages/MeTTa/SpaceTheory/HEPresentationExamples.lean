module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEHostPresentation
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEHostPresentation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEApplicationPresentation
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEApplicationPresentation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReturnPresentation
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEReturnPresentation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotPresentation
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotPresentation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotOffers
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotOffers
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public meta import Mettapedia.Languages.MeTTa.SpaceTheory.MachineReports
public import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
public meta import Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule
public import Mettapedia.Languages.MeTTa.HE.Spec.Eval
public meta import Mettapedia.Languages.MeTTa.HE.Spec.Eval
public import Mettapedia.Languages.MeTTa.HE.ContextualData
public meta import Mettapedia.Languages.MeTTa.HE.ContextualData
public import Mettapedia.Languages.MeTTa.HE.FramePresentation
public meta import Mettapedia.Languages.MeTTa.HE.FramePresentation

/-! Keeping a binding theory is not keeping its physical presentation.
The two restored activations use different records. Both runs retain the
same reads, exact continuation order and reached definition space. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEPresentationExamples

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open Spec.Eval.Completed.Controls (argumentAliasFrame representedAliasFrame alias_representation_agreement)
open FramePresentation (Agrees canonical canonical_eq_iff)
open ContextualData (frameData resultData)
open Spec.Type.Presentation.BindingTheory (ReadoutCertificate)
open Spec.Type.Presentation.Theory (TypeSubstSatisfied)
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied)
open Spec.Bindings.ScopeObservation (specBindingVars)
open RecursiveTasks.Contextual (Task)
open HESnapshotExamples (Base World env code)
open HEControlOnTransform (encodeFocus operations rules)
open HEFocusPresentations (singleton)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FinitePortQueries (Offer portPoints)

theorem alias_frames : Agrees argumentAliasFrame representedAliasFrame := ⟨rfl, alias_representation_agreement⟩

example : canonical argumentAliasFrame = canonical representedAliasFrame := canonical_eq_iff.mpr alias_frames

#guard frameData argumentAliasFrame != frameData representedAliasFrame
#guard frameData (canonical argumentAliasFrame) == frameData (canonical representedAliasFrame)

def inertName : Frame :=
  ⟨⟨[], [("reserved", "reserved")]⟩, [], ReadoutCertificate.of_normal_theory Frame.empty.certified.normal
    (fun valuation => by simp [TypeSubstSatisfied, TypeBindingSatisfied, Entry.Value.eraseEnvironment])⟩

theorem solution_equality_does_not_reserve_names (valuation : String → Atom) :
    TypeBindingSatisfied valuation Frame.empty.bindings ↔ TypeBindingSatisfied valuation inertName.bindings := by
  simp [Frame.empty, Bindings.empty, inertName, TypeBindingSatisfied]

theorem canonical_ne_when_support_differs : canonical Frame.empty ≠ canonical inertName := by
  intro equal
  have reserved := (canonical_eq_iff.mp equal).bindings.support "reserved"
  simp [Frame.empty, Bindings.empty, inertName, specBindingVars] at reserved

def advance (label : Bool) (world : Nat) := if label then world + 1 else world

def nativeEcho : HEFinitePorts.NativeList Bool Nat := fun label world _ _ operand frame =>
  let result := (frame.read .unmarked (Entry.Value.ofAtom operand), frame)
  [([result, result], advance label world)]

def groundedEcho : HEGroundedInvocationPort.GroundedList Bool Nat := fun label world _ _ frame value =>
  let result := (frame.read .unmarked value, Bindings.empty)
  [(.ok [result, result], advance label world), (.noReduce, world)]

def echoes (base : WorldServices Bool Nat) : WorldServices Bool Nat :=
  HEFinitePorts.listService (HEGroundedInvocationPort.listService base groundedEcho) nativeEcho

theorem echo_ports (base : WorldServices Bool Nat) : HEHostPresentation.Ports (echoes base) Eq where
  native := by
    intro label first second next name operation argument a b answers world frame call
    subst second
    change (answers, next) ∈ nativeEcho label first name operation argument a at call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp call)
    let read := b.read .unmarked (Entry.Value.ofAtom argument)
    refine ⟨[(read, b), (read, b)], advance label first, List.mem_cons_self, rfl, ?_⟩
    have one : MachineReports.UpToRenaming.Presents (a.read .unmarked (Entry.Value.ofAtom argument), a) (read, b) :=
      ⟨frame.read _ _, frame.environment, frame.bindings⟩
    exact .cons one (.cons one .nil)
  grounded := by
    intro label first second next live scope a b value outcome world frame call
    subst second
    change (outcome, next) ∈ groundedEcho label first live scope a value at call
    refine ⟨next, ?_, rfl⟩
    change (outcome, next) ∈ groundedEcho label first live scope b value
    simpa only [groundedEcho, frame.read .unmarked value] using call

#guard (nativeEcho true 7 (.symbol "host") (.symbol "get") (.var "x") argumentAliasFrame).map Prod.snd == [8]
#guard (groundedEcho true 7 [] [] representedAliasFrame (.var "x")).map Prod.snd == [8, 7]

def inspectingService : HEFinitePorts.NativeList Bool Nat := fun _ world _ _ _ frame =>
  if frame.bindings.assignments.isEmpty then [] else [([], world + 1)]

theorem inspecting_host_distinguishes_presentations (base : WorldServices Bool Nat) :
    ¬ HEHostPresentation.Ports (HEFinitePorts.listService base inspectingService) Eq := by
  intro ports
  have occurs : (HEFinitePorts.listService base inspectingService).nativeCall
      true 0 (.symbol "host") (.symbol "get") (.var "x") argumentAliasFrame [] 1 := List.mem_cons_self
  obtain ⟨results, next, impossible, _, _⟩ := ports.native rfl alias_frames occurs
  change (results, next) ∈ [] at impossible
  cases impossible

private def provider : HESnapshotOffers.Provider env.services := ⟨_, rfl, CheckedSnapshotFrames.appendModel Bool Base⟩
private def current : Base := fun label => if label then [.symbol "new-definition"] else []
private def restorePair : Entry.Value := .expression .active [.var "x", .grounded (.int 0)]

private def restoredTrace (initial : Frame) : Option (List Result) := do
  let world : World := (current, [initial])
  let task := Task.restore [restorePair] [] Frame.empty
  let firstCatalogue ← HESnapshotOffers.compile provider .unmarked world true 24 task
  let some first := firstCatalogue.packets.head? | none
  let .work remaining := first.body | none
  let lastCatalogue ← HESnapshotOffers.compile provider .unmarked world true 24 remaining
  let some second := lastCatalogue.packets.head? | none
  let .returning [restored] := second.body | none
  let old : Result := (.symbol "older", initial)
  let continuation := RecursiveTasks.Contextual.Continuation.prepend [old]
  let all := HESnapshotOffers.offers code env .unmarked world true task firstCatalogue ++
    HESnapshotOffers.offers code env .unmarked world true remaining lastCatalogue ++
    HEReturnOffers.offers code env .unmarked continuation [restored]
  let store := MachineReports.single (encodeFocus code ⟨world, true, .work task, [], [⟨false, [continuation]⟩], []⟩)
  let target := encodeFocus code ⟨world, false, .returning [], [], [], [old, restored]⟩
  let service := Rows.answers (portPoints all)
  let run := FiringSchedule.follow (FiringCursor.ordinary Rows.matcher service rules)
    2048 (fun _ => true) (List.replicate 6 .publish) (.run 6 store)
  match run.rest with
  | .run 0 done =>
    if run.todo.isEmpty && run.effects.length == 6 && done.occurrences.map Prod.snd == [target] &&
        (restored.2.read .unmarked (.var "x")).erase == .var "y" then
      some [old, restored]
    else none
  | _ => none

private def comparison : Option Bool := do
  let first ← restoredTrace argumentAliasFrame
  let second ← restoredTrace representedAliasFrame
  let observed := fun (result : Result) => resultData (result.1, canonical result.2)
  return first.map resultData != second.map resultData && first.map observed == second.map observed

#guard comparison == some true

end Mettapedia.Languages.MeTTa.SpaceTheory.HEPresentationExamples
