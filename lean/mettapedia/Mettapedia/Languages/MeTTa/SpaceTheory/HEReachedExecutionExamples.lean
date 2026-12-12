module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedSpecialization
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEModelWorldSupport
public import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
public import Mettapedia.Languages.MeTTa.HE.TypeFramePresentationExamples
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEWorldTransformRenaming
public import Mettapedia.Machines.TIsa.Derivation.Conditions.ClosedSelection

meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedSpecialization
meta import Mettapedia.Languages.MeTTa.SpaceTheory.HEModelWorldSupport
meta import Mettapedia.Languages.MeTTa.SpaceTheory.HESnapshotExamples
meta import Mettapedia.Languages.MeTTa.HE.TypeFramePresentationExamples
meta import Mettapedia.Machines.TIsa.Derivation.Conditions.ClosedSelection

/-! A child enters two copies of a definition. Each body writes a new
matching definition to the child space. Neither new occurrence is a retry
of the entered call. Returning to the parent keeps the edited world. -/

public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedExecution.Examples

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed
open HEFocused (Focus restore)
open HESnapshotExamples (World Base code)
open HEReachedOffers (Provider)
open HEWorldStepRenaming.Examples (environment fetch)
open HEWorldStepRenaming.Examples (renameWorld renameBase_apply renameWorld_base renameWorld_saved)
open HEWorldStepRenaming.Examples.WorldSupport (worldNames rename_world_agrees)
open HEReachedLiveReplay (WorldNames Linked visibleAt entryNames)
open Spec.Type.Presentation.ScopeObservation (renameTypeVars_comp)
open EvaluationObservations (heView heEmit)
open Mettapedia.GSLT.Contracts.OccurrenceExecution (completed reports reports_congr)
open Mettapedia.GSLT.Contracts.OccurrenceObservers (Trace Demand observe)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Machines.TIsa.Derivation.Conditions.FiringSchedule (Publication)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open Mettapedia.Machines.Specialization.Driving (Interleaved)

private def base := { environment with lookup := scopedLookup }

private def noGrounded : HEGroundedInvocationPort.GroundedList Bool World := fun _ _ _ _ _ _ => []

private def sourceBase := HEGroundedInvocationPort.listEnvironment base noGrounded

def source : Provider Bool World where
  base := sourceBase
  native := fetch
  profile := .kind
  arguments := rfl
  lookup := rfl
  callable _ := .isFalse id
  grounded := HEGroundedInvocationPort.Reader.ofList
    (HEFinitePorts.listService base.services fetch) noGrounded
  snapshots := some ⟨_, rfl, CheckedSnapshotFrames.appendModel Bool Base⟩
  contexts := [false, true]
  context_complete label := by cases label <;> simp

private theorem source_reads : HEReachedStepCoverage.PrimitiveReads source where
  grounded := HEGroundedInvocationPort.Reader.ofList_available _ _
  snapshot _ _ := ⟨_, rfl, CheckedSnapshotFrames.appendModel_available Bool Base⟩

def naming : WorldNames source.environment where
  action := renameWorld
  identity := by
    apply Equiv.ext
    intro world
    apply Prod.ext
    · funext label
      simp [renameWorld_base, renameBase_apply]
    · simp [renameWorld_saved]
  composition := by
    intro q p world
    apply Prod.ext
    · funext label
      simp [renameWorld_base, renameBase_apply, List.map_map, Function.comp_def, renameTypeVars_comp, Equiv.Perm.coe_mul]
    · simp [renameWorld_saved, List.map_map, Function.comp_def, Frame.rename_comp]
  supports := worldNames
  fixed names world held := (rename_world_agrees world (q := Equiv.refl String) held).trans (by
    apply Prod.ext
    · funext label
      simp [renameWorld_base, renameBase_apply]
    · simp [renameWorld_saved])
  ports names := by
    let laws := HEWorldStepRenaming.Examples.ports names
    refine ⟨laws.view, laws.contextPayload, laws.dispatch, (renameCastLookup_scopedLookup names).symm,
      laws.selections, laws.native, ?_, laws.snapshots⟩
    intro label world live scope frame value outcome next given
    change (outcome, next) ∈ ([] : List (HEGroundedInvocationPort.GroundedReply World)) at given
    cases given

private def call : Atom := .expression [.symbol "choose"]
private def newDef : Atom := .expression [.symbol "=", call, .symbol "later"]

private def originalDef : Atom :=
  let edit := .expression [.symbol "call-native", .symbol "model-store", .symbol "put", newDef]
  let body := .expression [.symbol "chain", edit, .var "discard", .expression [.symbol "return", .symbol "done"]]
  .expression [.symbol "=", call, .expression [.symbol "function", body]]

private def world : World := (fun label => if label then [originalDef, originalDef] else [], [])
protected def entered : Focus Bool World :=
  ⟨world, false, .work (.minimal [] [] none
    (.expression .active [.symbol "evalc", Entry.Value.ofAtom call, .grounded (.int 1)]) Frame.empty), [], [], []⟩

private def allowance : Command := ⟨32, 1024, 0, none⟩
def visible := ["outside"]
private def allow : Publication Expr → Bool := fun _ => true

private def runToEnd : Nat → Cursor code → Option (Cursor code × Nat)
  | 0, _ => none
  | fuel + 1, current =>
    if (heView (restore current.focus)).finished then some (current, 0)
    else do
      let next ← advance code source .unmarked visible allow allowance current
      let (finish, length) ← runToEnd fuel next.after
      return (finish, length + 1)

private def whole := runToEnd 96 (start code Examples.entered)

#guard whole.map (fun (finish, steps) =>
  !finish.focus.scope && (finish.focus.world.1 true) == [originalDef, originalDef, newDef, newDef] &&
    (finish.focus.world.1 false).isEmpty &&
    (finish.focus.emitted.map (Entry.Value.erase ∘ Prod.fst)) == [.symbol "done", .symbol "done"] &&
    (finish.past.flatten.map (Entry.Value.erase ∘ Prod.fst)) == [.symbol "done", .symbol "done"] &&
    finish.book.isEmpty && finish.past.length == steps && steps > 20) == some true

private def exactCount : Option Nat := do
  let (_, steps) ← whole
  report code source .unmarked visible allow (List.replicate steps allowance) Examples.entered .count

#guard exactCount == some 2
#guard (report code source .unmarked visible allow [] Examples.entered .absence).isNone

private def reachedRetry : Option (Cursor code) := do
  let child ← advance code source .unmarked visible allow allowance (start code Examples.entered)
  let frontier ← advance code source .unmarked visible allow allowance child.after
  return frontier.after

private def refusal : Option Bool := do
  let retry ← reachedRetry
  let missing := { retry with book := [] }
  return (advance code source .unmarked visible allow allowance missing).isNone &&
    (advance code source .unmarked visible allow allowance retry).isSome &&
    (advance code source .unmarked visible (fun _ => false) allowance retry).isNone

#guard refusal == some true

open TypeFramePresentation.Examples (assignmentFrame equalityFrame)

@[expose] protected def datum : Atom := .symbol "datum"
private def wantedType : Atom := .symbol "Wanted"
private def oneType : World :=
  (fun label => if label then [.expression [.symbol ":", Examples.datum, wantedType]] else [], [])

private def castFocus (frame : Frame) : Focus Bool World :=
  ⟨oneType, true, .work (.atom [] [] (Entry.Value.ofAtom Examples.datum) (.var "x") frame), [], [], []⟩

private def castAnswers (frame : Frame) : Option (List Result) :=
  report code source .unmarked visible allow [allowance, allowance] (castFocus frame) .ordered

-- These frames agree as binding theories but differ at a raw cast.
-- Only the equality frame can come from HE's reflexive unification.
#guard (castAnswers assignmentFrame).map (fun answers =>
  answers.length == 1 && answers.all (fun item => isErrorAtom item.1.erase)) == some true
#guard (castAnswers equalityFrame).map (List.map (Entry.Value.erase ∘ Prod.fst)) == some [Examples.datum]
#guard (castAnswers Spec.Eval.Completed.Controls.representedAliasFrame).map
  (List.map (Entry.Value.erase ∘ Prod.fst)) == some [Examples.datum]

-- Raw insertion alone could produce a record here, but a cast must
-- certify a finite annotated value for the alias class.
#guard (CheckedTypeComparison.compare Spec.Eval.Completed.Controls.representedAliasFrame
  (.var "x") (.expression [.symbol "Box", .var "y"])).isNone

private def castCount (frame : Frame) : Option Nat :=
  report code source .unmarked visible allow [allowance, allowance] (castFocus frame) .count

#guard castCount assignmentFrame == some 1
#guard castCount equalityFrame == some 1

private def pairType (first second : Atom) : Atom := .expression [.symbol "PairType", first, second]

private def typedWorld : World :=
  (fun label => if label then
    [.expression [.symbol ":", Examples.datum, .symbol "DifferentShape"],
     .expression [.symbol ":", Examples.datum, pairType (.symbol "Left") (.symbol "Right")],
     .expression [.symbol ":", Examples.datum, pairType (.symbol "Later") (.symbol "Later")]]
    else [], [])

private def typedCast : Focus Bool World :=
  ⟨typedWorld, true, .work (.atom [] [] (Entry.Value.ofAtom Examples.datum) (pairType (.var "x") (.var "y")) Frame.empty), [], [], []⟩

private def forwardType : Bindings := (Bindings.empty.assign "x" (.symbol "Left")).assign "y" (.symbol "Right")
private def reverseType : Bindings := (Bindings.empty.assign "y" (.symbol "Right")).assign "x" (.symbol "Left")

private def castChoice (skip : Nat) : Option Bindings := do
  let [result] ← report code source .unmarked visible allow [{ allowance with skip }, allowance] typedCast .ordered | none
  if result.1.erase == Examples.datum then some result.2.bindings else none

#guard (castChoice 0 == some forwardType && castChoice 1 == some reverseType) ||
  (castChoice 0 == some reverseType && castChoice 1 == some forwardType)
#guard (castChoice 2).isNone

private def castRequest (position : Nat) (record : Bindings) (familyIndex : Nat := 0) : Command :=
  {allowance with selection := some (.cast familyIndex (.matched position 32 record))}

private def selectedCastChoice (record : Bindings) : Option Bindings := do
  let [result] ← report code source .unmarked visible allow [castRequest 1 record, allowance] typedCast .ordered | none
  if result.1.erase == Examples.datum then some result.2.bindings else none

#guard selectedCastChoice forwardType == some forwardType
#guard selectedCastChoice reverseType == some reverseType
#guard (selectedCastChoice (forwardType.addEquality "x" "x")).isNone

private def afterFirst : Bindings := (Bindings.empty.assign "x" (.symbol "Later")).assign "y" (.symbol "Later")

#guard (advance code source .unmarked visible allow (castRequest 2 afterFirst) (start code typedCast)).isNone
#guard (advance code source .unmarked visible allow (castRequest 1 forwardType 1) (start code typedCast)).isNone
#guard (advance code source .unmarked visible (fun _ => false) (castRequest 1 forwardType) (start code typedCast)).isNone

private def negativeTypes : List Atom := [.symbol "NotWanted", .symbol "Other", .symbol "NotWanted"]
private def negativeCast : Focus Bool World :=
  ⟨(fun label => if label then negativeTypes.map (fun type => .expression [.symbol ":", Examples.datum, type]) else [], []),
    true, .work (.atom [] [] (Entry.Value.ofAtom Examples.datum) wantedType Frame.empty), [], [], []⟩

private def exhaustCast : Command := {allowance with selection := some (.cast 0 .exhausted)}

#guard (report code source .unmarked visible allow (exhaustCast :: List.replicate negativeTypes.length allowance)
    negativeCast .ordered).map
    (List.map (Entry.Value.erase ∘ Prod.fst)) ==
  some (negativeTypes.map fun type => mkError Examples.datum (.badType wantedType type))
#guard (advance code source .unmarked visible allow exhaustCast (start code typedCast)).isNone
#guard (advance code source .unmarked visible allow {exhaustCast with catalogueFuel := 0}
  (start code negativeCast)).isNone

private def completedFocus : Focus Bool World :=
  ⟨typedWorld, true, .work (.boundary [] [] none
    (.native (.symbol "producer") (some (pairType (.var "x") (.var "y"))) .completed)
    (Entry.Value.ofAtom Examples.datum) Frame.empty), [], [], []⟩

private def completedRawChoice (record : Bindings) : Option Bindings := do
  let command := {allowance with selection := some (.body (.completed (.cast 0 (.matched 1 32 record))))}
  let [result] ← report code source .unmarked visible allow [command, allowance] completedFocus .ordered | none
  if result.1.erase == Examples.datum then some result.2.bindings else none

#guard completedRawChoice forwardType == some forwardType
#guard completedRawChoice reverseType == some reverseType
#guard (completedRawChoice (reverseType.addEquality "x" "x")).isNone

private def typedFunction : Atom := .symbol "typed-function"
private def applicationType : Atom :=
  .expression [.symbol "->", Atom.atomType, pairType (.symbol "Left") (.symbol "Right")]

private def applicationWorld : World :=
  (fun label => if label then [.expression [.symbol ":", typedFunction, applicationType]] else [], [])

private def typedApplication : Focus Bool World :=
  ⟨applicationWorld, true,
    .work (.atom [] [] (.expression .active [.symbol "typed-function", Entry.Value.ofAtom Examples.datum])
      (pairType (.var "x") (.var "y")) Frame.empty), [], [], []⟩

private def applicationChoice (skip : Nat) : Option Bindings := do
  let moved ← advance code source .unmarked visible allow { allowance with skip } (start code typedApplication)
  match moved.after.focus.leaf with
  | .work (.invocations _ _ _ _ _ [argument] [frame]) =>
    if argument.erase == Examples.datum then some frame.bindings else none
  | _ => none

#guard (List.range 4).filterMap applicationChoice |>.contains forwardType
#guard (List.range 4).filterMap applicationChoice |>.contains reverseType
#guard (advance code source .unmarked visible allow { allowance with catalogueFuel := 0 }
  (start code typedApplication)).isNone

private def pickedApplication (record : Option Bindings) : Option Bindings := do
  let choose : HEScopedApplicationPort.Selection :=
    .invocation 16 ⟨0, [some (.checked [[.held]] [record])]⟩
  let moved ← advance code source .unmarked visible allow { allowance with selection := some (.interpret choose) }
    (start code typedApplication)
  match moved.after.focus.leaf with
  | .work (.invocations _ _ _ _ _ [argument] [frame]) =>
    if argument.erase == Examples.datum then some frame.bindings else none
  | _ => none

#guard pickedApplication (some forwardType) == some forwardType
#guard pickedApplication (some reverseType) == some reverseType
#guard (pickedApplication (some (forwardType.addEquality "x" "x"))).isNone
#guard (pickedApplication none).isNone

private def tupleApplication : Focus Bool World :=
  ⟨(fun _ => [], []), true,
    .work (.atom [] [] (.expression .active [.symbol "unknown", Entry.Value.ofAtom Examples.datum])
      Atom.undefinedType Frame.empty), [], [], []⟩

private def chosenStack (choice : HEScopedApplicationPort.Selection) : Option Nat :=
  (advance code source .unmarked visible allow { allowance with selection := some (.interpret choice) }
    (start code tupleApplication)).map (fun step => step.after.focus.stack.length)

#guard chosenStack .tuple == some 2
#guard chosenStack (.invocation 0 ⟨0, [none]⟩) == some 3
#guard (chosenStack (.invocation 0 ⟨0, []⟩)).isNone

private def resultType : Atom := .symbol "ResultType"
private def argumentTypes : Space := ⟨[
  .expression [.symbol ":", typedFunction, .expression [.symbol "->", pairType (.var "x") (.var "y"), resultType]],
  .expression [.symbol ":", Examples.datum, pairType (.symbol "Left") (.symbol "Right")]]⟩

private def literalArguments : Option (List Bindings) := do
  let request : HEAtomEntry.Request := ⟨[], [], .expression .active [.symbol "typed-function", Entry.Value.ofAtom Examples.datum],
    resultType, Frame.empty⟩
  let typed ← HECheckedApplicationPort.compile .kind argumentTypes .unmarked request 32
  return typed.replies.filterMap fun reply => match reply with
    | .selected _ _ _ [frame] => some frame.bindings
    | _ => none

#guard literalArguments.map (fun choices => choices.contains forwardType && choices.contains reverseType) == some true

private def reflexiveInstruction : Entry.Value :=
  .expression .active [.symbol "unify", .var "x", .var "x", .symbol "same", .symbol "wrong"]

private def chainToCast : Focus Bool World :=
  let following : Entry.Value := .expression .active [.symbol "metta", Entry.Value.ofAtom Examples.datum, .var "x", .grounded (.int 1)]
  Focus.mk oneType false (.work (.minimal [] [] none (.expression .active
    [.symbol "chain", reflexiveInstruction, .var "discard", following]) Frame.empty)) [] [] []

private def reflexiveReadouts : Option (List (List (String × Atom) × List (String × String))) :=
  (HEMinimalOffers.compile source.environment.dispatch .unmarked 8
    (.minimal [] [] none reflexiveInstruction Frame.empty)).map fun checked =>
      checked.candidates.filterMap fun chosen => match chosen.body with
      | .returning [(_, frame)] => some (frame.bindings.assignments, frame.bindings.equalities)
      | _ => none

#guard reflexiveReadouts == some [([], [("x", "x")])]

private def alternateAtUnify (current : Cursor code) : Command :=
  match current.focus.leaf with
  | .work (.minimal _ _ _ (.expression _ (.symbol "unify" :: _)) _) => { allowance with skip := 1 }
  | _ => allowance

private def replayChoice (machine : Provider Bool World) (policy : Policy) (commandAt : Cursor code → Command) :
    Nat → Cursor code → Option (List Command)
  | 0, _ => none
  | fuel + 1, current =>
    if (heView (restore current.focus)).finished then some []
    else do
      let command := commandAt current
      let next ← advance code machine policy visible allow command current
      return command :: (← replayChoice machine policy commandAt fuel next.after)

private def afterUnify (alternate : Bool) : Option (List Result) := do
  let commandAt := if alternate then alternateAtUnify else fun _ => allowance
  let commands ← replayChoice source .unmarked commandAt 64 (start code chainToCast)
  report code source .unmarked visible allow commands chainToCast .ordered

#guard (afterUnify false).map (List.map (Entry.Value.erase ∘ Prod.fst)) == some [Examples.datum]
#guard (afterUnify true).isNone

private def rawChoice : Bindings :=
  ⟨[("x", .var "x"), ("x", .var "x")], List.replicate 5 ("x", "x")⟩

private def repeatedChoice : Bindings := TypeFramePresentation.Examples.repeated 4

private def chooseRaw (record : Bindings) (current : Cursor code) : Command :=
  match current.focus.leaf with
  | .work (.minimal _ _ _ (.expression _ (.symbol "unify" :: _)) _) =>
    { allowance with catalogueFuel := 128, selection := some (.unify record) }
  | _ => allowance

private def explicitChain : Option (List Result) := do
  let commands ← replayChoice source .unmarked (chooseRaw repeatedChoice) 64 (start code chainToCast)
  report code source .unmarked visible allow commands chainToCast .ordered

-- Repeated equality edges are a legitimate exact choice. The later cast
-- sees them and succeeds, unlike the externally supplied self-assignment.
#guard explicitChain.map (fun answers =>
  match answers with
  | [answer] => answer.1.erase == Examples.datum && answer.2.bindings.equalities == repeatedChoice.equalities
  | _ => false) == some true

private def unifyFocus (instruction : Entry.Value) : Focus Bool World :=
  ⟨oneType, false, .work (.minimal [] [] none instruction Frame.empty), [], [], []⟩

private def stepsWithRaw (instruction : Entry.Value) (requested : Bindings) (fuel : Nat := 128) : Bool :=
  (advance code source .unmarked visible allow { allowance with catalogueFuel := fuel, selection := some (.unify requested) }
    (start code (unifyFocus instruction))).isSome

private def tautology : Bindings := ⟨[], [("x", "x")]⟩
private def constrained : Bindings := Bindings.empty.assign "x" (.symbol "Wanted")
private def realInstruction : Entry.Value :=
  .expression .active [.symbol "unify", .var "x", .symbol "Wanted", .symbol "same", .symbol "wrong"]

#guard stepsWithRaw reflexiveInstruction repeatedChoice
#guard !(stepsWithRaw reflexiveInstruction repeatedChoice 0)
#guard !(stepsWithRaw reflexiveInstruction rawChoice)
#guard !(stepsWithRaw reflexiveInstruction Bindings.empty)
#guard !(stepsWithRaw reflexiveInstruction ⟨[], [("x", "x"), ("new", "new")]⟩)
#guard !(stepsWithRaw reflexiveInstruction constrained)
#guard stepsWithRaw realInstruction constrained
#guard !(stepsWithRaw realInstruction tautology)
#guard !(stepsWithRaw (.symbol "unrelated") tautology)

open Spec.Eval.Steps (EquationWork)

private def produce : Atom :=
  .expression [.symbol "=", .expression [.symbol "lookup", .var "capture"], .symbol "done"]

private def equationInput : HEInvocationEntry.Input :=
  ⟨[], [], .expression .active [.symbol "lookup", .symbol "payload"], Frame.empty⟩

private def equationWorld : World := (fun label => if label then [produce, produce] else [], [])
private def equationEntry : Focus Bool World :=
  ⟨equationWorld, true, .work (HEInvocationEntry.Request.invoke equationInput (.raw none)).task, [], [], []⟩

private def groundDefinition : Atom :=
  .expression [.symbol "=", equationInput.value.erase, .symbol "done"]

private def singletonEquation : Focus Bool World :=
  { equationEntry with world := (fun label => if label then [groundDefinition] else [], []) }

private def closedEquationPort : Selector :=
  FiringSequence.PublicationSelector.closing Rows.matcher HEControlOnTransform.rules
    (fun key => key.condition.name == 9) allowance.seekFuel

/-- Readiness alone is not the claim: the reached lookup dispatches the
compiled segment and emits a one-match residual without a retry frame.
Its source debit and the live publication check remain. -/
def compiled_singleton_lookup : Option Bool := do
  let cursor := start code singletonEquation
  let command := { allowance with catalogueFuel := 128, selection := some (.equations 0 [Bindings.empty]) }
  let read ← HEReachedOffers.prepare code source .unmarked visible cursor.past
    command.catalogueFuel cursor.book cursor.focus command.selection
  let service := Rows.answers (FinitePortQueries.portPoints read.offers)
  let plan := EnteredAsks.compile Rows.matcher service (fun key => key.condition.name == 9)
    HEControlOnTransform.rules cursor.physical
  let reached := Interleaved.run (core Rows.matcher service HEControlOnTransform.rules true)
    (plan.prepare HEControlOnTransform.rules true) allowance.seekFuel (.run 1 cursor.physical)
  let residual ← FiringSequence.ClosedSelection.prepare (P := HEControlOnTransform.rules)
    plan allowance.seekFuel cursor.physical
  let selected ← residual.select allowance.seekFuel allow 0
  let published ← advanceUsing closedEquationPort code source .unmarked visible allow command cursor
  return reached.compiled == 1 && residual.debit == reached.used && published.publication.after == selected.after &&
    (advanceUsing closedEquationPort code source .unmarked visible (fun _ => false) command cursor).isNone

#guard compiled_singleton_lookup == some true

private def repeatAssignments (bindings : Bindings) (times : Nat) : Bindings :=
  ⟨(List.replicate times bindings.assignments).flatten, bindings.equalities⟩

private def equationRecords : Option (List Bindings) := do
  let domain := HECoherentEquationReplay.nameFence equationEntry [] visible
  let batches ← HEEquationOrbitPort.compile (source.environment.view equationWorld true) equationInput (.raw none) domain 128
  let base ← batches.head?
  match base.val with
  | [first, second] => some [repeatAssignments first.bindings 2, repeatAssignments second.bindings 3]
  | _ => none

private def assignAtEquation (records : List Bindings) (current : Cursor code) : Command :=
  match current.focus.leaf with
  | .work (.invocation ..) => { allowance with catalogueFuel := 128, selection := some (.equations 0 records) }
  | _ => allowance

private def exactEquationRun : Option Bool := do
  let records ← equationRecords
  let commands ← replayChoice source .unmarked (assignAtEquation records) 64 (start code equationEntry)
  let answers : List Result ← report code source .unmarked visible allow commands equationEntry .ordered
  return answers.map (fun answer => answer.2.bindings) == records &&
    answers.map (Entry.Value.erase ∘ Prod.fst) == [.symbol "done", .symbol "done"]

#guard exactEquationRun == some true

private def wrongEquationVector : Option Bool := do
  let records ← equationRecords
  let rejected := { allowance with catalogueFuel := 128, selection := some (.equations 0 (records.take 1)) }
  return (advance code source .unmarked visible allow rejected (start code equationEntry)).isNone

#guard wrongEquationVector == some true

private def snapshotWorld : World := (fun label => if label then [.symbol "live-edit"] else [], [equalityFrame])
private def snapshotEntry : Focus Bool World :=
  ⟨snapshotWorld, true, .work (.restore [.expression .active [.symbol "saved", .grounded (.int 0)]]
    [] Frame.empty), [], [], []⟩
private def restoreWith (record : Bindings) (index : Nat := 0) : Command :=
  {allowance with catalogueFuel := 128, selection := some (.snapshot (.restore index (some record)))}

private def exactRestore : Option Bool := do
  let after ← execute code source .unmarked visible allow [restoreWith rawChoice, allowance, allowance] (start code snapshotEntry)
  let [answer] := after.focus.emitted | some false
  return answer.1.erase == .symbol "saved" && answer.2.bindings == rawChoice &&
    after.focus.world.1 true == [.symbol "live-edit"] && after.focus.world.2.length == 1

#guard exactRestore == some true
#guard (advance code source .unmarked visible allow (restoreWith Bindings.empty) (start code snapshotEntry)).isNone
#guard (advance code source .unmarked visible allow (restoreWith rawChoice 1) (start code snapshotEntry)).isNone

private def rejectRestore : Option Bool := do
  let captured ← CheckedTypeChoices.select .unmarked Frame.empty (.var "x") (.symbol "old") 16 32
    (Bindings.empty.assign "x" (.symbol "old"))
  let caller ← CheckedTypeChoices.select .unmarked Frame.empty (.var "x") (.symbol "new") 16 32
    (Bindings.empty.assign "x" (.symbol "new"))
  let edited : World := (fun label => if label then [.symbol "live-edit"] else [.var "inactive"], [captured.val])
  let initial : Focus Bool World :=
    ⟨edited, true, .work (.restore [.expression .active [.symbol "saved", .grounded (.int 0)]] [] caller.val), [], [], []⟩
  let check := {allowance with selection := some (.snapshot (.restore 0 none))}
  let answer : Nat ← report code source .unmarked visible allow [check, allowance] initial .count
  let after ← execute code source .unmarked visible allow [check, allowance] (start code initial)
  return answer == 0 && after.focus.world.1 true == [.symbol "live-edit"] &&
    after.focus.world.1 false == [.var "inactive"] && after.focus.world.2.map Frame.bindings == [captured.val.bindings]

#guard rejectRestore == some true
#guard (advance code source .unmarked visible allow {allowance with selection := some (.snapshot (.restore 0 none))}
  (start code snapshotEntry)).isNone

def editThenRestore : Focus Bool World := by
  let saved := Entry.Value.expression .active [.symbol "same", .grounded (.int 0)]
  let world : World := (fun label => if label then [] else [.var "dormant"], [equalityFrame])
  exact ⟨world, true, .work (.minimal [] [] none (.expression .active [.symbol "call-native", .symbol "model-store",
    .symbol "silent-put", .var "after-edit"]) Frame.empty),
    [.append (.restore [saved, saved] [] Frame.empty)], [], []⟩

private def liveScript : List Command :=
  [allowance, allowance, restoreWith rawChoice, restoreWith rawChoice, allowance, allowance, allowance, allowance]

private def editRestoresBy (selector : Selector) : Option Bool := do
  let before := start code editThenRestore
  let edited ← executeUsing selector code source .unmarked (visibleAt naming visible) allow (liveScript.take 1) before
  let ended ← executeUsing selector code source .unmarked (visibleAt naming visible) allow liveScript before
  let remembered := visibleAt naming visible edited
  return remembered.contains "dormant" && remembered.contains "after-edit" && remembered.contains "x" &&
    ended.focus.world.1 true == [.var "after-edit"] && ended.focus.world.1 false == [.var "dormant"] &&
    ended.focus.world.2.map Frame.bindings == [equalityFrame.bindings] &&
    ended.focus.emitted.map (Entry.Value.erase ∘ Prod.fst) == [.symbol "same", .symbol "same"] &&
    ended.focus.emitted.map (Frame.bindings ∘ Prod.snd) == [rawChoice, rawChoice] &&
    ((ended.past.filter fun batch => !batch.isEmpty).map List.length == [1, 1]) &&
    (heView (restore ended.focus)).finished

def allEnteredPorts : Selector := specializing (fun _ => true)

#guard editRestoresBy allEnteredPorts == some true

def pinnedEdit : Cursor code → List String := visibleAt naming (entryNames naming visible editThenRestore)

private def countedEdit : Option Nat := reportWith code source .unmarked pinnedEdit allow liveScript editThenRestore .count

#guard countedEdit == some 2
#guard (reportWith code source .unmarked pinnedEdit allow (liveScript.take 5) editThenRestore .count : Option Nat).isNone
private def compiledEditCount : Option Nat :=
  reportUsing allEnteredPorts code source .unmarked pinnedEdit allow liveScript editThenRestore .count

#guard compiledEditCount == some 2
#guard (reportUsing allEnteredPorts code source .unmarked pinnedEdit allow (liveScript.take 5)
  editThenRestore .absence : Option Bool).isNone
#guard (reportUsing allEnteredPorts code source .unmarked pinnedEdit (fun _ => false) liveScript
  editThenRestore .count : Option Nat).isNone

/-- This host's actual two spaces, saved frames and native writes
instantiate the report theorem for the independent source semantics. -/
theorem live_edit_reports_iff (demand : Demand) (answer : Mettapedia.GSLT.Contracts.OccurrenceObservers.Result Result demand) :
    reports (completed (sys := HEWorldStepRenaming.sourceTheory source.environment .unmarked)
      heView (·.finished = true) heEmit (restore editThenRestore)) demand answer ↔
    ∃ trace final commands after names, observe demand trace = answer ∧
      executeWith code source .unmarked pinnedEdit (fun _ => true) commands (start code editThenRestore) = some after ∧
      Linked naming (entryNames naming visible editThenRestore) names final trace after ∧
      reportWith code source .unmarked pinnedEdit (fun _ => true) commands editThenRestore demand =
        some (observe demand (HEWorldStepRenaming.renameTrace names trace)) := by
  exact (reports_congr (HEWorldStepRenaming.source_trace_iff source.environment .unmarked (restore editThenRestore))
    demand answer).trans (HEReachedLiveReplay.reports_iff code source .unmarked naming visible source_reads
    editThenRestore rfl demand answer)

theorem compiled_live_edit_reports_iff (demand : Demand)
    (answer : Mettapedia.GSLT.Contracts.OccurrenceObservers.Result Result demand) :
    reports (completed (sys := HEWorldStepRenaming.sourceTheory source.environment .unmarked)
      heView (·.finished = true) heEmit (restore editThenRestore)) demand answer ↔
    ∃ trace final commands after names, observe demand trace = answer ∧
      executeUsing allEnteredPorts code source .unmarked pinnedEdit (fun _ => true)
        commands (start code editThenRestore) = some after ∧
      Linked naming (entryNames naming visible editThenRestore) names final trace after ∧
      reportUsing allEnteredPorts code source .unmarked pinnedEdit (fun _ => true) commands editThenRestore demand =
        some (observe demand (HEWorldStepRenaming.renameTrace names trace)) := by
  simpa only [executeUsing_eq, reportUsing_eq] using (live_edit_reports_iff demand answer)

private def emitter : Atom := .symbol "host-emit"
private def emitCall : Entry.Value := .expression .active [.symbol "host-emit"]
private def nativeCaller := Spec.Eval.Completed.Controls.heldFrame
private def produced : Bindings := Bindings.empty.assign "q" (.symbol "learned")
private def good : Entry.Value × Bindings :=
  (.expression .held [.symbol "Pair", .var "x", .var "q"], produced)
private def bad : Entry.Value × Bindings :=
  (.symbol "incompatible", Bindings.empty.assign "x" (.symbol "incompatible"))

private def produceGrounded : HEGroundedInvocationPort.GroundedList Bool World :=
  fun label world _ _ _ value =>
    if label && value.erase == emitCall.erase then
      [(.ok [good, bad, good], (Function.update world.1 true (world.1 true ++ [.symbol "visited"]), world.2)),
        (.noReduce, world)]
    else []

private def groundedDispatch : Spec.Eval.GroundedDispatch where
  executable op := op = emitter
  outcome _ _ _ := False
  valueProvenance _ _ := .completed
  bindingMode _ _ := .materialized

private def groundedBase := { base with dispatch := groundedDispatch }

private def machine : Provider Bool World where
  base := HEGroundedInvocationPort.listEnvironment groundedBase produceGrounded
  native := fetch
  profile := .kind
  arguments := rfl
  lookup := rfl
  callable op := inferInstanceAs (Decidable (op = emitter))
  grounded := HEGroundedInvocationPort.Reader.ofList
    (HEFinitePorts.listService groundedBase.services fetch) produceGrounded
  snapshots := some ⟨_, rfl, CheckedSnapshotFrames.appendModel Bool Base⟩
  contexts := [false, true]
  context_complete label := by cases label <;> simp

private def groundedEntry : Focus Bool World :=
  ⟨(fun label => if label then [] else [.symbol "untouched"], []),
    true, .work (.invocation [] [] none emitCall nativeCaller), [], [], []⟩

private def groundedRecords : List Bindings :=
  let conjunction := CheckedNativeOutcome.conjoined produced nativeCaller.bindings
  [repeatAssignments conjunction 2, repeatAssignments conjunction 3]

private def chooseGrounded (records : List Bindings) (index : Nat := 0) : Command :=
  {allowance with catalogueFuel := 128, selection := some (.grounded index 128 records)}

private def exactGrounded : Option Bool := do
  let commands ← replayChoice machine .ready (fun current =>
    match current.focus.leaf with
    | .work (.invocation ..) => chooseGrounded groundedRecords
    | _ => allowance) 64 (start code groundedEntry)
  let after ← execute code machine .ready visible allow commands (start code groundedEntry)
  return (heView (restore after.focus)).finished &&
    after.focus.emitted.map (fun answer => answer.2.bindings) == groundedRecords &&
    after.focus.emitted.all (fun result =>
      match result.1 with
      | .expression .held [.symbol "Pair", .expression .held _, .symbol "learned"] => true
      | _ => false) &&
    after.focus.world.1 true == [.symbol "visited"] && after.focus.world.1 false == [.symbol "untouched"]

#guard exactGrounded == some true
#guard (advance code machine .ready visible allow (chooseGrounded (groundedRecords.take 1))
  (start code groundedEntry)).isNone
#guard (advance code machine .ready visible allow (chooseGrounded [repeatAssignments nativeCaller.bindings 2] 1)
  (start code groundedEntry)).isNone
#guard (advance code machine .ready visible allow (chooseGrounded [nativeCaller.bindings] 1)
  (start code groundedEntry)).isSome

end Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedExecution.Examples
