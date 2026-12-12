module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedPortReplay

/-! The reached snapshot and grounded ports execute exact records
without delegating the world edge, the occurrence order, or the
publication decision to the proposal. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedRecordReplay

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Spec.Eval Spec.Eval.Completed
open RecursiveTasks.Contextual (Task Continuation)
open HEFocused (Focus Leaf)
open HEInvocationEntry (Input Mode Request)
open HENativeOnTransform (Presentation)
open HEReachedOffers (Provider Work Destination)
open HEReachedExecution (Cursor advance)
open HEReachedPortReplay (Built from_work show_work)
open HECoherentEquationReplay (nameFence keeps_interface)
open HEWorldStepRenaming (renameFocus)
open HECheckedApplicationPort (selectionReply)
open Mettapedia.Machines.NameSupplies.OrbitRepresentatives (Fixes)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)
open Mettapedia.Machines.TIsa.Derivation.Conditions

variable {Context World : Type}

theorem restore_selected (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (status : Entry.Status) (value : Entry.Value) (payload : GroundedValue)
    (rest : List Entry.Value) (saved : List Result) (caller captured after : Frame)
    (active : before.focus.leaf = .work (.restore (.expression status [value, .grounded payload] :: rest) saved caller))
    {provider : HESnapshotOffers.Provider source.environment.services} (usable : source.snapshots = some provider)
    {read : Cover (provider.model.restore before.focus.scope before.focus.world payload)}
    (observed : provider.reader.restore before.focus.scope before.focus.world payload = some read)
    (loaded : provider.model.restore before.focus.scope before.focus.world payload captured)
    (merged : Frame.SnapshotMergeRel p captured caller after) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      step.after.focus = {before.focus with leaf := .work (.restore rest ((value, after) :: saved) caller)} := by
  let state := before.focus
  let task := Task.restore (.expression status [value, .grounded payload] :: rest) saved caller
  let fence := nameFence state before.past visible
  obtain ⟨index, fuel, ready⟩ := HESnapshotOffers.select_eventually provider p state.world state.scope status value payload
    rest saved caller captured after observed loaded merged
  obtain ⟨packet, compiled, next, body, front⟩ := ready fuel le_rfl
  let checked : HEReachedPortReplay.Prepared source p visible fuel before task := .selectedSnapshot packet
  have built : Built checked (some (.snapshot (.restore index (some after.bindings)))) :=
    HEReachedOffers.prepare_selectedSnapshot source p state.world state.scope fence fuel before.book task
      (.restore index (some after.bindings)) usable compiled
  let destination : Destination Context World :=
    ⟨⟨packet.next, state.scope, packet.body, packet.front ++ state.stack, state.parents, state.emitted⟩, []⟩
  have present : destination ∈ checked.destinations state.stack state.parents state.emitted :=
    List.mem_singleton_self _
  have fired : HEExecutablePorts.EncodedFiring code (checked.offers code) before.physical destination.focus :=
    HESnapshotOffers.fires_packet code source.environment p state.world state.scope task [packet] state.stack state.parents
      state.emitted before.ready (show_work before active) (List.mem_singleton_self _)
  obtain ⟨command, step, ran, reached⟩ := from_work code source p visible fuel before active built present fired
  exact ⟨command, step, ran, by simpa only [destination, next, body, front, List.nil_append] using reached⟩

/-- Each snapshot step is realized on the reached world with its exact
frame. The host hypothesis concerns only its capture and restore reads. -/
theorem snapshot_move (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (task : Task)
    (active : before.focus.leaf = .work task) (supported : HESnapshotEntry.covered task = true)
    {provided : HESnapshotOffers.Provider source.environment.services} (uses : source.snapshots = some provided)
    (available : CheckedSnapshotFrames.Reader.Available provided.reader)
    {after : Focus Context World} (moved : HEExecutablePorts.Move source.environment p before.focus after) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧ step.after.focus = after := by
  let state := before.focus
  let fence := nameFence state before.past visible
  obtain ⟨next, usable, front, planned, rfl⟩ := (HESnapshotEntry.step_iff source.environment p task supported state.world
    state.scope state.stack state.parents state.emitted after).mp (by
      rw [← HEReachedPortReplay.task_eq state active]
      exact moved)
  obtain ⟨choice, fuel, packet, checked, exactWorld, exactBody, exactFront⟩ :=
    HESnapshotOffers.replay_plan provided p state.world state.scope available planned
  let prepared : HEReachedPortReplay.Prepared source p visible fuel before task := .selectedSnapshot packet
  have built : Built prepared (some (.snapshot choice)) :=
    HEReachedOffers.prepare_selectedSnapshot source p state.world state.scope fence fuel before.book task choice uses checked
  let dest : Destination Context World :=
    ⟨⟨packet.next, state.scope, packet.body, packet.front ++ state.stack, state.parents, state.emitted⟩, []⟩
  have present : dest ∈ prepared.destinations state.stack state.parents state.emitted := List.mem_singleton_self _
  obtain ⟨command, step, ran, reached⟩ := from_work code source p visible fuel before active built present
    (HESnapshotOffers.fires_packet code source.environment p state.world state.scope task [packet] state.stack
      state.parents state.emitted before.ready (show_work before active) (List.mem_singleton_self _))
  exact ⟨command, step, ran, by simpa only [dest, exactWorld, exactBody, exactFront] using reached⟩

/-- Once the actual producer batch has passed its ordinary checks,
every source plan of a returned outcome has a command with the
same reached world and the exact selected continuation records. -/
theorem grounded_selected (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (input : Input) (mode : Mode)
    (active : before.focus.leaf = .work (Request.invoke input mode).task)
    {call : HEGroundedInvocationPort.Call source.environment.dispatch input mode}
    (route : HEInvocationOffers.choose source.environment.dispatch source.callable input mode = .grounded call)
    {fuel : Nat}
    {catalogue : HEGroundedInvocationPort.Catalogue source.environment.services source.environment.dispatch p
      before.focus.world before.focus.scope input mode call}
    (compiled : HEGroundedInvocationPort.compile source.environment.services source.environment.dispatch source.grounded p
      before.focus.world before.focus.scope input mode call fuel = some catalogue)
    {outcome : GroundedResult Entry.Value} {updated : World} {plan : NativeReplyPlan}
    (produced : source.environment.services.groundedAt before.focus.scope before.focus.world input.live input.scope
      input.frame input.value outcome updated)
    (valid : NativeOutcomeRel p source.environment.dispatch call.operator call.arguments input.value mode.expected input.frame outcome plan) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      step.after.focus = {before.focus with
        world := updated
        leaf := HEGroundedInvocationPort.nextLeaf source.environment.dispatch input mode call plan} := by
  let state := before.focus
  let env := source.environment
  let task := (Request.invoke input mode).task
  obtain ⟨entry, listed, raw⟩ := catalogue.covers outcome updated produced
  obtain ⟨index, indexed⟩ := List.mem_iff_getElem?.mp listed
  have sourcePlan : NativeOutcomeRel p env.dispatch call.operator call.arguments input.value mode.expected input.frame entry.raw.1 plan := by
    rw [show entry.raw.1 = outcome from congrArg Prod.fst raw]
    exact valid
  obtain ⟨recordFuel, enough⟩ := entry.select_eventually sourcePlan
  obtain ⟨picked, checked, sameReply, exactPlan⟩ := enough recordFuel le_rfl
  let expanded : HEReachedPortReplay.Prepared source p visible fuel before task := .selectedGrounded input mode picked
  have built : Built expanded (some (.grounded index recordFuel (CheckedNativeOutcome.planRecords plan))) :=
    HEReachedOffers.prepare_selectedGrounded source p state.world state.scope (nameFence state before.past visible)
      fuel before.book input mode route compiled index recordFuel _ indexed checked
  let destination : Destination Context World :=
    ⟨⟨picked.raw.2, state.scope, HEGroundedInvocationPort.nextLeaf env.dispatch input mode call picked.plan,
      state.stack, state.parents, state.emitted⟩, []⟩
  have scheduled : HEInvocationEntry.continuation p env.dispatch (.invoke input mode) picked.reply.reply =
      some (HEGroundedInvocationPort.nextLeaf env.dispatch input mode call picked.plan, []) :=
    HEGroundedInvocationPort.native_continuation p env.dispatch input mode call picked.plan
  have present : destination ∈ expanded.destinations state.stack state.parents state.emitted :=
    Work.selectedGrounded_destination (source := source) (retained := nameFence state before.past visible) (allowance := fuel)
      picked scheduled state.stack state.parents state.emitted
  have fired : HEExecutablePorts.EncodedFiring code (expanded.offers code) before.physical destination.focus :=
    picked.reply.fires_in code scheduled state.stack state.parents state.emitted _ (fun _ member => member)
      before.ready (show_work before active)
  obtain ⟨command, step, ran, reached⟩ := from_work code source p visible fuel before active built present fired
  have nextWorld : picked.raw.2 = updated := congrArg Prod.snd (sameReply.trans raw)
  exact ⟨command, step, ran, by simpa only [destination, exactPlan, nextWorld] using reached⟩

/-- A licensed grounded edge of the reached invocation runs whenever the
producer has an exact finite read. Its route, catalogue and exact plan are
computed and checked; an accepted catalogue is not a source hypothesis. -/
theorem grounded_reply (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (input : Input) (mode : Mode)
    (active : before.focus.leaf = .work (Request.invoke input mode).task)
    {operator : Atom} {arguments : List Atom}
    {plan : NativeReplyPlan} {updated : World} {body : Leaf} {front : List Continuation}
    (licensed : HEInvocationEntry.Licensed source.environment p before.focus.world before.focus.scope
      (.invoke input mode) (.native operator arguments plan) updated)
    (planned : HEInvocationEntry.continuation p source.environment.dispatch (.invoke input mode)
      (.native operator arguments plan) = some (body, front))
    (available : ∃ receipt, source.grounded.read before.focus.scope before.focus.world input.live input.scope
      input.frame input.value = some receipt) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      step.after.focus = {before.focus with
        world := updated
        leaf := body
        stack := front ++ before.focus.stack} := by
  let chosen := HEInvocationOffers.choose source.environment.dispatch source.callable input mode
  have grounded : chosen.lane = .grounded :=
    (Option.some.inj (HEInvocationOffers.Route.covers_lane chosen licensed)).symm
  obtain ⟨call, route⟩ := chosen.grounded_of_lane grounded
  obtain ⟨_, shape, _, outcome, produced, valid⟩ := licensed
  obtain ⟨rfl, rfl⟩ := List.cons.inj (Atom.expression.inj (shape.symm.trans call.shape))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
    ((HEGroundedInvocationPort.native_continuation p source.environment.dispatch input mode call plan).symm.trans planned))
  obtain ⟨_, observed⟩ := available
  obtain ⟨lower, ready⟩ := HEGroundedInvocationPort.compile_eventually source.environment.services source.environment.dispatch
    source.grounded p before.focus.world before.focus.scope input mode call observed
  obtain ⟨_, compiled⟩ := ready lower le_rfl
  simpa only [List.nil_append] using grounded_selected code source p visible before input mode active route compiled produced valid

theorem grounded_move (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (input : Input) (mode : Mode)
    (active : before.focus.leaf = .work (Request.invoke input mode).task)
    (call : HEGroundedInvocationPort.Call source.environment.dispatch input mode)
    (available : ∃ receipt, source.grounded.read before.focus.scope before.focus.world input.live input.scope
      input.frame input.value = some receipt)
    {target : Focus Context World} (moved : HEExecutablePorts.Move source.environment p before.focus target) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧ step.after.focus = target := by
  let state := before.focus
  have entry : state = HEGroundedInvocationPort.entry state.world state.scope input mode state.stack state.parents state.emitted := by
    unfold HEGroundedInvocationPort.entry
    rw [← active]
  have sourceStep : HEExecutablePorts.Move source.environment p
      (HEGroundedInvocationPort.entry state.world state.scope input mode state.stack state.parents state.emitted) target := by
    rw [← entry]
    exact moved
  obtain ⟨reply, next, body, front, legal, planned, reached⟩ :=
    (HEInvocationEntry.step_iff source.environment p (.invoke input mode) state.world state.scope
      state.stack state.parents state.emitted target).mp sourceStep
  obtain ⟨plan, rfl⟩ := HEGroundedInvocationPort.licensed_is_native source.environment p state.world state.scope input mode call legal
  obtain ⟨command, step, ran, shown⟩ := grounded_reply code source p visible before input mode active legal planned available
  exact ⟨command, step, ran, shown.trans reached.symm⟩

theorem atom_reply (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (request : HEAtomEntry.Request)
    (active : before.focus.leaf = .work request.task) (fuel : Nat)
    (selected : HEAtomCatalogue.CheckedReply source.environment before.focus.world before.focus.scope p request)
    {choice : Option HEReachedOffers.RecordChoice}
    (built : Built (visible := visible) (fuel := fuel) (before := before) (.selectedAtom request selected) choice) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      step.after.focus = HEAtomCatalogue.resumed before.focus.world before.focus.scope p request
        selected.val before.focus.stack before.focus.parents before.focus.emitted := by
  let state := before.focus
  let work : HEReachedPortReplay.Prepared source p visible fuel before request.task := .selectedAtom request selected
  let dest : Destination Context World :=
    ⟨HEAtomCatalogue.resumed state.world state.scope p request selected.val state.stack state.parents state.emitted, []⟩
  have present : dest ∈ work.destinations state.stack state.parents state.emitted := List.mem_singleton_self _
  have shown : Rows.bagOf before.physical =
      {HEAtomOnTransform.requestAtom code request state.world state.scope state.stack state.parents state.emitted} := by
    simpa only [HEControlOnTransform.encode_atom] using show_work before active
  exact from_work code source p visible fuel before active built present
    (selected.fires code state.stack state.parents state.emitted before.ready shown)

/-- Given a reached family and a checked negative prefix, replay any exact
legal selected cast frame. This does not assume that its full catalogue
of alternative presentations has been accepted. -/
theorem cast_selected (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (request : HEAtomEntry.Request)
    (active : before.focus.leaf = .work request.task) (casting : request.action p .cast)
    (earlierFuel familyIndex : Nat) (earlier later : List Atom) (actual : Atom) (after : Frame)
    (read : (HEScopedCastPort.families (nameFence before.focus before.past visible)
      (source.environment.view before.focus.world before.focus.scope) p request).values[familyIndex]? =
        some (earlier ++ actual :: later))
    {negative : PLift (∀ tested ∈ earlier, ∀ out, ¬p.matching.Rel request.expected tested request.frame.bindings out)}
    (skipped : CheckedCastChoices.rejectPrefix p request.frame request.expected earlierFuel earlier = some negative)
    (chosen : Frame.TypeRenewRel p request.expected actual request.frame after) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      step.after.focus = HEAtomCatalogue.resumed before.focus.world before.focus.scope p request
        (.cast [castResult (request.read p) (request.read p).erase after]) before.focus.stack before.focus.parents before.focus.emitted := by
  let state := before.focus
  let fence := nameFence state before.past visible
  obtain ⟨recordFuel, canRun⟩ := HEScopedCastPort.select_eventually source.environment source.lookup state.world state.scope p
    request fence earlierFuel familyIndex earlier later actual after casting read skipped chosen
  obtain ⟨compiled, ready, values⟩ := canRun recordFuel le_rfl
  let picked : HEAtomCatalogue.CheckedReply source.environment state.world state.scope p request :=
    ⟨.cast compiled.values, compiled.allowed⟩
  have built : Built (visible := visible) (fuel := earlierFuel) (before := before)
      (.selectedAtom request picked) (some (.cast familyIndex (.matched earlier.length recordFuel after.bindings))) :=
    HEReachedOffers.prepare_selectedCast source p state.world state.scope fence earlierFuel before.book request
      familyIndex (.matched earlier.length recordFuel after.bindings) ready
  obtain ⟨command, step, ran, reached⟩ := atom_reply code source p visible before request active earlierFuel picked built
  exact ⟨command, step, ran, by simpa only [picked, values] using reached⟩

/-- Replay a reached cast with any licensed earlier-type exclusions.
The executable command checks those exclusions and retains the exact
selected record, in both raw and finite matching policies. -/
theorem cast_after_denied_prefix (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (request : HEAtomEntry.Request)
    (active : before.focus.leaf = .work request.task) (casting : request.action p .cast)
    (familyIndex : Nat) (earlier later : List Atom) (actual : Atom) (after : Frame)
    (read : (HEScopedCastPort.families (nameFence before.focus before.past visible)
      (source.environment.view before.focus.world before.focus.scope) p request).values[familyIndex]? =
        some (earlier ++ actual :: later))
    (denied : ∀ tested ∈ earlier, ∀ out,
      ¬p.matching.Rel request.expected tested request.frame.bindings out)
    (chosen : Frame.TypeRenewRel p request.expected actual request.frame after) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      step.after.focus = HEAtomCatalogue.resumed before.focus.world before.focus.scope p request
        (.cast [castResult (request.read p) (request.read p).erase after]) before.focus.stack before.focus.parents before.focus.emitted := by
  obtain ⟨fuel, enough⟩ := CheckedCastChoices.rejectPrefix_eventually
    p request.frame request.expected earlier denied
  obtain ⟨_, negative⟩ := enough fuel le_rfl
  exact cast_selected code source p visible before request active casting fuel familyIndex earlier later actual after read negative chosen

/-- Finite inconsistent prior types cannot delay a licensed cast forever.
The command builds their negative evidence, then checks the selected record. -/
theorem cast_finite_prefix (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (request : HEAtomEntry.Request)
    (active : before.focus.leaf = .work request.task) (casting : request.action p .cast)
    (familyIndex : Nat) (earlier later : List Atom) (actual : Atom) (after : Frame)
    (read : (HEScopedCastPort.families (nameFence before.focus before.past visible)
      (source.environment.view before.focus.world before.focus.scope) p request).values[familyIndex]? =
        some (earlier ++ actual :: later))
    (finite : p.matching = .finite) (incompatible : CheckedCastChoices.IncompatiblePrefix request.frame request.expected earlier)
    (chosen : Frame.TypeRenewRel p request.expected actual request.frame after) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      step.after.focus = HEAtomCatalogue.resumed before.focus.world before.focus.scope p request
        (.cast [castResult (request.read p) (request.read p).erase after]) before.focus.stack before.focus.parents before.focus.emitted := by
  obtain ⟨fuel, enough⟩ := CheckedCastChoices.rejectPrefix_eventually_incompatible
    p request.frame request.expected earlier finite incompatible
  obtain ⟨_, negative⟩ := enough fuel le_rfl
  exact cast_selected code source p visible before request active casting fuel familyIndex earlier later actual after read negative chosen

/-- Every cast move of the scoped source can supply a command at the
actual reached focus. In particular, an all-negative family is a real
result, not a deferral or a failure to enumerate other families. -/
theorem cast_move (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (request : HEAtomEntry.Request)
    (active : before.focus.leaf = .work request.task) (casting : request.action p .cast)
    {after : Focus Context World} (moved : HEExecutablePorts.Move source.environment p before.focus after) :
    ∃ adjust : Equiv.Perm String, Fixes (nameFence before.focus before.past visible) adjust ∧
      ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
        step.after.focus = renameFocus adjust (Equiv.refl World) after := by
  let state := before.focus
  let env := source.environment
  let entered := HEAtomCatalogue.entry state.world state.scope request state.stack state.parents state.emitted
  let fence := nameFence state before.past visible
  have atEntry : state = entered := HEReachedPortReplay.task_eq state active
  have localMove : HEExecutablePorts.Move env p entered after := by
    rw [← atEntry]
    exact moved
  obtain ⟨reply, licensed, rfl⟩ :=
    (HEAtomEntry.step_iff env p request state.world state.scope state.stack state.parents state.emitted after).mp localMove
  cases reply with
  | deliver | tuple _ _ | selected _ _ _ _ | fallback _ _ _ | failed _ _ _ =>
    cases Entry.functional casting licensed.1
  | cast values =>
    obtain ⟨adjust, fixed, familyIndex, choice, lower, ready⟩ :=
      HEScopedCastPort.select_batch_eventually env source.lookup state.world state.scope p request fence licensed
    obtain ⟨compiled, checked, exactBatch⟩ := ready lower le_rfl
    let picked : HEAtomCatalogue.CheckedReply env state.world state.scope p request := ⟨.cast compiled.values, compiled.allowed⟩
    have built : Built (visible := visible) (fuel := lower) (before := before)
        (.selectedAtom request picked) (some (.cast familyIndex choice)) :=
      HEReachedOffers.prepare_selectedCast source p state.world state.scope fence lower before.book request familyIndex choice checked
    obtain ⟨command, step, ran, reached⟩ := atom_reply code source p visible before request active lower picked built
    have keeps : Fixes (nameFence entered before.past visible) adjust := by rw [← atEntry]; exact fixed
    obtain ⟨_, stays, _⟩ := keeps_interface entered before.past visible keeps
    have renamed := HEScopedCastPort.rename_resumed_cast state.world state.scope p request
      state.stack state.parents state.emitted values adjust stays
    exact ⟨adjust, fixed, command, step, ran, by
      change step.after.focus = renameFocus adjust (Equiv.refl World)
        (HEAtomCatalogue.resumed state.world state.scope p request (.cast values) state.stack state.parents state.emitted)
      rw [reached, renamed]
      simp only [picked, exactBatch, state]⟩

/-- Replay the reached application of a chosen signature, or the result
of a checked exhausted scan. The chosen names are one adjustment of the
entire outcome, fixing the reached request and its existing observations. -/
theorem application_selection (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (request : HEAtomEntry.Request)
    (active : before.focus.leaf = .work request.task) (interpreting : request.action p .interpret)
    (status : Entry.Status) (head : Entry.Value) (arguments : List Entry.Value)
    (shape : request.read p = .expression status (head :: arguments)) {outcome : InvocationSelection}
    (licensed : source.environment.arguments.selection (source.environment.view before.focus.world before.focus.scope)
      source.environment.lookup p request.live request.scope (request.read p).erase head.erase
      request.expected request.frame outcome) :
    ∃ adjust : Equiv.Perm String, Fixes (nameFence before.focus before.past visible) adjust ∧
      ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
        step.after.focus = renameFocus adjust (Equiv.refl World) (HEAtomCatalogue.resumed
          before.focus.world before.focus.scope p request (selectionReply head arguments outcome)
          before.focus.stack before.focus.parents before.focus.emitted) := by
  let state := before.focus
  let env := source.environment
  let fence := nameFence state before.past visible
  obtain ⟨adjust, fixed, depth, budget, recipe, ready⟩ := HEScopedApplicationPort.select_eventually env source.profile
    source.arguments source.lookup state.world state.scope p request fence interpreting status head arguments shape licensed
  obtain ⟨picked, checked, reply⟩ := ready budget le_rfl
  have built := HEReachedOffers.prepare_selectedApplication source p state.world state.scope fence budget before.book request
    (.invocation depth recipe) checked
  obtain ⟨command, step, ran, reached⟩ :=
    atom_reply code source p visible before request active budget picked built
  let entered := HEAtomCatalogue.entry state.world state.scope request state.stack state.parents state.emitted
  have there : state = entered := HEReachedPortReplay.task_eq state active
  have retained : Fixes (nameFence entered before.past visible) adjust := by
    rw [← there]
    exact fixed
  obtain ⟨_, stays, _⟩ := keeps_interface entered before.past visible retained
  have renamed := HEScopedApplicationPort.rename_resumed_selection state.world state.scope p request
    state.stack state.parents state.emitted adjust stays status head arguments shape outcome
  exact ⟨adjust, fixed, command, step, ran, reached.trans ((congrArg
    (fun answer => HEAtomCatalogue.resumed state.world state.scope p request answer state.stack state.parents state.emitted)
    reply).trans renamed.symm)⟩

theorem application_tuple (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (request : HEAtomEntry.Request)
    (active : before.focus.leaf = .work request.task) (head : Entry.Value) (arguments : List Entry.Value)
    (licensed : HEAtomEntry.Licensed source.environment.arguments (source.environment.view before.focus.world before.focus.scope)
      source.environment.lookup p request (.tuple head arguments)) :
    ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
      step.after.focus = HEAtomCatalogue.resumed before.focus.world before.focus.scope p request
        (.tuple head arguments) before.focus.stack before.focus.parents before.focus.emitted := by
  let state := before.focus
  let env := source.environment
  let fence := nameFence state before.past visible
  obtain ⟨picked, checked, reply⟩ := HEScopedApplicationPort.select_tuple env source.profile source.arguments source.lookup
    state.world state.scope p request fence 0 head arguments licensed
  have built := HEReachedOffers.prepare_selectedApplication source p state.world state.scope fence 0 before.book request .tuple checked
  obtain ⟨command, step, ran, reached⟩ := atom_reply code source p visible before request active 0 picked built
  exact ⟨command, step, ran, reached.trans (congrArg
    (fun answer => HEAtomCatalogue.resumed state.world state.scope p request answer state.stack state.parents state.emitted) reply)⟩

/-- Every source move at an interpreted atom entry gets an executable
command. No complete raw-record catalogue is needed. -/
theorem interpret_move (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (request : HEAtomEntry.Request)
    (active : before.focus.leaf = .work request.task) (interpreting : request.action p .interpret)
    {after : Focus Context World} (moved : HEExecutablePorts.Move source.environment p before.focus after) :
    ∃ adjust : Equiv.Perm String, Fixes (nameFence before.focus before.past visible) adjust ∧
      ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
        step.after.focus = renameFocus adjust (Equiv.refl World) after := by
  let state := before.focus
  let env := source.environment
  let entered := HEAtomCatalogue.entry state.world state.scope request state.stack state.parents state.emitted
  have atEntry : state = entered := HEReachedPortReplay.task_eq state active
  have localMove : HEExecutablePorts.Move env p entered after := by
    rw [← atEntry]
    exact moved
  obtain ⟨reply, licensed, rfl⟩ :=
    (HEAtomEntry.step_iff env p request state.world state.scope state.stack state.parents state.emitted after).mp localMove
  have select (head : Entry.Value) (arguments : List Entry.Value)
      (seen : request.expression p head arguments) (outcome : InvocationSelection)
      (allowed : env.arguments.selection (env.view state.world state.scope)
        env.lookup p request.live request.scope (request.read p).erase head.erase request.expected request.frame outcome) :
      ∃ adjust : Equiv.Perm String, Fixes (nameFence state before.past visible) adjust ∧
        ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
          step.after.focus = renameFocus adjust (Equiv.refl World) (HEAtomCatalogue.resumed state.world state.scope
            p request (selectionReply head arguments outcome) state.stack state.parents state.emitted) := by
    obtain ⟨status, shape⟩ := seen
    exact application_selection code source p visible before request active interpreting status head arguments shape allowed
  cases reply with
  | deliver => cases Entry.functional interpreting licensed.1
  | cast _ => cases Entry.functional interpreting licensed.1
  | tuple head args =>
    obtain ⟨command, step, ran, reached⟩ := application_tuple code source p visible before request active head args licensed
    exact ⟨Equiv.refl String, fun _ _ => rfl, command, step, ran, by
      rw [HEWorldStepRenaming.renameFocus_refl]
      exact reached⟩
  | selected head args signature frames =>
    exact select head args licensed.2.1 (.selected signature frames) licensed.2.2
  | fallback head args errors =>
    exact select head args licensed.2.1 (.exhausted errors true) licensed.2.2
  | failed head args errors =>
    exact select head args licensed.2.1 (.exhausted errors false) licensed.2.2

/-- The reached atom port is complete for its source moves: classification,
ordinary delivery, selected casts and interpreted entry all use the same
command and publication machinery. -/
theorem atom_move (code : Presentation Context World) (source : Provider Context World) (p : Policy)
    (visible : List String) (before : Cursor code) (request : HEAtomEntry.Request)
    (active : before.focus.leaf = .work request.task)
    {after : Focus Context World} (moved : HEExecutablePorts.Move source.environment p before.focus after) :
    ∃ adjust : Equiv.Perm String, Fixes (nameFence before.focus before.past visible) adjust ∧
      ∃ command step, advance code source p visible (fun _ => true) command before = some step ∧
        step.after.focus = renameFocus adjust (Equiv.refl World) after := by
  let classification := EntryClassification.classify p.reentry (request.read p).status (request.read p).erase request.expected
  have licensed : request.action p classification.val := classification.property
  cases action : classification.val with
  | cast => exact cast_move code source p visible before request active (action ▸ licensed) moved
  | interpret => exact interpret_move code source p visible before request active (action ▸ licensed) moved
  | deliver =>
    have delivery : request.action p .deliver := action ▸ licensed
    let state := before.focus
    let fence := nameFence state before.past visible
    let space := source.environment.view state.world state.scope
    have computed := HEScopedAtomPort.prepares_delivery fence source.profile space p request 0 delivery
    have past : HECoherentTraceNames.Batches (Equiv.refl String) before.past before.past :=
      MachineReports.UpToRenaming.forall₂_refl_of (fun answers => by
        apply MachineReports.UpToRenaming.forall₂_refl_of
        intro answer
        simpa only [HECoherentTraceNames.Row, Result.rename_id] using
          MachineReports.UpToRenaming.Presents.refl answer) before.past
    obtain ⟨adjust, fixed, _, command, step, ran, exactFocus⟩ :=
      HEReachedPortReplay.atom_from_prepare code source p visible 0 before request active computed past moved
    exact ⟨adjust, fixed, command, step, ran, exactFocus⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedRecordReplay
