module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.HEMachine
public import Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings
public import Mettapedia.Languages.MeTTa.HE.Eval
public import Mettapedia.Languages.MeTTa.ContextualTransform.HEWorldControls
public import Mettapedia.Languages.MeTTa.HE.RetainedNativeDispatchControls
public import Mettapedia.Languages.MeTTa.PeTTa.StreamingOnTheStep
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.NamedDifferences.Quotation
import all Mettapedia.Languages.MeTTa.HE.Eval
import all Mettapedia.Languages.MeTTa.HE.TypeCheck
import all Mettapedia.Languages.MeTTa.PeTTa.Unifying
import all Mettapedia.Languages.MeTTa.PeTTa.Streaming
import all Init.Data.Repr

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep

namespace NamedDifferences

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.MeTTa.HE (Space GroundedDispatch evalAtom Bindings)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings

section CapturedMatch

open Mettapedia.Languages.MeTTa.HE.RetainedNativeDispatchControls
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed (Frame Result SnapshotServices)
open Mettapedia.Languages.MeTTa.HE.RecursiveTasks.Contextual (Control Continuation WorldConfiguration)
open Mettapedia.Languages.MeTTa.HE.RecursiveMachine.Contextual (WorldSteps)
open Mettapedia.Languages.MeTTa.HE.RecursiveExecution.Contextual.Stateful (source_to_finished)
open Mettapedia.Languages.MeTTa.HE.Spec.Eval.Entry (Value)
open LocatedSubstitution.Authority (Ledger Ticket)
open Mettapedia.Machines.ProgressObservation (observePath)
open MeTTaCalculus.OccurrenceCommits (labels)

/-- From any representation of the prepared compound match, the joined
bindings are selected at entry. Both template continuations run on the
step and publish in the reached world; reopening after the first write
would discard the second join instead. -/
theorem captured_match_publishes_on_the_step
    {first : Store CapturedMatch.World (Control Bool) Continuation Result}
    (represented : Represents first (toWorldConfig CapturedMatch.initial)) :
    ∃ (last : Store CapturedMatch.World (Control Bool) Continuation Result) (a b : Frame),
      Relation.ReflTransGen
        (StoreStep (heWorldMachine CapturedMatch.environment.view CapturedMatch.environment.services
          CapturedMatch.environment.dispatch CapturedMatch.environment.lookup .unmarked true
          CapturedMatch.environment.arguments)) first last ∧
      Represents last (toWorldConfig ⟨CapturedMatch.finalWorld, true, .returning [], [],
        [(number 11, a), (number 20, b)]⟩) := by
  obtain ⟨a, b, source⟩ := CapturedMatch.source_runs_captured_templates
  obtain ⟨last, path, reached⟩ := he_world_source_prefix CapturedMatch.environment.arguments represented
    (source_to_finished source)
  exact ⟨last, a, b, path, reached⟩

/-- The authored effectful match publishes the two bound results in
the order of its actual firings, in the world reached by both writes. -/
theorem captured_match_reports_in_firing_order
    {first : Store CapturedMatch.World (Control Bool) Continuation Result}
    (represented : Represents first (toWorldConfig CapturedMatch.initial)) :
    let env := CapturedMatch.environment
    let M := heWorldMachine env.view env.services env.dispatch env.lookup .unmarked true env.arguments
    ∃ (last : Fired M) (path : Quiver.Path (show Fired M from first) last) (a b : Frame),
      Cell.control (.returning []) 0 ∈ labels Prod.fst last.present ∧
      observePath (publication M) path = [(number 11, a), (number 20, b)] ∧
      worldsOf (labels Prod.fst last.present) = {CapturedMatch.finalWorld} := by
  intro env M
  obtain ⟨a, b, source⟩ := CapturedMatch.source_runs_captured_templates
  obtain ⟨last, path, stopped, word, world⟩ :=
    (he_world_completed_ordered_iff (policy := .unmarked) env represented _ _).mp source
  exact ⟨last, path, a, b, stopped, word, world⟩

/-- A single HE publication path reads back from either ordering of
the initial history when only its bag was supplied. The new packet
is fixed, but the same physical path does not reconstruct old order. -/
theorem firing_path_does_not_order_the_prior_bag :
    let env := CapturedMatch.environment
    let M := heWorldMachine env.view env.services env.dispatch env.lookup .unmarked true env.arguments
    let a : Result := (number 11, Frame.empty)
    let b : Result := (number 20, Frame.empty)
    let report : Result := (number 30, Frame.empty)
    let starting : List Result → WorldConfiguration Bool CapturedMatch.World :=
      fun earlier => ⟨CapturedMatch.initialWorld, true, .returning [report], [], earlier⟩
    ∃ (first last : Fired M) (path : Quiver.Path first last),
      Represents first (toWorldConfig (starting [a, b])) ∧ Represents first (toWorldConfig (starting [b, a])) ∧
      observePath (publication M) path = [report] ∧ path.length = 1 ∧
      ∃ left right : WorldConfiguration Bool CapturedMatch.World,
        WorldSteps (admission := env.arguments) env.view env.services env.dispatch env.lookup .unmarked (starting [a, b]) left ∧
        WorldSteps (admission := env.arguments) env.view env.services env.dispatch env.lookup .unmarked (starting [b, a]) right ∧
        Represents last (toWorldConfig left) ∧ Represents last (toWorldConfig right) ∧
        left.emitted ≠ right.emitted := by
  intro env M a b report starting
  obtain ⟨first, represented⟩ := exists_represents (toWorldConfig (starting [a, b]))
  have equal : encode (toWorldConfig (starting [a, b])) = encode (toWorldConfig (starting [b, a])) :=
    (encode_eq_iff _ _).mpr ⟨rfl, rfl, rfl, by
      change (([a, b] : List Result) : Multiset Result) = ([b, a] : List Result)
      exact Multiset.coe_eq_coe.mpr (List.Perm.swap b a [])⟩
  have reverse : Represents first (toWorldConfig (starting [b, a])) :=
    ⟨represented.1, represented.2.trans equal⟩
  let next : Config CapturedMatch.World (Control Bool) Continuation Result :=
    ⟨CapturedMatch.initialWorld, .returning [], [], [a, b, report]⟩
  have moved : M.Step (toWorldConfig (starting [a, b])) next := .publish rfl
  obtain ⟨last, ⟨rule, member, commit⟩, reached⟩ :=
    machine_to_store (he_world_local true env.arguments) represented moved
  let selected : (show Fired M from first) ⟶ (show Fired M from last) := ⟨rule, member, commit⟩
  let path : Quiver.Path (show Fired M from first) (show Fired M from last) := Quiver.Path.cons .nil selected
  have exactReport := firing_emits_exact represented reached moved selected
  have word : observePath (publication M) path = [report] := by
    change (publication M selected).toList = [report]
    have appended : [a, b] ++ (publication M selected).toList = [a, b] ++ [report] := exactReport.symm
    simpa only [List.drop_left] using congrArg (fun rows : List Result => rows.drop ([a, b] : List Result).length)
      appended
  obtain ⟨left, follows, _, lrep, emittedL⟩ := he_world_firing_path_reads_ordered env.arguments represented path
  obtain ⟨right, follows', _, rrep, emittedR⟩ := he_world_firing_path_reads_ordered env.arguments reverse path
  refine ⟨first, last, path, represented, reverse, word, rfl, left, right, follows, follows', lrep, rrep, ?_⟩
  rw [emittedL, emittedR, word]
  intro same
  have firstValue := congrArg (fun rows : List Result => rows.head?.map Prod.fst) same
  simp [starting, a, b, number] at firstValue

/-- The two schedules of one retained match frontier have real admitted
executions. They reach the same world but publish different value bags.
Neither schedule reopens the match. -/
theorem captured_order_distinguished_on_the_step :
    let env := CapturedMatch.environment
    let machine := heWorldMachine env.view env.services env.dispatch env.lookup .unmarked true env.arguments
    let runs (selected output : List Result) :=
      ∃ first last : Store CapturedMatch.World (Control Bool) Continuation Result,
        Represents first (toWorldConfig (CapturedMatch.resumeAtMatch selected)) ∧
        Relation.ReflTransGen (StoreStep machine) first last ∧
        Represents last (toWorldConfig ⟨CapturedMatch.finalWorld,true,.returning [],[],output⟩)
    ∃ selected : List Result, ∃ a b : Frame,
      let left := [(number 11, a), (number 20, b)]
      let right := [(number 21, b), (number 11, a)]
      selected.length = 2 ∧ runs selected left ∧ runs selected.reverse right ∧
      ¬ (left.map (fun result => result.1.erase)).Perm (right.map (fun result => result.1.erase)) := by
  obtain ⟨selected,a,b,length,left,right,different⟩ := CapturedMatch.captured_order_can_change_bag
  refine ⟨selected,a,b,length,?_,?_,different⟩
  · obtain ⟨first, represented⟩ := exists_represents (toWorldConfig (CapturedMatch.resumeAtMatch selected))
    obtain ⟨last, path, reached⟩ := he_world_source_prefix CapturedMatch.environment.arguments represented
      (source_to_finished left)
    exact ⟨first,last,represented,path,reached⟩
  · obtain ⟨first, represented⟩ := exists_represents (toWorldConfig (CapturedMatch.resumeAtMatch selected.reverse))
    obtain ⟨last, path, reached⟩ := he_world_source_prefix CapturedMatch.environment.arguments represented
      (source_to_finished right)
    exact ⟨first,last,represented,path,reached⟩

/-- The same admitted trace can be cut after both templates have written but
before the collection is published. Resumption uses the saved answer frames.
The packed result preserves the child's answer order within the expression. -/
theorem captured_match_collects_on_the_step
    {first : Store CapturedMatch.World (Control Bool) Continuation Result}
    (represented : Represents first (toWorldConfig CapturedMatch.collectionStart)) :
    let env := CapturedMatch.environment
    let machine := heWorldMachine env.view env.services env.dispatch env.lookup .unmarked true env.arguments
    ∃ (cut last : Store CapturedMatch.World (Control Bool) Continuation Result) (a b : Frame),
      Relation.ReflTransGen (StoreStep machine) first cut ∧
      Represents cut (toWorldConfig (CapturedMatch.collectionPaused a b)) ∧
      Relation.ReflTransGen (StoreStep machine) cut last ∧
      Represents last (toWorldConfig ⟨(CapturedMatch.finalWorld.1, [a, b]), true, .returning [], [],
        [(CapturedMatch.pairs (number 11) (number 20), Frame.empty)]⟩) := by
  obtain ⟨a, b, child, _, resumed⟩ := CapturedMatch.collection_pauses_and_resumes
  obtain ⟨cut, before, paused⟩ := he_world_source_prefix CapturedMatch.environment.arguments represented child
  obtain ⟨last, after, completed⟩ := he_world_source_prefix CapturedMatch.environment.arguments paused
    (source_to_finished resumed)
  exact ⟨cut, last, a, b, before, paused, after, completed⟩

/-- The pending HE collector has an empty publication word but a
nonempty word of world changes. The resumed path publishes the one
packed result in the already reached world. -/
theorem captured_collection_shows_effects_before_publication
    {first : Store CapturedMatch.World (Control Bool) Continuation Result}
    (represented : Represents first (toWorldConfig CapturedMatch.collectionStart)) :
    let env := CapturedMatch.environment
    let M := heWorldMachine env.view env.services env.dispatch env.lookup .unmarked true env.arguments
    let project : CapturedMatch.World → List Atom := fun world => world.1 true
    let result : Result := (CapturedMatch.pairs (number 11) (number 20), Frame.empty)
    ∃ (cut last : Fired M) (firstPath : Quiver.Path (show Fired M from first) cut)
        (suffix : Quiver.Path cut last) (a b : Frame),
      let earlier := observePath (worldPublication M project) firstPath
      let later := observePath (worldPublication M project) suffix
      Represents cut (toWorldConfig (CapturedMatch.collectionPaused a b)) ∧
      Mettapedia.Languages.MeTTa.HE.RecursiveMachine.Contextual.worldObserve
        (CapturedMatch.collectionPaused a b) = none ∧
      earlier ≠ [] ∧ earlier.filterMap Prod.snd = [] ∧
      earlier.foldl (fun _ item => item.1) (project CapturedMatch.initialWorld) = [] ∧
      later.filterMap Prod.snd = [result] ∧
      Represents last (toWorldConfig ⟨(CapturedMatch.finalWorld.1, [a, b]), true, .returning [], [], [result]⟩) := by
  intro env M project result
  obtain ⟨a, b, child, waiting, resumed⟩ := CapturedMatch.collection_pauses_and_resumes
  obtain ⟨cut, firstPath, paused, exactPrefix⟩ :=
    he_world_source_lifts_cuts project env.arguments represented child
  obtain ⟨last, suffix, completed, exactSuffix⟩ :=
    he_world_source_lifts_cuts project env.arguments paused (source_to_finished resumed)
  have firstRead := FramedMachine.worldCut_readouts project exactPrefix
  have following := FramedMachine.worldCut_readouts project exactSuffix
  have empty : project CapturedMatch.finalWorld = [] :=
    CapturedMatch.requery_after_first_loses_the_later_selection.2.1
  have contents :
      (observePath (worldPublication M project) firstPath).foldl (fun _ item => item.1)
        (project CapturedMatch.initialWorld) = [] := firstRead.1.trans empty
  have nonempty : project CapturedMatch.initialWorld ≠ [] := by decide +kernel
  refine ⟨cut, last, firstPath, suffix, a, b, paused, waiting, ?_, ?_, contents, ?_, completed⟩
  · intro noChanges
    rw [noChanges, List.foldl_nil] at contents
    exact nonempty contents
  · exact firstRead.2.symm
  · exact following.2.symm

/-- A real effectful match returns through its own collector, saving
both bindings in the already modified world. Its packed answer has
the original caller's activation and the retired frame cannot return
again. -/
theorem captured_match_collects_with_receipt :
    let env := CapturedMatch.environment
    ∃ (first : Store CapturedMatch.World (Control Bool) Continuation Result)
      (last : CustodyStore CapturedMatch.World (Control Bool) Continuation Result CollectorCustody.Phase)
      (ticket : Ticket (CollectorCustody.ReceiptId Bool CapturedMatch.World))
      (receiver : CollectorCustody.ReceiptId Bool CapturedMatch.World) (a b : Frame),
      Represents first (toWorldConfig CapturedMatch.collectionStart) ∧
      Relation.ReflTransGen (CustodyStep (CollectorCustody.machine env .unmarked true))
        (first, Ledger.root first.present) last ∧
      Represents last.1 (toWorldConfig ⟨(CapturedMatch.finalWorld.1, [a, b]), true,
        .returning [(CapturedMatch.pairs (number 11) (number 20), Frame.empty)], [], []⟩) ∧
      last.2.mark receiver = some (.control ticket .completed) ∧
      ticket.key ∈ last.2.issued ∧ ticket.key ∉ last.1.present := by
  intro env
  obtain ⟨first, represented⟩ := exists_represents (toWorldConfig CapturedMatch.collectionStart)
  obtain ⟨operand, a, b, form, child, capture⟩ := CapturedMatch.collection_plan
  have starts : Represents first ⟨CapturedMatch.initialWorld,
      .work (.minimal [] [] none (.expression .active [.symbol "collapse-bind", operand]) Frame.empty), [], []⟩ := by
    simpa only [toWorldConfig, CapturedMatch.collectionStart, form] using represented
  have service : env.services.snapshots = some (SnapshotServices.appendModel Bool CapturedMatch.StoreWorld) := rfl
  obtain ⟨last, ticket, receiver, path, reached, _, _, stamp, _, issued, retired, _⟩ :=
    CollectorCustody.collector_completed_return env .unmarked true service child capture starts
      (Ledger.root_covers first.present) (.localReturn [])
  exact ⟨first, last, ticket, receiver, a, b, represented, path, reached, stamp, issued, retired⟩

/-- Starting from an authored nested collapse, a legitimate outer
opening makes a physical frame. The unqualified inner rule can take
that very occurrence, despite producing the correct pair of frames
as a bag of labels. -/
theorem nested_collapse_raw_step_can_retire_outer_ticket :
    let env := CapturedMatch.environment
    let authored : Value := .expression .active [.symbol "collapse-bind", CapturedMatch.collectMatch]
    ∃ (first opened reached : Store CapturedMatch.World (Control Bool) Continuation Result)
      (outer : CollectorCustody.ReceiptId Bool CapturedMatch.World),
      Represents first ⟨CapturedMatch.initialWorld, .work (.minimal [] [] none authored Frame.empty), [], []⟩ ∧
      StoreStep (CollectorCustody.machine env .unmarked true) first opened ∧
      outer ∈ opened.present ∧
      StoreStep (CollectorCustody.machine env .unmarked true) opened reached ∧
      outer ∉ reached.present ∧
      ∃ operand : Value,
        CapturedMatch.collectMatch = .expression .active [.symbol "collapse-bind", operand] ∧
        Represents reached ⟨CapturedMatch.initialWorld, .work (.minimal [] [] none operand Frame.empty),
          [.collect Frame.empty, .collect Frame.empty], []⟩ := by
  intro env authored
  obtain ⟨first, represented⟩ := exists_represents
    (W := CapturedMatch.World) (C := Control Bool) (F := Continuation) (A := Result)
    ⟨CapturedMatch.initialWorld, .work (.minimal [] [] none authored Frame.empty), [], []⟩
  have service : env.services.snapshots = some (SnapshotServices.appendModel Bool CapturedMatch.StoreWorld) := rfl
  obtain ⟨opening, _, _, outer, _, _, slot, stamp, afterOpen, _, _⟩ :=
    CollectorCustody.open_collector env .unmarked true service represented (Ledger.root_covers first.present)
      (.localReturn [])
  have outerLive : outer ∈ opening.result.present :=
    ((opening.covered (Ledger.root_covers first.present)).2 _).mpr (by rw [stamp]; rfl)
  obtain ⟨operand, _, _, form, _, _⟩ := CapturedMatch.collection_plan
  have next : Represents opening.result ⟨CapturedMatch.initialWorld,
      .work (.minimal [] [] none (.expression .active [.symbol "collapse-bind", operand]) Frame.empty),
      [.collect Frame.empty], []⟩ := by
    simpa only [form] using afterOpen
  obtain ⟨reached, raw, gone, final⟩ :=
    CollectorCustody.raw_padded_open_can_replace_collector env .unmarked true service next outerLive slot
  exact ⟨first, opening.result, reached, outer, represented, opening.raw_step, outerLive, raw, gone,
    operand, form, final⟩

/-- Three authored collectors share the same activation. The innermost
reply goes to the immediately enclosing collector, not the equal older
one. The older frame keeps its physical key and mark through both
template writes and both layers of capture. -/
theorem nested_collectors_refuse_equal_older_frame :
    let env := CapturedMatch.environment
    let wrap : Value → Value := fun child => .expression .active [.symbol "collapse-bind", child]
    let packed := CapturedMatch.pairs (number 11) (number 20)
    let twice : Value := .expression .active [.expression .active [packed, .grounded (.int 2)]]
    let start : WorldConfiguration Bool CapturedMatch.World := ⟨CapturedMatch.initialWorld, true,
      .work (.minimal [] [] none (wrap (wrap CapturedMatch.collectMatch)) Frame.empty), [], []⟩
    ∃ (first : Store CapturedMatch.World (Control Bool) Continuation Result)
      (ready last : CustodyStore CapturedMatch.World (Control Bool) Continuation Result CollectorCustody.Phase)
      (older child parent : Ticket (CollectorCustody.ReceiptId Bool CapturedMatch.World))
      (reply receiver : CollectorCustody.ReceiptId Bool CapturedMatch.World) (a b : Frame),
      Represents first (toWorldConfig start) ∧
      Relation.ReflTransGen (CustodyStep (CollectorCustody.machine env .unmarked true))
        (first, Ledger.root first.present) ready ∧
      Represents ready.1 ⟨(CapturedMatch.finalWorld.1, [a, b]), .returning [(packed, Frame.empty)],
        [.collect Frame.empty, .collect Frame.empty], []⟩ ∧
      ready.2.mark older.key = some (.control older .onStack) ∧
      parent.parent = some older.key ∧
      ∃ landing : CustodyFiring (CollectorCustody.machine env .unmarked true) ready.1 ready.2,
        CollectorCustody.admitsHandoff ready.2 landing.selected reply child parent ∧
        (∀ selected claimed, ¬ CollectorCustody.admitsHandoff ready.2 selected reply claimed older) ∧
        Relation.ReflTransGen (CustodyStep (CollectorCustody.machine env .unmarked true))
          (landing.result, landing.after) last ∧
        Represents last.1 ⟨(CapturedMatch.finalWorld.1, [a, b, Frame.empty]),
          .returning [(twice, Frame.empty)], [.collect Frame.empty], []⟩ ∧
        last.2.mark older.key = some (.control older .onStack) ∧
        last.2.mark receiver = some (.control parent .completed) ∧
        last.2.mark reply = none ∧
        ∃ y, WorldSteps (admission := env.arguments) env.view env.services env.dispatch env.lookup .unmarked start y ∧
          Represents last.1 (toWorldConfig y) := by
  intro env wrap packed twice start
  obtain ⟨first, represented⟩ := exists_represents (toWorldConfig start)
  have service : env.services.snapshots = some (SnapshotServices.appendModel Bool CapturedMatch.StoreWorld) := rfl
  have initially := Ledger.root_covers (Phase := CollectorCustody.Phase) first.present
  obtain ⟨opening, owner, _, oldest, _, _, oldestSlot, oldestStamp, innerRaw, _, _⟩ :=
    CollectorCustody.open_collector env .unmarked true service represented initially (.localReturn [])
  let older : Ticket (CollectorCustody.ReceiptId Bool CapturedMatch.World) := ⟨oldest, owner, none⟩
  have openCover := opening.covered initially
  have oldestLive : oldest ∈ opening.result.present := (openCover.2 _).mpr (by rw [oldestStamp]; rfl)
  obtain ⟨operand, a, b, form, body, capture⟩ := CapturedMatch.collection_plan
  have starts : Represents opening.result ⟨CapturedMatch.initialWorld,
      .work (.minimal [] [] none
        (.expression .active [.symbol "collapse-bind", .expression .active [.symbol "collapse-bind", operand]])
        Frame.empty), [.collect Frame.empty], []⟩ := by
    simpa only [wrap, form] using innerRaw
  have advance : Mettapedia.Languages.MeTTa.HE.Spec.Eval.Completed.CaptureRowsRel
      (SnapshotServices.appendModel Bool CapturedMatch.StoreWorld) true
      (CapturedMatch.finalWorld.1, [a, b]) [(packed, Frame.empty)] []
      twice (CapturedMatch.finalWorld.1, [a, b, Frame.empty]) :=
    .cons (by simp [packed, CapturedMatch.pairs, Value.erase, Atom.empty]) ⟨rfl, rfl⟩ .nil
  obtain ⟨ready, child, parent, reply, trail, atReturn, parentSlot, up, keepsReady,
    landing, licensed, last, receiver, finish, reached, lastCover, completed, _, _, replyGone, keepsLast⟩ :=
    CollectorCustody.nested_collector_completed_return env .unmarked true service body capture advance
      starts openCover (.owned (parent := older) oldestStamp oldestSlot)
  have kept := (keepsReady oldestLive oldestSlot (by decide)).2.trans oldestStamp
  have retained := (keepsLast oldestLive oldestSlot (by decide)).2.trans oldestStamp
  have forgotten : last.2.mark reply = none := by
    have absent : ¬ (last.2.mark reply).isSome := fun marked => replyGone ((lastCover.2 _).mpr marked)
    cases tag : last.2.mark reply with
    | none => rfl
    | some mark => simp [tag] at absent
  have opened : CustodyStep (CollectorCustody.machine env .unmarked true)
      (first, Ledger.root first.present) (opening.result, opening.after) := ⟨opening, rfl⟩
  have toReady := Relation.ReflTransGen.head opened trail
  have toLast := (CustodyStep.raw_path toReady).trans ((Relation.ReflTransGen.single landing.raw_step).trans
    (CustodyStep.raw_path finish))
  obtain ⟨y, executes, _, representedLast⟩ := he_world_target_prefix env.arguments represented toLast
  refine ⟨first, ready, last, older, child, parent, reply, receiver, a, b, represented,
    toReady, atReturn, kept, up, landing, licensed, ?_, finish,
    reached, retained, completed, forgotten, y, executes, representedLast⟩
  intro selected claimed wrong
  have same := CollectorCustody.handoff_parent_unique licensed wrong
  have sameSlot := congrArg (fun ticket : Ticket (CollectorCustody.ReceiptId Bool CapturedMatch.World) =>
    ticket.key.1) same
  rw [parentSlot, oldestSlot] at sameSlot
  cases sameSlot

end CapturedMatch


end NamedDifferences

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
