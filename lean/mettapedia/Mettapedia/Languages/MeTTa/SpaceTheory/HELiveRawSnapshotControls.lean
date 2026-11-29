import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

/-!
# A raw HE binding capture through the shared collector

An effectful grounded operand issues two equal held values, an error,
and Empty. The capture keeps the three non-Empty occurrences in their
actual return order, with the exact frame reached by each. The caller's
unrelated class is not part of the captured child frames.
-/

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (IsErrorRel IsEmptyOrErrorRel SelectedTypePolicy)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy WorldEnvironment scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open HERawTypedPreparation (CastReads)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawFunctionFrames (Cursor)
open HERawEquationEntry (Call)
open ScheduledAlternatives (Offer Source SourceStep)

private def hook : GroundedValue := .custom "Native" "capture-control"
private def subject : Value := .expression .active [.grounded hook]
private def operand : Value := .expression .active [.symbol "eval",subject]
private def collapsed : Value := .expression .active [.symbol "collapse-bind",operand]
private def held : Value := .expression .held [.symbol "return",.var "x"]
private def failure : Value := .ofAtom (Atom.error (.symbol "operand") (.symbol "failed"))
private def missing : Value := .ofAtom Atom.empty
private def offers : List Value := [held,held,failure,missing]
private def nativeWord := offers.map (fun value => (value,Bindings.empty))
private def nativeReply : GroundedResult Value := .ok nativeWord
private def pendingWord : List HERawGroundedInvocation.NativeOccurrence :=
  offers.map (fun value => (value,none))

private def cycle : Value := .expression .held [.symbol "F",.var "loop"]
private def bound : Value := .expression .held [.symbol "Stored",.expression .held [.symbol "child"]]
private def kept : RawBindingScopeExit.Frame :=
  [⟨["x","alias"],"x",some bound⟩,⟨["loop"],"loop",some cycle⟩]
private def caller : RawBindingScopeExit.Frame := kept ++ [⟨["caller-only"],"caller-only",some (.symbol "outer")⟩]
private def scope : List String := ["x","alias","loop"]
private def schedule : RawBindingScopeExit.Schedule :=
  ⟨["x","alias","loop","caller-only"],[⟨"caller-only",[]⟩]⟩

private def env : WorldEnvironment Unit Nat where
  view _ _ := Space.empty
  services := {
    contextPayload := fun _ => .custom "Space" "home"
    nativeCall := fun _ _ _ _ _ _ _ _ => False
    groundedCall := fun _ world value outcome after =>
      value = subject ∧ outcome = nativeReply ∧ after = world + 1 }
  dispatch := {
    executable := fun op => op = .grounded hook
    outcome := fun _ _ _ => False
    valueProvenance := fun _ _ => .completed }
  lookup := scopedLookup

private def typeSource : HEImportedPullApplicability.TypeSource TypeSubst where
  external := fun kind key => .grounded (.custom kind key)
  freshName := "subtype"
  alpha := (· == ·)
  probes := 2
  matcher := ⟨[],fun frame actual expected => if actual = expected then [frame] else [],TypeSubst.apply⟩

private def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨Space.empty,[]⟩,fun _ => Space.empty⟩,1⟩
private def views : Unit → CastReads Nat := fun _ => ⟨TypeSubst,typeSource,⟨10,10⟩,fun _ => snapshot.read⟩
private def depth := 10
private def sig : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
private def site : Site Unit Nat :=
  ⟨0,.head ⟨⟨[],scope,.active,.symbol "outer",[],Atom.atomType⟩,sig⟩,(),[],[],none⟩
private def initial : Session Nat Nat := ⟨0,⟨[],0⟩,fun _ => some scope,[[]]⟩
private def reached : Session Nat Nat := {initial with ambient := 1}
private def invocation : Call := ⟨collapsed,Atom.atomType,[],[],caller⟩
private def demand := ReturnDemand.ofCall invocation Atom.atomType
private def child : Cursor := ⟨operand,scope,[],.operandResult⟩
private def receiver : Receiver := .minimal demand child []
private def query := evalCall demand child subject caller
private def rows : List RawBindingSnapshots.Result := [(missing,kept),(failure,kept),(held,kept),(held,kept)]
private def captured := RawBindingSnapshots.capture reached.snapshots rows
private def packed := captured.1
private def closed : Session Nat Nat := {reached with snapshots := captured.2}

private abbrev State := Session Nat Nat
private abbrev Task := Work Unit Nat
private abbrev Job := ExpressionCollection.Job Task Atom Answer
private abbrev Conf := Source State Job Answer
private abbrev base : ScheduledAlternatives.Instruction State Task Answer := Instruction env .ready views depth
private abbrev instruction : ScheduledAlternatives.Instruction State Job Answer :=
  machineInstruction env .ready views depth
private abbrev Step := SourceStep instruction
private abbrev Path := Relation.ReflTransGen Step

private def pending (state : State) (work : Task) : Conf := ⟨state,[.ordinary work],[]⟩

private theorem lifted {work : Task} {before after : State} {word : List (Offer Task Answer)}
    (event : base work before word after) :
    instruction (.ordinary work) before (word.map ExpressionCollection.embedOffer) after :=
  ExpressionCollection.Instruction.ordinary event

private theorem move {work next : Task} {before after : State}
    (event : base work before [.pending next] after) :
    Step (pending before work) (pending after next) :=
  SourceStep.pop (waiting := []) (past := []) (lifted event)

private theorem native_enter :
    HERawGroundedInvocation.Enter env () initial.ambient query depth .raw .completed
      (.occurrences pendingWord) reached.ambient := by
  refine ⟨rfl,hook,[],nativeReply,Bindings.empty,?_,rfl,rfl,rfl,?_,?_,?_⟩
  · have input : query.input = subject := by cbv
    simpa only [input] using (show subject.erase = .expression [.grounded hook] by cbv)
  · exact ⟨by cbv,rfl,rfl⟩
  · rintro ⟨word,value,patch,same,member,nonempty⟩
    cases same
    obtain ⟨_,_,selected⟩ := List.mem_map.mp member
    exact (nonempty (congrArg Prod.snd selected).symm).elim
  · cbv

private theorem run_occurrence (value : Value) (waiting : List Job) (past : List Answer)
    (projected : RawBindingScopeExit.Exits caller scope.contains schedule value value kept) :
    Path ⟨reached,waiting ++ [.ordinary (.nativeOccurrence site receiver query .raw .completed (value,none))],past⟩
      ⟨reached,waiting,past ++ [.raw (value,kept)]⟩ := by
  have native : base (.nativeOccurrence site receiver query .raw .completed (value,none)) reached
      [.pending (.produced site receiver (ReturnDemand.ofCall query query.range) .completed value caller)] reached :=
    Instruction.nativeOccurrence .original
  have result : base (.produced site receiver (ReturnDemand.ofCall query query.range) .completed value caller) reached
      [.pending (.functionValue site demand child value caller)] reached :=
    Instruction.completedMinimal
  have leave : base (.functionValue site demand child value caller) reached
      [.pending (.functionChild site demand child value kept)] reached :=
    Instruction.functionValue projected
  have emit : base (.functionChild site demand child value kept) reached [.finished (.raw (value,kept))] reached :=
    Instruction.operandDone rfl rfl
  exact (((Relation.ReflTransGen.single (SourceStep.pop (waiting := waiting) (past := past) (lifted native))).tail
    (SourceStep.pop (lifted result))).tail (SourceStep.pop (lifted leave))).tail (SourceStep.pop (lifted emit))

private def native (value : Value) : Job :=
  .ordinary (.nativeOccurrence site receiver query .raw .completed (value,none))

private def children := pending initial (.functionBody site demand child caller)

private theorem child_run : Path children ⟨reached,[],rows.map Answer.raw⟩ := by
  have eval : Step children (pending initial (.invoke site query receiver)) := move (Instruction.functionInvoke .eval)
  have issued : Step (pending initial (.invoke site query receiver))
      ⟨reached,offers.map native,[]⟩ := by
    have entered : base (.invoke site query receiver) initial
        (nativeOffers site receiver query .raw .completed (.occurrences pendingWord)) reached :=
      Instruction.grounded True.intro native_enter
    exact SourceStep.pop (waiting := []) (past := []) (lifted entered)
  have empty := run_occurrence missing [native held,native held,native failure] []
    ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have error := run_occurrence failure [native held,native held] [.raw (missing,kept)]
    ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have first := run_occurrence held [native held] [.raw (missing,kept),.raw (failure,kept)]
    ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have second := run_occurrence held [] [.raw (missing,kept),.raw (failure,kept),.raw (held,kept)]
    ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  exact (((((Relation.ReflTransGen.single eval).tail issued).trans empty).trans error).trans first).trans second

theorem capture_resumes_with_the_original_frame_in_the_reached_world :
    Path (pending initial (.invoke site invocation))
      (pending closed (.returned site demand packed caller)) := by
  have parsed : invocation.input = collapsed := by cbv
  have before : Step (pending initial (.invoke site invocation))
      (ExpressionCollection.enclose [] operand.erase [] children (.batch (.captureBindings site demand .typed caller))) := by
    have opened : Opens .ready env.dispatch initial (.invoke site invocation)
        ⟨operand.erase,[.functionBody site demand child caller],.batch (.captureBindings site demand .typed caller)⟩ initial := by
      refine Opens.invokedCapture (visible := scope) (installed := ⟨operand,scope,[],.functionResult⟩)
        ?_ ?_ parsed rfl ?_
      · simp [Receiver.mayInvoke,invocation,collapsed,Value.erase,IsErrorRel]
      · rw [parsed]
        rintro ⟨operator,args,shape,nativeOp⟩
        have h : Atom.symbol "collapse-bind" = operator := (List.cons.inj (Atom.expression.inj
          ((show collapsed.erase = .expression [.symbol "collapse-bind",operand.erase] by cbv).symm.trans shape))).1
        change operator = .grounded hook at nativeOp
        cases h.trans nativeOp
      · cbv
    exact SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.enter opened)
  have events := ExpressionCollection.completed_batch [] operand.erase [] (.captureBindings site demand .typed caller) child_run
  have packedReply : Step (pending reached (.captureBindings site demand .typed caller (rows.map Answer.raw)))
      (pending closed (.returned site demand packed caller)) :=
    move (Instruction.captureBindings (snapshot_rows_from_raw rows))
  exact ((Relation.ReflTransGen.single before).trans events).tail packedReply

private def published : Conf := ⟨closed,[],[.raw (packed,kept)]⟩

theorem capture_publishes_through_its_caller :
    Path (pending initial (.invoke site invocation)) published := by
  have projected : RawBindingScopeExit.Exits caller scope.contains schedule packed packed kept :=
    (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have returned : Step (pending closed (.returned site demand packed caller)) (pending closed (.entry site demand packed kept)) := by
    apply move
    have event := Instruction.projectReturn (env := env) (policy := .ready) (casts := views) (bounds := depth)
      (site := site) (demand := demand) (visible := scope) (before := closed) rfl projected
    rw [show afterReturn site demand packed kept = [.pending (.entry site demand packed kept)] by cbv] at event
    exact event
  have delivers : base (.entry site demand packed kept) closed [.finished (.raw (packed,kept))] closed :=
    Instruction.deliver (origin := .callReturn) (Spec.Eval.Entry.atom_demand ..)
  have emit : Step (pending closed (.entry site demand packed kept)) published :=
    SourceStep.pop (waiting := []) (past := []) (lifted delivers)
  exact (capture_resumes_with_the_original_frame_in_the_reached_world.tail returned).tail emit

theorem the_snapshot_packet_is_a_transform_publication :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit instruction)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending initial (.invoke site invocation))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit published) ∧
      observePath (publication (ScheduledAlternatives.machine Unit instruction)) path = [.raw (packed,kept)] :=
  ScheduledAlternatives.source_run_fires Unit capture_publishes_through_its_caller

/-- The one ignored occurrence was Empty, not the error. Different
physical occurrences of the same held term receive different handles. -/
theorem the_packet_preserves_order_marks_aliases_and_cycles :
    ∃ pairs, packed = .expression .active pairs ∧
      RawBindingSnapshots.ReadsWord closed.snapshots pairs [(failure,kept),(held,kept),(held,kept)] ∧
      closed.snapshots = [[],kept,kept,kept] := by
  obtain ⟨pairs,shape,read⟩ := RawBindingSnapshots.capture_reads_exact reached.snapshots rows
  have expected : RawBindingSnapshots.survivors rows = [(failure,kept),(held,kept),(held,kept)] := by cbv
  exact ⟨pairs,shape,expected ▸ read,by cbv⟩

theorem an_older_snapshot_is_still_available :
    RawBindingSnapshots.Loads closed.snapshots (RawBindingSnapshots.handle 0) [] :=
  RawBindingSnapshots.capture_preserves_old_reads
    (show RawBindingSnapshots.Loads reached.snapshots (RawBindingSnapshots.handle 0) [] from ⟨0,rfl,rfl⟩) rows

theorem the_stored_cycle_still_has_cyclic_readout :
    RawBindingReadout.resolve (RawBindingScopeExit.graph kept) ⟨[],"loop"⟩ = .cycle := by cbv

theorem the_snapshot_history_does_not_replace_the_reached_world : closed.ambient = 1 := rfl

private def emptyBody : Cursor :=
  ⟨.expression .active [.symbol "collapse-bind",missing],scope,[],.functionResult⟩
private def emptyOperand : Cursor := ⟨missing,scope,[],.operandResult⟩
private def emptyReceiver : Receiver := .minimal demand emptyBody []
private def emptyReply := RawBindingSnapshots.capture initial.snapshots [(missing,kept)]

/-- A bare Empty operand reaches the batch boundary as one occurrence.
Capture omits it and then returns a single empty packet to the saved
parent; returning no answers instead would change the program. -/
theorem a_body_capture_of_empty_returns_one_empty_packet :
    Path (pending initial (.functionBody site demand emptyBody caller))
      (pending initial (.functionValue site demand emptyBody (.expression .active []) caller)) := by
  let childRun := pending initial (.functionBody site demand emptyOperand caller)
  let receive := Work.captureBindings site demand emptyReceiver caller
  have opens : Step (pending initial (.functionBody site demand emptyBody caller))
      (ExpressionCollection.enclose [] missing.erase [] childRun (.batch receive)) := by
    have opened : Opens .ready env.dispatch initial (.functionBody site demand emptyBody caller)
        ⟨missing.erase,[.functionBody site demand emptyOperand caller],.batch receive⟩ initial :=
      Opens.bodyCapture (installed := ⟨missing,scope,[],.functionResult⟩) rfl (by cbv)
    exact SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.enter opened)
  have terminal : Step childRun (pending initial (.functionChild site demand emptyOperand missing kept)) :=
    move (Instruction.bodyTerminal (schedule := schedule) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have collected : Step (pending initial (.functionChild site demand emptyOperand missing kept))
      ⟨initial,[],[.raw (missing,kept)]⟩ :=
    SourceStep.pop (waiting := []) (past := []) (lifted (Instruction.operandDone rfl rfl))
  have all := ExpressionCollection.completed_batch [] missing.erase [] receive
    ((Relation.ReflTransGen.single terminal).tail collected)
  have returns : Step (pending initial (receive [.raw (missing,kept)]))
      (pending ({initial with snapshots := emptyReply.2})
        (.functionValue site demand emptyBody emptyReply.1 caller)) :=
    move (Instruction.captureBindings (snapshot_rows_from_raw [(missing,kept)]))
  have packet : emptyReply.1 = .expression .active [] := by cbv
  have history : emptyReply.2 = initial.snapshots := by cbv
  have state : {initial with snapshots := emptyReply.2} = initial := by simp [history,initial]
  rw [packet,state] at returns
  exact ((Relation.ReflTransGen.single opens).trans all).tail returns

#print axioms capture_resumes_with_the_original_frame_in_the_reached_world
#print axioms capture_publishes_through_its_caller
#print axioms the_snapshot_packet_is_a_transform_publication
#print axioms the_packet_preserves_order_marks_aliases_and_cycles
#print axioms an_older_snapshot_is_still_available
#print axioms the_stored_cycle_still_has_cyclic_readout
#print axioms the_snapshot_history_does_not_replace_the_reached_world
#print axioms a_body_capture_of_empty_returns_one_empty_packet

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls
