module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEmbeddedMetta
-- cbv reduces Nat.repr in RawBindingSnapshots.handle
import all Init.Data.Repr

/-!
# A raw HE binding capture through the shared collector

An effectful grounded operand issues two equal held values, an error,
and Empty. The capture keeps the three non-Empty occurrences in their
actual return order, with the exact frame reached by each. The caller's
unrelated class is not part of the captured child frames.
-/

@[expose] public section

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
open Spec.Eval.Entry (Value Status)
open Spec.Eval.Completed (Policy WorldEnvironment scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open HERawTypedPreparation (CastReads)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawFunctionFrames (Cursor)
open HERawEquationEntry (Call)
open ScheduledAlternatives (Offer Source SourceStep)

protected def hook : GroundedValue := .custom "Native" "capture-control"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (hook)
protected def subject : Value := .expression .active [.grounded hook]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (subject)
protected def operand : Value := .expression .active [.symbol "eval",subject]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (operand)
protected def collapsed : Value := .expression .active [.symbol "collapse-bind",operand]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (collapsed)
protected def held : Value := .expression .held [.symbol "return",.var "x"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (held)
protected def failure : Value := .ofAtom (Atom.error (.symbol "operand") (.symbol "failed"))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (failure)
protected def missing : Value := .ofAtom Atom.empty
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (missing)
protected def offers : List Value := [held,held,failure,missing]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (offers)
protected def nativeReply : HERawGroundedInvocation.PrimitiveReply := .ok (offers.map (fun value => (value,none)))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (nativeReply)

protected def cycle : Value := .expression .held [.symbol "F",.var "loop"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (cycle)
protected def bound : Value := .expression .held [.symbol "Stored",.expression .held [.symbol "child"]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (bound)
protected def kept : RawBindingScopeExit.Frame :=
  [⟨["x","alias"],"x",some bound⟩,⟨["loop"],"loop",some cycle⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (kept)
protected def caller : RawBindingScopeExit.Frame := kept ++ [⟨["caller-only"],"caller-only",some (.symbol "outer")⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (caller)
protected def pendingWord : List HERawGroundedInvocation.NativeOccurrence := offers.map (fun value => (value,caller))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (pendingWord)
protected def scope : List String := ["x","alias","loop"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (scope)
private def schedule : RawBindingScopeExit.Schedule :=
  ⟨["x","alias","loop","caller-only"],[⟨"caller-only",[]⟩]⟩

protected def env : Environment Unit Nat where
  view _ _ := Space.empty
  services := {
    contextPayload := fun _ => .custom "Space" "home"
    nativeCall := fun _ _ _ _ _ _ _ _ => False }
  dispatch := {
    executable := fun op => op = .grounded hook
    outcome := fun _ _ _ => False
    valueProvenance := fun _ _ => .completed }
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
  produceGrounded := fun _ world value outcome after =>
    value = subject ∧ outcome = nativeReply ∧ after = world + 1
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (env)

protected def typeSource : HEImportedPullApplicability.TypeSource TypeSubst where
  external := fun kind key => .grounded (.custom kind key)
  freshName := "subtype"
  comparisons := .structural (· == ·)
  probes := 2
  matcher := HEInferenceFamilies.Matcher.ofTotal [] (fun frame actual expected => if actual = expected then [frame] else []) TypeSubst.apply
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (typeSource)

protected def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨Space.empty,[]⟩,fun _ => Space.empty⟩,1⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (snapshot)
protected def views : Unit → CastReads Nat := fun _ => ⟨TypeSubst,typeSource,⟨10,10⟩,fun _ => snapshot.read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (views)
protected def depth := 10
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (depth)
protected def sig : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (sig)
protected def callerSite : Site Unit Nat :=
  ⟨0,.head ⟨⟨[],scope,.active,.symbol "outer",[],Atom.atomType⟩,sig⟩,(),[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (callerSite)
protected def beforeInvocation : Session Nat Nat :=
  { ambient := 0
    names := ⟨[],0⟩
    parentScope := fun _ => some scope
    snapshots := [[]] }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (beforeInvocation)
protected def invocation : Call := ⟨collapsed,Atom.atomType,[],[],caller⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (invocation)
def demand := ReturnDemand.ofCall invocation Atom.atomType
protected def typedEntry := typedPrimitiveReplacement env callerSite () beforeInvocation scope invocation
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (typedEntry)
protected def site := typedEntry.evalc.site
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (site)
protected def captureCursor := typedEntry.activation.cursor
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (captureCursor)
protected def initial := typedEntry.evalc.state
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (initial)
protected def reached : Session Nat Nat := afterGrounded initial 1 (.occurrences pendingWord)
protected def captureRange := prepareTypedRange (env.services.contextPayload ()) env.rangeReturnToken
  beforeInvocation.names scope invocation
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (captureRange)
protected def savedRange := captureRange.saved
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (savedRange)
private def child : Cursor := ⟨operand,scope,[],.operandResult (some .capture)⟩
private def receiver : Receiver := .minimal demand child []
private def query := evalCall demand child subject caller
protected def rows : List RawBindingSnapshots.Result := [(missing,kept),(failure,kept),(held,kept),(held,kept)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (rows)
protected def captured := RawBindingSnapshots.capture HELiveRawSnapshotControls.reached.snapshots rows
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (captured)
protected def packed := captured.1
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (packed)
protected def closed : Session Nat Nat := {HELiveRawSnapshotControls.reached with snapshots := captured.2}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (closed)

protected abbrev State := Session Nat Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (State)
protected abbrev Task := Work Unit Nat
protected abbrev Job := ExpressionCollection.Job HELiveRawSnapshotControls.Task Atom Answer
protected abbrev Conf := Source State HELiveRawSnapshotControls.Job Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (Conf)
protected abbrev base : ScheduledAlternatives.Instruction State HELiveRawSnapshotControls.Task Answer := Instruction env .ready views depth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (base)
protected abbrev instruction : ScheduledAlternatives.Instruction State HELiveRawSnapshotControls.Job Answer :=
  machineInstruction env .ready views depth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (instruction)
protected abbrev Step := SourceStep instruction
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (Step)
protected abbrev Path := Relation.ReflTransGen Step
private abbrev CaptureStep (resume : List Answer → HELiveRawSnapshotControls.Task) (frame : RawBindingScopeExit.Frame) :=
  ExpressionCollection.ChildStep instruction (.batch resume (observeCapture .active frame))
private abbrev CapturePath (resume : List Answer → HELiveRawSnapshotControls.Task) (frame : RawBindingScopeExit.Frame) :=
  Relation.ReflTransGen (CaptureStep resume frame)

protected def pending (state : State) (work : HELiveRawSnapshotControls.Task) : Conf := ⟨state,[.ordinary work],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (pending)
private def captureReceiver := Receiver.minimal demand captureCursor []
private def captureResume := Work.captureBindings site demand captureReceiver caller

private theorem capture_pending {theory : Environment Unit Nat} {resume : List Answer → HELiveRawSnapshotControls.Task}
    {status : Status} {capturing : RawBindingScopeExit.Frame} {before after : State} {work next : HELiveRawSnapshotControls.Task}
    (waiting : List HELiveRawSnapshotControls.Job) (past : List Answer)
    (event : Instruction theory .ready views depth work before [.pending next] after)
    (same : observeCapture status capturing past work = work := by rfl) :
    ExpressionCollection.ChildStep (machineInstruction theory .ready views depth)
      (.batch resume (observeCapture status capturing))
      ⟨before,waiting ++ [.ordinary work],past⟩ ⟨after,waiting ++ [.ordinary next],past⟩ := by
  let completion := ExpressionCollection.Completion.batch resume (observeCapture status capturing)
  have active : machineInstruction theory .ready views depth (completion.atChild past (.ordinary work)) before
      [.pending (.ordinary next)] after := by
    rw [show completion.atChild past (.ordinary work) = ExpressionCollection.Job.ordinary work by
      simp only [completion,ExpressionCollection.Completion.atChild,same]]
    exact ExpressionCollection.Instruction.ordinary event
  exact ExpressionCollection.ChildStep.pop (inside := waiting) (work := ExpressionCollection.Job.ordinary work) active

private theorem capture_return {theory : Environment Unit Nat} {resume : List Answer → HELiveRawSnapshotControls.Task}
    {status : Status} {capturing : RawBindingScopeExit.Frame} {state : State} {work : HELiveRawSnapshotControls.Task} {answer : Answer}
    (waiting : List HELiveRawSnapshotControls.Job) (past : List Answer)
    (event : Instruction theory .ready views depth work state [.finished answer] state)
    (same : observeCapture status capturing past work = work := by rfl) :
    ExpressionCollection.ChildStep (machineInstruction theory .ready views depth)
      (.batch resume (observeCapture status capturing))
      ⟨state,waiting ++ [.ordinary work],past⟩ ⟨state,waiting,past ++ [answer]⟩ := by
  let completion := ExpressionCollection.Completion.batch resume (observeCapture status capturing)
  have active : machineInstruction theory .ready views depth (completion.atChild past (.ordinary work)) state
      [.finished answer] state := by
    rw [show completion.atChild past (.ordinary work) = ExpressionCollection.Job.ordinary work by
      simp only [completion,ExpressionCollection.Completion.atChild,same]]
    exact ExpressionCollection.Instruction.ordinary event
  exact ExpressionCollection.ChildStep.pop (inside := waiting) (work := ExpressionCollection.Job.ordinary work) active

private theorem lifted {work : HELiveRawSnapshotControls.Task} {before after : State} {word : List (Offer HELiveRawSnapshotControls.Task Answer)}
    (event : base work before word after) :
    instruction (.ordinary work) before (word.map ExpressionCollection.embedOffer) after :=
  ExpressionCollection.Instruction.ordinary event

private theorem move {work next : HELiveRawSnapshotControls.Task} {before after : State}
    (event : base work before [.pending next] after) :
    Step (pending before work) (pending after next) :=
  SourceStep.pop (waiting := []) (past := []) (lifted event)

private theorem native_enter :
    env.groundedAt initial () query depth .raw .completed
      (.occurrences pendingWord) HELiveRawSnapshotControls.reached.ambient := by
  refine ⟨rfl,hook,[],nativeReply,?_,rfl,rfl,rfl,?_,?_⟩
  · have input : query.input = subject := by cbv
    simpa only [input] using (show subject.erase = .expression [.grounded hook] by cbv)
  · exact ⟨by cbv,rfl,rfl⟩
  · cbv

private theorem run_occurrence (value : Value) (waiting : List HELiveRawSnapshotControls.Job) (past : List Answer)
    (projected : RawBindingScopeExit.Exits caller scope.contains schedule value value kept) :
    CapturePath captureResume caller
      ⟨HELiveRawSnapshotControls.reached,waiting ++ [.ordinary (.nativeOccurrence site receiver query .raw .completed (value,caller))],past⟩
      ⟨HELiveRawSnapshotControls.reached,waiting,past ++ [.raw (value,kept)]⟩ := by
  have native : base (.nativeOccurrence site receiver query .raw .completed (value,caller)) HELiveRawSnapshotControls.reached
      [.pending (.produced site receiver (ReturnDemand.ofCall query query.range) .completed value caller)] HELiveRawSnapshotControls.reached :=
    Instruction.nativeOccurrence
  have result : base (.produced site receiver (ReturnDemand.ofCall query query.range) .completed value caller) HELiveRawSnapshotControls.reached
      [.pending (.functionValue site demand child value caller)] HELiveRawSnapshotControls.reached :=
    Instruction.completedMinimal
  have leave : base (.functionValue site demand child value caller) HELiveRawSnapshotControls.reached
      [.pending (.functionChild site demand child value kept)] HELiveRawSnapshotControls.reached :=
    Instruction.functionValue projected
  have emit : base (.functionChild site demand child value kept) HELiveRawSnapshotControls.reached [.finished (.raw (value,kept))] HELiveRawSnapshotControls.reached :=
    Instruction.operandDone rfl rfl
  have first : CaptureStep captureResume caller
      ⟨HELiveRawSnapshotControls.reached,waiting ++ [.ordinary (.nativeOccurrence site receiver query .raw .completed (value,caller))],past⟩
      ⟨HELiveRawSnapshotControls.reached,waiting ++ [.ordinary (.produced site receiver (ReturnDemand.ofCall query query.range) .completed value caller)],past⟩ :=
    capture_pending waiting past native
  have second : CaptureStep captureResume caller
      ⟨HELiveRawSnapshotControls.reached,waiting ++ [.ordinary (.produced site receiver (ReturnDemand.ofCall query query.range) .completed value caller)],past⟩
      ⟨HELiveRawSnapshotControls.reached,waiting ++ [.ordinary (.functionValue site demand child value caller)],past⟩ :=
    capture_pending waiting past result
  have third : CaptureStep captureResume caller
      ⟨HELiveRawSnapshotControls.reached,waiting ++ [.ordinary (.functionValue site demand child value caller)],past⟩
      ⟨HELiveRawSnapshotControls.reached,waiting ++ [.ordinary (.functionChild site demand child value kept)],past⟩ :=
    capture_pending waiting past leave
  have last : CaptureStep captureResume caller
      ⟨HELiveRawSnapshotControls.reached,waiting ++ [.ordinary (.functionChild site demand child value kept)],past⟩
      ⟨HELiveRawSnapshotControls.reached,waiting,past ++ [.raw (value,kept)]⟩ :=
    capture_return waiting past emit
  exact (((Relation.ReflTransGen.single first).tail second).tail third).tail last

private def native (value : Value) : HELiveRawSnapshotControls.Job :=
  .ordinary (.nativeOccurrence site receiver query .raw .completed (value,caller))

private def captureEntry := Work.openCaptureOperand site demand scope operand caller
private def children := pending initial captureEntry

private theorem child_run : CapturePath captureResume caller children ⟨HELiveRawSnapshotControls.reached,[],rows.map Answer.raw⟩ := by
  have prepared : CaptureStep captureResume caller children (pending initial (.functionBody site demand child caller)) :=
    capture_pending [] [] (Instruction.openCaptureOperand (activation := ⟨.pending operand,demand,child,[]⟩) (by cbv))
  have eval : CaptureStep captureResume caller (pending initial (.functionBody site demand child caller))
      (pending initial (.invoke site query receiver)) :=
    capture_pending [] [] (Instruction.functionInvoke .eval)
  have issued : CaptureStep captureResume caller (pending initial (.invoke site query receiver))
      ⟨HELiveRawSnapshotControls.reached,offers.map native,[]⟩ := by
    have entered : base (.invoke site query receiver) initial
        (nativeOffers site receiver query .raw .completed (.occurrences pendingWord)) HELiveRawSnapshotControls.reached :=
      Instruction.groundedPlain (entered := ⟨site,receiver,initial,()⟩) True.intro rfl native_enter rfl
    exact ExpressionCollection.ChildStep.pop (completion := .batch captureResume (observeCapture .active caller))
      (inside := []) (received := []) (work := ExpressionCollection.Job.ordinary (.invoke site query receiver)) (lifted entered)
  have empty := run_occurrence missing [native held,native held,native failure] []
    ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have error := run_occurrence failure [native held,native held] [.raw (missing,kept)]
    ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have first := run_occurrence held [native held] [.raw (missing,kept),.raw (failure,kept)]
    ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have second := run_occurrence held [] [.raw (missing,kept),.raw (failure,kept),.raw (held,kept)]
    ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  exact ((((((Relation.ReflTransGen.single prepared).tail eval).tail issued).trans empty).trans error).trans first).trans second

theorem capture_resumes_with_the_original_frame_in_the_reached_world :
    HELiveRawSnapshotControls.Path (pending beforeInvocation (.invoke callerSite invocation))
      (pending closed (.functionValue site demand captureCursor packed caller)) := by
  have parsed : invocation.input = collapsed := by cbv
  have stackInput : EmbeddedStackInput invocation.input := by rw [parsed]; exact .capture
  have installs : enterEmbedded env callerSite .typed .current beforeInvocation invocation = some typedEntry := by
    have primitive : HERawFunctionFrames.opening invocation.input = .primitive := by rw [parsed]; rfl
    rw [enter_typed_primitive_exact _ _ _ _ _ primitive]
    rfl
  have entered : Step (pending beforeInvocation (.invoke callerSite invocation))
      (pending initial (.functionBody site demand captureCursor caller)) := by
    apply move
    refine Instruction.invokeEmbedded (receiver := .typed) (call := invocation) ?_ ?_ stackInput installs
    · simp [Receiver.mayInvoke,invocation,collapsed,Value.erase,IsErrorRel]
    · rw [parsed]
      rintro ⟨operator,args,shape,nativeOp⟩
      have h : Atom.symbol "collapse-bind" = operator := (List.cons.inj (Atom.expression.inj
        ((show collapsed.erase = .expression [.symbol "collapse-bind",operand.erase] by cbv).symm.trans shape))).1
      change operator = .grounded hook at nativeOp
      cases h.trans nativeOp
  have before : Step (pending initial (.functionBody site demand captureCursor caller))
      (ExpressionCollection.enclose [] operand.erase [] children (.batch captureResume (observeCapture .active caller))) := by
    have opened : Opens .ready env.dispatch initial (.functionBody site demand captureCursor caller)
        (captureRegion site demand captureReceiver scope .active operand caller) initial := by
      have shape : captureCursor.atom = .expression .active [.symbol "collapse-bind",operand] := parsed
      have liveScope : captureCursor.scope = scope := by cbv
      have anchor : pendingBodyDepth (initial.parentSourceDepth site.parent) captureCursor [] = none := by cbv
      have actual := Opens.bodyCapture (dispatch := env.dispatch) (policy := .ready) (before := initial)
        (site := site) (demand := demand) (frame := caller) (parents := []) shape
      rw [liveScope,anchor] at actual
      exact actual
    exact SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.enter opened)
  have events := ExpressionCollection.completed_observed_batch [] operand.erase [] captureResume (observeCapture .active caller) child_run
  have packedReply : Step (pending HELiveRawSnapshotControls.reached (captureResume (rows.map Answer.raw)))
      (pending closed (.functionValue site demand captureCursor packed caller)) :=
    move (Instruction.captureBindings (snapshot_rows_from_raw rows))
  exact (((Relation.ReflTransGen.single entered).tail before).trans events).tail packedReply

protected def packetArgs : HERawRangeContinuation.Args :=
  ⟨invocation.reduced,packed,.ofAtom Atom.atomType,env.services.contextPayload ()⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (packetArgs)
protected def packetResumption : HERawRangeContinuation.Resumption :=
  ⟨packetArgs,captureRange.allocation.names.returned,env.rangeReturnToken⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (packetResumption)
protected def packetLayout := packetResumption.layout savedRange.scope savedRange.scope
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (packetLayout)
protected def checkedPacket := prepareRangeCheck site packetResumption packetLayout kept closed
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (checkedPacket)
protected def published : Conf := ⟨checkedPacket.2,[],[.raw (packed,kept)]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (published)

theorem capture_publishes_through_its_caller :
    HELiveRawSnapshotControls.Path (pending beforeInvocation (.invoke callerSite invocation)) published := by
  have projected : captureCursor.Exits closed.sharedScopes caller schedule packed packed kept :=
    (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have resumes : HERawRangeContinuation.reachedReadback savedRange closed.sharedScopes 0 packed =
      some (packetResumption,packetLayout) := by cbv
  have returned : HELiveRawSnapshotControls.Path (pending closed (.functionValue site demand captureCursor packed caller))
      (pending checkedPacket.2 (.rangeCheck site demand checkedPacket.1 kept)) :=
    range_receives_at_suffix (env := env) (saved := savedRange) (address := 0) [] [] rfl rfl projected
      (resume_range_exact.mpr ⟨packetResumption,packetLayout,resumes,rfl,prepare_checked_range (by cbv)⟩)
  have guard : Step (pending checkedPacket.2 (.rangeCheck site demand checkedPacket.1 kept))
      (pending checkedPacket.2 (checkedPacket.1.enter site demand kept)) :=
    move (Instruction.rangeGuard (pending_range_unbounded ..))
  have checks : Step (pending checkedPacket.2 (checkedPacket.1.enter site demand kept))
      (pending checkedPacket.2 (.rangeReadback site checkedPacket.1.readback packed kept)) := by
    apply move
    exact Instruction.deliver (origin := .primitiveMetta) (by
      unfold EntryOrigin.Allows
      change HERawInvocationSyntax.mettaEntryAction Policy.ready.reentry packed.status packed.erase packetArgs.range.erase = .deliver
      rw [show packetArgs.range.erase = Atom.atomType from Value.erase_ofAtom _]
      exact HERawInvocationSyntax.metta_atom_demand ..)
  have readback : HELiveRawSnapshotControls.Path (pending checkedPacket.2 (.rangeReadback site checkedPacket.1.readback packed kept))
      (pending checkedPacket.2 (.returnValue site packed kept)) := fixed_range_readback_at_suffix [] [] (by cbv)
  have finalExit : RawBindingScopeExit.Exits kept scope.contains ⟨scope,[]⟩ packed packed kept :=
    (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have emit : Step (pending checkedPacket.2 (.returnValue site packed kept)) published :=
    SourceStep.pop (waiting := []) (past := []) (lifted (Instruction.returnValue rfl finalExit))
  exact ((((capture_resumes_with_the_original_frame_in_the_reached_world.trans returned).tail guard).tail checks).trans readback).tail emit

theorem the_snapshot_packet_is_a_transform_publication :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit instruction)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending beforeInvocation (.invoke callerSite invocation))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit published) ∧
      observePath (publication (ScheduledAlternatives.machine Unit instruction)) path = [.raw (packed,kept)] :=
  ScheduledAlternatives.source_run_fires Unit capture_publishes_through_its_caller

theorem capture_recovers_its_completed_source_evaluation :
    ExpressionCollection.CompletedCall base expression (Opens .ready env.dispatch)
      beforeInvocation (.invoke callerSite invocation) [.raw (packed,kept)] checkedPacket.2 :=
  (completed_call_firings_iff Unit env .ready views depth beforeInvocation checkedPacket.2 _ [.raw (packed,kept)]).mpr
    the_snapshot_packet_is_a_transform_publication

/-- The one ignored occurrence was Empty, not the error. Different
physical occurrences of the same held term receive different handles. -/
theorem the_packet_preserves_order_marks_aliases_and_cycles :
    ∃ pairs, packed = .expression .active pairs ∧
      RawBindingSnapshots.ReadsWord closed.snapshots pairs [(failure,kept),(held,kept),(held,kept)] ∧
      closed.snapshots = [[],kept,kept,kept] := by
  obtain ⟨pairs,shape,read⟩ := RawBindingSnapshots.capture_reads_exact HELiveRawSnapshotControls.reached.snapshots rows
  have expected : RawBindingSnapshots.survivors rows = [(failure,kept),(held,kept),(held,kept)] := by cbv
  exact ⟨pairs,shape,expected ▸ read,by cbv⟩

theorem an_older_snapshot_is_still_available :
    RawBindingSnapshots.Loads closed.snapshots (RawBindingSnapshots.handle 0) [] :=
  RawBindingSnapshots.capture_preserves_old_reads
    (show RawBindingSnapshots.Loads HELiveRawSnapshotControls.reached.snapshots (RawBindingSnapshots.handle 0) [] from ⟨0,rfl,rfl⟩) rows

theorem the_stored_cycle_still_has_cyclic_readout :
    RawBindingReadout.resolve (RawBindingScopeExit.graph kept) ⟨[],"loop"⟩ = .cycle := by cbv

theorem the_snapshot_history_does_not_replace_the_reached_world : closed.ambient = 1 := rfl

protected def emptyBody : Cursor :=
  ⟨.expression .active [.symbol "collapse-bind",missing],scope,[],.functionResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls (emptyBody)
private def emptyOperand : Cursor := ⟨missing,scope,[],.operandResult (some .capture)⟩
private def emptyReceiver : Receiver := .minimal demand emptyBody []
private def emptyReply := RawBindingSnapshots.capture initial.snapshots [(missing,kept)]

/-- A bare Empty operand reaches the batch boundary as one occurrence.
Capture omits it and then returns a single empty packet to the saved
parent; returning no answers instead would change the program. -/
theorem a_body_capture_of_empty_returns_one_empty_packet :
    HELiveRawSnapshotControls.Path (pending initial (.functionBody site demand emptyBody caller))
      (pending initial (.functionValue site demand emptyBody (.expression .active []) caller)) := by
  let entry := Work.openCaptureOperand site demand scope missing caller
  let childRun := pending initial entry
  let receive := Work.captureBindings site demand emptyReceiver caller
  have opens : Step (pending initial (.functionBody site demand emptyBody caller))
      (ExpressionCollection.enclose [] missing.erase [] childRun (.batch receive (observeCapture .active caller))) := by
    have opened : Opens .ready env.dispatch initial (.functionBody site demand emptyBody caller)
        (captureRegion site demand emptyReceiver scope .active missing caller) initial :=
      Opens.bodyCapture rfl
    exact SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.enter opened)
  have prepared : CaptureStep receive caller childRun (pending initial (.functionBody site demand emptyOperand caller)) :=
    capture_pending [] [] (Instruction.openCaptureOperand (activation := ⟨.pending missing,demand,emptyOperand,[]⟩) (by cbv))
  have terminal : CaptureStep receive caller (pending initial (.functionBody site demand emptyOperand caller))
      (pending initial (.functionChild site demand emptyOperand missing kept)) :=
    capture_pending [] []
      (Instruction.bodyTerminal (schedule := schedule) (body_depth_unbounded ..) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have collected : CaptureStep receive caller (pending initial (.functionChild site demand emptyOperand missing kept))
      ⟨initial,[],[.raw (missing,kept)]⟩ :=
    capture_return [] [] (Instruction.operandDone rfl rfl)
  have all := ExpressionCollection.completed_observed_batch [] missing.erase [] receive (observeCapture .active caller)
    (((Relation.ReflTransGen.single prepared).tail terminal).tail collected)
  have returns : Step (pending initial (receive [.raw (missing,kept)]))
      (pending ({initial with snapshots := emptyReply.2})
        (.functionValue site demand emptyBody emptyReply.1 caller)) :=
    move (Instruction.captureBindings (snapshot_rows_from_raw [(missing,kept)]))
  have packet : emptyReply.1 = .expression .active [] := by cbv
  have history : emptyReply.2 = initial.snapshots := by cbv
  have state : {initial with snapshots := emptyReply.2} = initial := by simp [history,initial]
  rw [packet,state] at returns
  exact ((Relation.ReflTransGen.single opens).trans all).tail returns

namespace Restore

open RawBindingSnapshots (handle)
open RawBindingScopeExit (Frame)

protected def access : HERawSnapshotRestore.Access :=
  ⟨RawBindingReconciliation.structural,
    fun a b => some ((Value.grounded a).erase == (Value.grounded b).erase),24,
    fun _ input => some (Atom.toString input.erase)⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (access)

protected def receipt (index : Nat) : RawBindingScopeExit.Class :=
  ⟨["receipt"],"receipt",some (.grounded (handle index))⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (receipt)

protected def savedAliases : Frame := [⟨["a","b"],"a",none⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (savedAliases)
protected def distinctAliases : Frame := [⟨["a"],"a",none⟩,⟨["b"],"b",none⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (distinctAliases)
protected def olderHistory : RawBindingSnapshots.Store := [savedAliases,distinctAliases,[receipt 0],[receipt 1]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (olderHistory)
protected def savedCaller : Frame := [receipt 3]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (savedCaller)
protected def firstFrame : Frame := [⟨["x"],"x",some bound⟩,receipt 2]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (firstFrame)
protected def lastFrame : Frame := [receipt 2]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (lastFrame)
protected def firstRow : RawBindingSnapshots.Result := (.var "x",firstFrame)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (firstRow)
protected def lastRow : RawBindingSnapshots.Result := (.symbol "last",lastFrame)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (lastRow)
protected def restoreWord : List RawBindingSnapshots.Result := [firstRow,firstRow,lastRow]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (restoreWord)
protected def payload := RawBindingSnapshots.capture olderHistory restoreWord
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (payload)
protected def restoreInput : Value := .expression .active [.symbol "superpose-bind",payload.1]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (restoreInput)
protected def restoreScope : List String := ["x","receipt"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (restoreScope)
private def restoreSchedule : RawBindingScopeExit.Schedule := ⟨restoreScope,[]⟩
protected def reachedRead : State :=
  { HELiveRawSnapshotControls.reached with
    snapshots := payload.2
    snapshotAccess := some access
    parentScope := fun _ => some restoreScope }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (reachedRead)
protected def earlierRead : State := { reachedRead with ambient := 0, snapshots := olderHistory }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (earlierRead)

private theorem reads_word :
    HERawSnapshotRestore.readCall access depth reachedRead.snapshots savedCaller restoreInput = some restoreWord := by cbv

protected def restoreInvocation : Call := ⟨restoreInput,Atom.atomType,[],[],savedCaller⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (restoreInvocation)
protected def restoreDemand : ReturnDemand := ReturnDemand.ofCall restoreInvocation restoreInvocation.range
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (restoreDemand)
protected def restoreCursor : Cursor := ⟨restoreInput,restoreScope,[],.operandResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (restoreCursor)
protected def restoreReceiver : Receiver := .minimal restoreDemand restoreCursor []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (restoreReceiver)
def restoreDestination : Destination Unit Nat := .resume site restoreDemand restoreReceiver
protected def restoreTask : HELiveRawSnapshotControls.Task := .restoreBindings restoreDestination restoreInput savedCaller
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (restoreTask)

private theorem invoked_input : restoreInvocation.input = restoreInput := by cbv

private theorem not_a_host_call : ¬Spec.Eval.Minimal.HostCall env.dispatch restoreInvocation.input.erase := by
  rw [invoked_input]
  rintro ⟨operator,arguments,shape,nativeOp⟩
  have head : Atom.symbol "superpose-bind" = operator := (List.cons.inj (Atom.expression.inj
    ((show restoreInput.erase = .expression [.symbol "superpose-bind",payload.1.erase] by cbv).symm.trans shape))).1
  change operator = .grounded hook at nativeOp
  cases head.trans nativeOp

private theorem body_enters (state : State) :
    Step (pending state (.functionBody site restoreDemand restoreCursor savedCaller)) (pending state restoreTask) :=
  move (Instruction.functionRestore ⟨.active,[payload.1],rfl⟩)

private theorem invoke_enters (state : State) :
    Step (pending state (.invoke site restoreInvocation restoreReceiver)) (pending state restoreTask) := by
  have entered : base (.invoke site restoreInvocation restoreReceiver) state
      [.pending (.restoreBindings restoreDestination restoreInvocation.input savedCaller)] state :=
    Instruction.invokeRestore True.intro not_a_host_call (invoked_input.symm ▸ ⟨.active,[payload.1],rfl⟩)
  rw [invoked_input] at entered
  exact move entered

protected def nextResult (saved : RawBindingSnapshots.Result) : HELiveRawSnapshotControls.Job :=
  .ordinary (.functionValue site restoreDemand restoreCursor saved.1 saved.2)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (nextResult)

theorem body_and_invocation_use_the_same_reached_read :
    Step (pending earlierRead (.functionBody site restoreDemand restoreCursor savedCaller)) (pending earlierRead restoreTask) ∧
    Step (pending earlierRead (.invoke site restoreInvocation restoreReceiver)) (pending earlierRead restoreTask) ∧
    Step (pending reachedRead restoreTask) ⟨reachedRead,restoreWord.map nextResult,[]⟩ ∧
    ¬RawBindingSnapshots.ReadsPacket earlierRead.snapshots payload.1 restoreWord := by
  refine ⟨body_enters earlierRead,invoke_enters earlierRead,?_,?_⟩
  · have restored : base restoreTask reachedRead (restorationOffers restoreDestination restoreWord) reachedRead :=
      Instruction.restoreBindings rfl reads_word
    exact SourceStep.pop (waiting := []) (past := []) (lifted restored)
  · intro impossible
    have old := (RawBindingSnapshots.read_packet_iff ..).mpr impossible
    have absent : RawBindingSnapshots.readPacket earlierRead.snapshots payload.1 = none := by cbv
    rw [absent] at old
    cases old

private theorem finish_saved (saved : RawBindingSnapshots.Result) (waiting : List HELiveRawSnapshotControls.Job) (past : List Answer)
    (throughScope : RawBindingScopeExit.Exits saved.2 restoreScope.contains restoreSchedule saved.1 saved.1 saved.2) :
    HELiveRawSnapshotControls.Path ⟨reachedRead,waiting ++ [nextResult saved],past⟩ ⟨reachedRead,waiting,past ++ [.raw saved]⟩ := by
  have leave : base (.functionValue site restoreDemand restoreCursor saved.1 saved.2) reachedRead
      [.pending (.functionChild site restoreDemand restoreCursor saved.1 saved.2)] reachedRead :=
    Instruction.functionValue throughScope
  have complete : base (.functionChild site restoreDemand restoreCursor saved.1 saved.2) reachedRead
      [.finished (.raw saved)] reachedRead := Instruction.operandDone rfl rfl
  exact (Relation.ReflTransGen.single (SourceStep.pop (waiting := waiting) (past := past) (lifted leave))).tail
    (SourceStep.pop (lifted complete))

private theorem return_first : RawBindingScopeExit.Exits firstFrame restoreScope.contains restoreSchedule
    firstRow.1 firstRow.1 firstFrame := (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
private theorem return_last : RawBindingScopeExit.Exits lastFrame restoreScope.contains restoreSchedule
    lastRow.1 lastRow.1 lastFrame := (RawBindingScopeExit.exit_exact ..).mpr (by cbv)

theorem nested_restore_is_unread_and_pops_last_first :
    HELiveRawSnapshotControls.Path (pending reachedRead (.invoke site restoreInvocation restoreReceiver))
      ⟨reachedRead,[],[.raw lastRow,.raw firstRow,.raw firstRow]⟩ := by
  have restored : base restoreTask reachedRead (restorationOffers restoreDestination restoreWord) reachedRead :=
    Instruction.restoreBindings rfl reads_word
  have issue : Step (pending reachedRead restoreTask) ⟨reachedRead,restoreWord.map nextResult,[]⟩ :=
    SourceStep.pop (waiting := []) (past := []) (lifted restored)
  have last := finish_saved lastRow [nextResult firstRow,nextResult firstRow] [] return_last
  have first := finish_saved firstRow [nextResult firstRow] [.raw lastRow] return_first
  have repeated := finish_saved firstRow [] [.raw lastRow,.raw firstRow] return_first
  exact (((Relation.ReflTransGen.single (invoke_enters reachedRead)).tail issue).trans last).trans
    (first.trans repeated)

protected def rootRestoreTask : HELiveRawSnapshotControls.Task := .restoreBindings .report restoreInput savedCaller
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (rootRestoreTask)
protected def rootWord : List Answer := restoreWord.map Answer.raw
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (rootWord)
protected def rootReports : List HECanonicalReports.Presented :=
  [(bound.withStatus .active,[]),(bound.withStatus .active,[]),(lastRow.1,[])]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (rootReports)

private theorem root_step : Step (pending reachedRead rootRestoreTask) ⟨reachedRead,[],rootWord⟩ := by
  have restored : base rootRestoreTask reachedRead (restorationOffers .report restoreWord) reachedRead :=
    Instruction.restoreBindings rfl reads_word
  have offered : restorationOffers (.report : Destination Unit Nat) restoreWord = rootWord.map Offer.finished := by cbv
  rw [offered] at restored
  exact SourceStep.pop (waiting := []) (past := []) (lifted restored)

theorem top_level_readout_is_ordered_transform_publication :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit instruction)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending reachedRead rootRestoreTask)) ∧
      Represents last (ScheduledAlternatives.quiescent Unit ⟨reachedRead,[],rootWord⟩) ∧
      let published := observePath (publication (ScheduledAlternatives.machine Unit instruction)) path
      published = rootWord ∧ HELiveRawPublicReports.word .ready [] published = rootReports := by
  obtain ⟨first,last,path,start,done,observed⟩ :=
    ScheduledAlternatives.source_run_fires Unit (Relation.ReflTransGen.single root_step)
  refine ⟨first,last,path,start,done,observed,?_⟩
  rw [observed]
  cbv

theorem top_level_readout_recovers_the_completed_source_word :
    ∃ occurrences, ExpressionCollection.CompletedCall base expression (Opens .ready env.dispatch)
      reachedRead rootRestoreTask occurrences reachedRead ∧
      HELiveRawPublicReports.word .ready [] occurrences = rootReports := by
  obtain ⟨first,last,path,start,finish,observed,read⟩ := top_level_readout_is_ordered_transform_publication
  apply (HELiveRawPublicReports.completed_public_word_iff Unit env .ready views depth
    reachedRead reachedRead rootRestoreTask [] rootReports).mpr
  refine ⟨first,last,path,start,?_,read⟩
  simpa only [observed] using finish

protected def unreadable : Value := .expression .held [.symbol "superpose-bind",.symbol "bad"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (unreadable)
protected def diagnosticText : String :=
  "expected: (superpose-bind (: <collapsed> Expression)), where <collapsed> is a list of (<atom> <bindings>) pairs, found: (superpose-bind bad)"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (diagnosticText)
protected def diagnostic : Value := .expression .active [.symbol "Error",unreadable,.symbol diagnosticText]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (diagnostic)

theorem bad_packet_returns_its_actual_subject_and_original_caller :
    base (.restoreBindings restoreDestination unreadable savedCaller) reachedRead
      [.pending (receiveProduced site restoreDemand diagnostic savedCaller restoreReceiver)] reachedRead := by
  have shown : access.display reachedRead.snapshots unreadable = some "(superpose-bind bad)" := by
    simp [access,unreadable,Value.erase,Atom.toString]
  have parsed : HERawSnapshotRestore.disassemble unreadable = some [.symbol "bad"] := rfl
  have rejected : HERawSnapshotRestore.inspect access depth reachedRead.snapshots savedCaller [.symbol "bad"] =
      some .malformed := by cbv
  have text : HERawSnapshotRestore.malformedMessage "(superpose-bind bad)" = diagnosticText := by decide
  have subject : HERawSnapshotRestore.malformedValue unreadable "(superpose-bind bad)" = diagnostic := by
    simp [HERawSnapshotRestore.malformedValue,text,diagnostic]
  have invalid : HERawSnapshotRestore.readCall access depth reachedRead.snapshots savedCaller unreadable =
      some [(diagnostic,savedCaller)] := by simp [HERawSnapshotRestore.readCall,parsed,rejected,shown,subject]
  exact Instruction.restoreBindings rfl invalid

theorem an_empty_packet_has_no_branches :
    base (.restoreBindings .report (.expression .active [.symbol "superpose-bind",.expression .held []]) savedCaller)
      reachedRead [] reachedRead := Instruction.restoreBindings (word := []) rfl (by cbv)

protected def tightAccess : HERawSnapshotRestore.Access := {access with equalityDepth := 2}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (tightAccess)
protected def tightSession : State := {reachedRead with snapshotAccess := some tightAccess}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (tightSession)

theorem unfinished_equality_is_not_a_finished_agenda :
    ∀ offers after, ¬ instruction (.ordinary rootRestoreTask) tightSession offers after := by
  intro offers after ran
  cases ran with
  | ordinary primitive => exact unfinished_restoration_cannot_take_a_step (access := tightAccess) rfl (by cbv) primitive
  | enter opened => cases opened

protected def chainTemplate : Value := .expression .active [.symbol "superpose-bind",.var "packet"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (chainTemplate)
protected def chainSlot : HERawFunctionFrames.Chain := ⟨"packet",chainTemplate,[],.active⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (chainSlot)
protected def captureValue : Value := .expression .active [.symbol "collapse-bind",bound]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (captureValue)
protected def chainProgram : Value := .expression .active [.symbol "chain",captureValue,.var "packet",chainTemplate]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (chainProgram)
protected def chainCursor : Cursor := ⟨captureValue,[],[chainSlot],.operandResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (chainCursor)
private def captureOperand : Cursor := ⟨bound,[],[],.operandResult (some .capture)⟩
protected def chainStart : State :=
  { reachedRead with
    snapshots := []
    parentScope := fun _ => some [] }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (chainStart)
protected def newPacket := RawBindingSnapshots.capture chainStart.snapshots [(bound,[])]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (newPacket)
protected def chainReached : State := {chainStart with snapshots := newPacket.2}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.Restore (chainReached)
private def nextInput : Value := .expression .active [.symbol "superpose-bind",newPacket.1]
private def nextCursor : Cursor := ⟨nextInput,[],[],.operandResult⟩
private def captureReceiver : Receiver := .minimal demand chainCursor []
private def nextReceiver : Receiver := .minimal demand nextCursor []
private def nextDestination : Destination Unit Nat := .resume site demand nextReceiver
private def captureReply := Work.captureBindings site demand captureReceiver []
private def emptyExit : RawBindingScopeExit.Schedule := ⟨[],[]⟩

private theorem chain_is_installed :
    activateInstallation (env.diagnostics.display chainStart.ambient) [] .operandResult demand []
      (HERawFunctionFrames.plan .throughFunctions [] chainProgram []) =
        some ⟨.pending captureValue,demand,chainCursor,[]⟩ := by cbv

private theorem no_scope_edit (value : Value) : RawBindingScopeExit.Exits [] ([].contains) emptyExit value value [] := by
  have complete : RawBindingScopeExit.complete [] ([].contains) emptyExit := by
    simp [RawBindingScopeExit.complete,RawBindingScopeExit.names,emptyExit]
  refine .returnToParent complete ?_ (.nil []) .nil
  exact (RawBindingScopeExit.exposes_iff ..).mpr (by
    simp [RawBindingScopeExit.expose,RawBindingScopeExit.departing,RawBindingScopeExit.names,Value.substitute_identity])

private def chainCaptureEntry := Work.openCaptureOperand site demand [] bound []

private theorem capture_child_terminates : CapturePath captureReply []
    (pending chainStart chainCaptureEntry)
    ⟨chainStart,[],[.raw (bound,[])]⟩ := by
  have prepared : CaptureStep captureReply [] (pending chainStart chainCaptureEntry)
      (pending chainStart (.functionBody site demand captureOperand [])) :=
    capture_pending [] [] (Instruction.openCaptureOperand (activation := ⟨.pending bound,demand,captureOperand,[]⟩) (by cbv))
  have leave : CaptureStep captureReply [] (pending chainStart (.functionBody site demand captureOperand []))
      (pending chainStart (.functionChild site demand captureOperand bound [])) :=
    capture_pending [] [] (Instruction.bodyTerminal (body_depth_unbounded ..) (by cbv) (no_scope_edit bound))
  have done : CaptureStep captureReply [] (pending chainStart (.functionChild site demand captureOperand bound []))
      ⟨chainStart,[],[.raw (bound,[])]⟩ :=
    capture_return [] [] (Instruction.operandDone rfl rfl)
  exact ((Relation.ReflTransGen.single prepared).tail leave).tail done

theorem a_chain_captures_then_restores_a_fresh_packet_in_one_run :
    activateInstallation (env.diagnostics.display chainStart.ambient) [] .operandResult demand []
      (HERawFunctionFrames.plan .throughFunctions [] chainProgram []) =
        some ⟨.pending captureValue,demand,chainCursor,[]⟩ ∧
    HELiveRawSnapshotControls.Path (pending chainStart (.functionBody site demand chainCursor []))
      ⟨chainReached,[],[.raw (bound,[])]⟩ ∧ chainReached.snapshots = [[]] := by
  refine ⟨chain_is_installed,?_,by cbv⟩
  let childRun := pending chainStart chainCaptureEntry
  have opens : Step (pending chainStart (.functionBody site demand chainCursor []))
      (ExpressionCollection.enclose [] bound.erase [] childRun (.batch captureReply (observeCapture .active []))) :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.enter
      (Opens.bodyCapture rfl))
  have child := ExpressionCollection.completed_observed_batch [] bound.erase [] captureReply
    (observeCapture .active []) capture_child_terminates
  have captureStep : Step (pending chainStart (captureReply [.raw (bound,[])]))
      (pending chainReached (.functionValue site demand chainCursor newPacket.1 [])) :=
    move (Instruction.captureBindings (snapshot_rows_from_raw [(bound,[])]))
  have passes : Step (pending chainReached (.functionValue site demand chainCursor newPacket.1 []))
      (pending chainReached (.functionChild site demand chainCursor newPacket.1 [])) :=
    move (Instruction.functionValue (no_scope_edit newPacket.1))
  have fills : Step (pending chainReached (.functionChild site demand chainCursor newPacket.1 []))
      (pending chainReached (.functionBody site demand nextCursor [])) :=
    move (Instruction.chainNext (chain := chainSlot) (remaining := [])
      (activation := ⟨.pending nextInput,demand,nextCursor,[]⟩) rfl (by cbv))
  have schedules : Step (pending chainReached (.functionBody site demand nextCursor []))
      (pending chainReached (.restoreBindings nextDestination nextInput [])) :=
    move (Instruction.functionRestore ⟨.active,[newPacket.1],rfl⟩)
  have reads : HERawSnapshotRestore.readCall access depth chainReached.snapshots [] nextInput = some [(bound,[])] := by cbv
  have restores : Step (pending chainReached (.restoreBindings nextDestination nextInput []))
      (pending chainReached (.functionValue site demand nextCursor bound [])) :=
    move (Instruction.restoreBindings rfl reads)
  have exits : Step (pending chainReached (.functionValue site demand nextCursor bound []))
      (pending chainReached (.functionChild site demand nextCursor bound [])) :=
    move (Instruction.functionValue (no_scope_edit bound))
  have done : Step (pending chainReached (.functionChild site demand nextCursor bound []))
      ⟨chainReached,[],[.raw (bound,[])]⟩ := SourceStep.pop (waiting := []) (past := [])
    (lifted (Instruction.operandDone rfl rfl))
  exact (((((((Relation.ReflTransGen.single opens).trans child).tail captureStep).tail passes).tail fills).tail schedules).tail
    restores).tail exits |>.tail done

#print axioms body_and_invocation_use_the_same_reached_read
#print axioms nested_restore_is_unread_and_pops_last_first
#print axioms top_level_readout_is_ordered_transform_publication
#print axioms top_level_readout_recovers_the_completed_source_word
#print axioms bad_packet_returns_its_actual_subject_and_original_caller
#print axioms an_empty_packet_has_no_branches
#print axioms unfinished_equality_is_not_a_finished_agenda
#print axioms a_chain_captures_then_restores_a_fresh_packet_in_one_run

end Restore

#print axioms capture_resumes_with_the_original_frame_in_the_reached_world
#print axioms capture_publishes_through_its_caller
#print axioms the_snapshot_packet_is_a_transform_publication
#print axioms capture_recovers_its_completed_source_evaluation
#print axioms the_packet_preserves_order_marks_aliases_and_cycles
#print axioms an_older_snapshot_is_still_available
#print axioms the_stored_cycle_still_has_cyclic_readout
#print axioms the_snapshot_history_does_not_replace_the_reached_world
#print axioms a_body_capture_of_empty_returns_one_empty_packet

namespace ReachedParent

protected def firstValue : Value := .expression .held [.symbol "retained",.expression .held [.symbol "mark"]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (firstValue)
protected def explicitReturn : Value := .expression .active [.symbol "return",firstValue]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (explicitReturn)
protected def missingReturn : Value := .expression .held [.symbol "no-explicit-return"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (missingReturn)
protected def body : Value := .expression .held [.symbol "function",operand]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (body)
protected def shell : Cursor :=
  ⟨.expression .held [.symbol "collapse-bind",body],scope,[],.operandResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (shell)
protected def saved : Cursor :=
  ⟨(HERawFunctionFrames.WrapperFrame.function .held scope).savedAtom,scope,[],.operandResult (some .capture)⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (saved)
protected def inner : Cursor := ⟨operand,scope,[],.functionResult .held⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (inner)
protected def innerDemand : ReturnDemand := {demand with savedParent := some .capture}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (innerDemand)
protected def parents : LocalParents := [(demand,saved)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (parents)
private def receives : Receiver := .minimal innerDemand inner parents
private def reads := evalCall innerDemand inner subject caller
protected def alternatives : List HERawGroundedInvocation.NativeOccurrence := [(missingReturn,caller),(explicitReturn,caller)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (alternatives)
protected def reached : State := afterGrounded initial 1 (.occurrences alternatives)
protected def reply : HERawGroundedInvocation.PrimitiveReply := .ok [(missingReturn,none),(explicitReturn,none)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (reply)
protected def program : Environment Unit Nat :=
  {env with produceGrounded := fun _ world value outcome next =>
    value = subject ∧ outcome = reply ∧ next = world + 1}
private def pack := Work.captureBindings site demand (.minimal demand shell []) caller
private def completion := ExpressionCollection.Completion.batch pack (observeCapture .held caller)
protected def initialTask := Work.functionBody site demand shell caller
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (initialTask)
private def openingTask := Work.openCaptureOperand site demand scope body caller
protected def firstWord : List RawBindingSnapshots.Result := [(firstValue,kept)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (firstWord)
protected def savedParent := RawBindingSnapshots.captureParent .held ReachedParent.reached.snapshots caller firstWord
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (savedParent)
protected def failed := HERawFunctionFrames.noReturn savedParent.1
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (failed)
protected def inspected : State := {ReachedParent.reached with snapshots := savedParent.2}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (inspected)
protected def finalWord := firstWord ++ [(failed,kept)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (finalWord)
protected def collected := RawBindingSnapshots.capture inspected.snapshots finalWord
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (collected)
protected def finalState : State := {inspected with snapshots := collected.2}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (finalState)
protected def finalAnswer : Answer := .raw (collected.1,kept)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (finalAnswer)
private def retained : RawBindingScopeExit.Schedule := ⟨scope,[]⟩

protected abbrev core := Instruction ReachedParent.program .ready views depth (Parent := Nat)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (core)
protected abbrev machine := machineInstruction (Parent := Nat) ReachedParent.program .ready views depth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (machine)
private abbrev Child := ExpressionCollection.ChildStep machine completion
private abbrev Outer := SourceStep machine

private def atWork (world : State) (work : HELiveRawSnapshotControls.Task) (waiting : List HELiveRawSnapshotControls.Job) (past : List Answer) : Conf :=
  ⟨world,waiting ++ [.ordinary work],past⟩

private theorem child_pending {world nextWorld : State} {work next : HELiveRawSnapshotControls.Task}
    (waiting : List HELiveRawSnapshotControls.Job) (past : List Answer) (event : core work world [.pending next] nextWorld)
    (unchanged : observeCapture .held caller past work = work := by rfl) :
    Child (atWork world work waiting past) (atWork nextWorld next waiting past) :=
  capture_pending waiting past event unchanged

private theorem child_return {world : State} {work : HELiveRawSnapshotControls.Task} {answer : Answer}
    (waiting : List HELiveRawSnapshotControls.Job) (past : List Answer) (event : core work world [.finished answer] world)
    (unchanged : observeCapture .held caller past work = work := by rfl) :
    Child (atWork world work waiting past) ⟨world,waiting,past ++ [answer]⟩ :=
  capture_return waiting past event unchanged

private def nativeTask (value : Value) : HELiveRawSnapshotControls.Task :=
  .nativeOccurrence site receives reads .raw .completed (value,caller)
protected def functionReturn (value : Value) : HELiveRawSnapshotControls.Task := .functionChild site innerDemand inner value kept parents
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls.ReachedParent (functionReturn)

private theorem produces_two_alternatives :
    ReachedParent.program.groundedAt initial () reads depth .raw .completed
      (.occurrences alternatives) ReachedParent.reached.ambient := by
  refine ⟨rfl,hook,[],reply,?_,rfl,rfl,rfl,?_,?_⟩
  · have input : reads.input = subject := by cbv
    simpa only [input] using (show subject.erase = .expression [.grounded hook] by cbv)
  · exact ⟨by cbv,rfl,rfl⟩
  · cbv

private theorem enter_child :
    Relation.ReflTransGen Child (pending initial openingTask)
      ⟨ReachedParent.reached,[.ordinary (nativeTask missingReturn),.ordinary (nativeTask explicitReturn)],[]⟩ := by
  have prepares : Child (pending initial openingTask) (pending initial (.functionBody site innerDemand inner caller parents)) :=
    child_pending [] [] (Instruction.openCaptureOperand (activation := ⟨.pending operand,innerDemand,inner,parents⟩) (by cbv))
  have enters : Child (pending initial (.functionBody site innerDemand inner caller parents))
      (pending initial (.invoke site reads receives)) :=
    child_pending [] [] (Instruction.functionInvoke .eval)
  have issued : core (.invoke site reads receives) initial (nativeOffers site receives reads .raw .completed
      (.occurrences alternatives)) ReachedParent.reached :=
    Instruction.groundedPlain (entered := ⟨site,receives,initial,()⟩) True.intro rfl produces_two_alternatives rfl
  have splits : Child (pending initial (.invoke site reads receives))
      ⟨ReachedParent.reached,[.ordinary (nativeTask missingReturn),.ordinary (nativeTask explicitReturn)],[]⟩ :=
    ExpressionCollection.ChildStep.pop (completion := completion) (inside := []) (received := [])
      (work := ExpressionCollection.Job.ordinary (.invoke site reads receives))
      (ExpressionCollection.Instruction.ordinary issued)
  exact ((Relation.ReflTransGen.single prepares).tail enters).tail splits

private theorem to_function_return (value : Value) (waiting : List HELiveRawSnapshotControls.Job) (past : List Answer)
    (projects : RawBindingScopeExit.Exits caller scope.contains schedule value value kept) :
    Relation.ReflTransGen Child (atWork ReachedParent.reached (nativeTask value) waiting past)
      (atWork ReachedParent.reached (functionReturn value) waiting past) := by
  have offers : Child (atWork ReachedParent.reached (nativeTask value) waiting past)
      (atWork ReachedParent.reached (.produced site receives (ReturnDemand.ofCall reads reads.range) .completed value caller) waiting past) :=
    child_pending waiting past Instruction.nativeOccurrence
  have completes : Child
      (atWork ReachedParent.reached (.produced site receives (ReturnDemand.ofCall reads reads.range) .completed value caller) waiting past)
      (atWork ReachedParent.reached (.functionValue site innerDemand inner value caller parents) waiting past) :=
    child_pending waiting past Instruction.completedMinimal
  have exits : Child (atWork ReachedParent.reached (.functionValue site innerDemand inner value caller parents) waiting past)
      (atWork ReachedParent.reached (functionReturn value) waiting past) :=
    child_pending waiting past (Instruction.functionValue projects)
  exact ((Relation.ReflTransGen.single offers).tail completes).tail exits

private theorem first_reaches_capture :
    Relation.ReflTransGen Child (pending initial openingTask)
      ⟨ReachedParent.reached,[.ordinary (nativeTask missingReturn)],firstWord.map Answer.raw⟩ := by
  let waiting : List HELiveRawSnapshotControls.Job := [.ordinary (nativeTask missingReturn)]
  have pendingReturn := to_function_return explicitReturn waiting []
    ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have usesExplicit : Child (atWork ReachedParent.reached (functionReturn explicitReturn) waiting [])
      (atWork ReachedParent.reached (.functionValue site demand saved firstValue kept) waiting []) :=
    child_pending waiting [] (Instruction.frameDoneInside rfl rfl
      (ReturnDemand.complete_returns_without_reading_again innerDemand .active firstValue))
  have exits : Child (atWork ReachedParent.reached (.functionValue site demand saved firstValue kept) waiting [])
      (atWork ReachedParent.reached (.functionChild site demand saved firstValue kept) waiting []) :=
    child_pending waiting [] (Instruction.functionValue (schedule := retained)
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have receivesFirst : Child (atWork ReachedParent.reached (.functionChild site demand saved firstValue kept) waiting [])
      ⟨ReachedParent.reached,waiting,firstWord.map Answer.raw⟩ :=
    child_return waiting [] (Instruction.operandDone rfl rfl)
  exact ((((enter_child.trans pendingReturn).tail usesExplicit).tail exits).tail receivesFirst)

private theorem requests_live_parent : innerDemand.complete missingReturn = .needsCapture := by cbv

private theorem children_finish : Relation.ReflTransGen Child (pending initial openingTask)
    ⟨inspected,[],finalWord.map Answer.raw⟩ := by
  let received := firstWord.map Answer.raw
  have pendingReturn := to_function_return missingReturn [] received
    ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have looks : Child (atWork ReachedParent.reached (functionReturn missingReturn) [] received)
      (atWork inspected (.functionValue site demand saved failed kept) [] received) :=
    capture_parent_step rfl rfl requests_live_parent rfl rfl (snapshot_rows_from_raw firstWord)
  have exits : Child (atWork inspected (.functionValue site demand saved failed kept) [] received)
      (atWork inspected (.functionChild site demand saved failed kept) [] received) :=
    child_pending [] received (Instruction.functionValue (schedule := retained)
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have keepsError : Child (atWork inspected (.functionChild site demand saved failed kept) [] received)
      ⟨inspected,[],finalWord.map Answer.raw⟩ :=
    child_return [] received (Instruction.operandDone rfl rfl)
  exact (((first_reaches_capture.trans pendingReturn).tail looks).tail exits).tail keepsError

theorem the_error_names_the_marked_parent_with_exactly_the_earlier_answer :
    ∃ packet token, failed =
        HERawFunctionFrames.noReturn (.expression .held [.symbol "collapse-bind",packet,.grounded token]) ∧
      RawBindingSnapshots.ReadsPacket finalState.snapshots packet firstWord ∧
      RawBindingSnapshots.Loads finalState.snapshots token caller ∧
      ¬ RawBindingSnapshots.ReadsPacket finalState.snapshots packet [] := by
  obtain ⟨packet,token,shape,earlier,entry⟩ :=
    RawBindingSnapshots.capture_parent_exact .held ReachedParent.reached.snapshots caller firstWord
  have keeps : RawBindingSnapshots.survivors firstWord = firstWord := by cbv
  have exactRead : RawBindingSnapshots.ReadsPacket inspected.snapshots packet firstWord := keeps ▸ earlier
  have retainedRead : RawBindingSnapshots.ReadsPacket finalState.snapshots packet firstWord := by
    change RawBindingSnapshots.ReadsPacket (RawBindingSnapshots.capture inspected.snapshots finalWord).2 packet firstWord
    rw [RawBindingSnapshots.capture_store]
    exact exactRead.append _
  refine ⟨packet,token,congrArg HERawFunctionFrames.noReturn shape,retainedRead,
    RawBindingSnapshots.capture_preserves_old_reads entry finalWord,?_⟩
  intro missing
  have a := (RawBindingSnapshots.read_packet_iff ..).mpr retainedRead
  have b := (RawBindingSnapshots.read_packet_iff ..).mpr missing
  have same := Option.some.inj (a.symm.trans b)
  cases same

theorem the_same_request_outside_capture_has_no_instruction {offers : List (Offer HELiveRawSnapshotControls.Job Answer)} {after : State} :
    ¬ machine (.ordinary (functionReturn missingReturn)) ReachedParent.reached offers after := by
  intro ran
  cases ran with
  | ordinary returned => exact a_capture_request_cannot_return_without_its_parent rfl rfl requests_live_parent returned
  | enter opened => cases opened

private theorem completes : Relation.ReflTransGen Outer (pending initial initialTask)
    ⟨finalState,[],[finalAnswer]⟩ := by
  have opened : Outer (pending initial initialTask)
      (ExpressionCollection.enclose [] body.erase [] (pending initial openingTask) completion) :=
    SourceStep.pop (waiting := []) (past := [])
      (ExpressionCollection.Instruction.enter (Opens.bodyCapture rfl))
  have closed := ExpressionCollection.completed_observed_batch [] body.erase [] pack (observeCapture .held caller) children_finish
  have packet : Outer (pending inspected (pack (finalWord.map Answer.raw)))
      (pending finalState (.functionValue site demand shell collected.1 caller)) :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary
      (Instruction.captureBindings (snapshot_rows_from_raw finalWord)))
  have projected : Outer (pending finalState (.functionValue site demand shell collected.1 caller))
      (pending finalState (.functionChild site demand shell collected.1 kept)) :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary
      (Instruction.functionValue (cursor := shell) (schedule := schedule)
        ((RawBindingScopeExit.exit_exact caller shell.scope.contains schedule collected.1 collected.1 kept).mpr (by cbv))))
  have emits : Outer (pending finalState (.functionChild site demand shell collected.1 kept))
      ⟨finalState,[],[finalAnswer]⟩ :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary
      (Instruction.operandDone rfl rfl))
  exact ((((Relation.ReflTransGen.single opened).trans closed).tail packet).tail projected).tail emits

theorem the_live_capture_publishes_only_its_packet_on_transform :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit machine)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending initial initialTask)) ∧
      Represents last (ScheduledAlternatives.quiescent Unit ⟨finalState,[],[finalAnswer]⟩) ∧
      observePath (publication (ScheduledAlternatives.machine Unit machine)) path = [finalAnswer] :=
  ScheduledAlternatives.source_run_fires Unit completes

theorem the_packet_and_reached_program_recover_the_source_completion :
    ExpressionCollection.CompletedCall core expression (Opens .ready ReachedParent.program.dispatch)
      initial initialTask [finalAnswer] finalState ∧
    RawBindingSnapshots.ReadsPacket finalState.snapshots collected.1 finalWord ∧ finalState.ambient = 1 := by
  refine ⟨(completed_call_firings_iff Unit ReachedParent.program .ready views depth initial finalState initialTask
      [finalAnswer]).mpr the_live_capture_publishes_only_its_packet_on_transform,?_,rfl⟩
  have keeps : RawBindingSnapshots.survivors finalWord = finalWord := by cbv
  exact (RawBindingSnapshots.read_packet_iff ..).mp (keeps ▸ RawBindingSnapshots.read_capture inspected.snapshots finalWord)

#print axioms the_error_names_the_marked_parent_with_exactly_the_earlier_answer
#print axioms the_same_request_outside_capture_has_no_instruction
#print axioms the_live_capture_publishes_only_its_packet_on_transform
#print axioms the_packet_and_reached_program_recover_the_source_completion

end ReachedParent

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSnapshotControls
