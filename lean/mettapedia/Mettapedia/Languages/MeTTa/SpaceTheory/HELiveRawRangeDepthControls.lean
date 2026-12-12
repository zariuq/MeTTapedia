module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedEvaluation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodyDepth
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEmbeddedMetta
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# Configured depth of a reached generated range

The same named-space native call returns a held atom at the next
larger limit. At the exact expanded frame depth, it returns
StackOverflow about the actual pending minimal instruction instead.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2300
set_option maxHeartbeats 2800000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (IsErrorRel SelectedTypePolicy)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open HERawTypedPreparation (CastReads)
open HERawEquationEntry (Call)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open ScheduledAlternatives (Source SourceStep Offer)

protected def hook : GroundedValue := .custom "Executor" "held-word"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (hook)
protected def emitted : Value := .expression .held [.symbol "held",.symbol "payload"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (emitted)
protected def invocation : Value := .expression .active [.grounded hook]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (invocation)
protected def call : Call := ⟨invocation,Atom.atomType,[],[],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (call)
protected def payload (isNamed : Bool) : GroundedValue := .custom "Space" (if isNamed then "named" else "current")
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (payload)
protected def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (signature)
protected def site : Site Bool Nat :=
  ⟨5,.head ⟨⟨[],[],.active,.grounded hook,[],Atom.atomType⟩,signature⟩,false,[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (site)

protected def base (maximum : Nat) : Environment Bool Unit where
  view _ _ := Space.empty
  services := {contextPayload := payload, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun value => value = .grounded hook, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
  maxStackDepth := maximum
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (base)

protected def reply : HERawGroundedInvocation.PrimitiveReply := .ok [(emitted,none)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (reply)
protected def execute : HERawGroundedInvocation.ExecuteBindings Bool Unit :=
  fun named _ op args returned _ => named = true ∧ op = hook ∧ args = [] ∧ returned = reply
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (execute)
protected def env (maximum : Nat) := HERawGroundedInvocation.installExecution (base maximum) execute
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (env)
protected def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨Space.empty,[]⟩,fun _ => Space.empty⟩,1⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (snapshot)
protected def casts (_ : Bool) : CastReads Unit := ⟨TypeSubst,HEImportedPullControls.source,⟨10,10⟩,fun _ => snapshot.read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (casts)
protected def bounds := 10
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (bounds)

protected abbrev State := Session Unit Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (State)
protected abbrev Task := Work Bool Nat
protected abbrev Job := ExpressionCollection.Job HELiveRawRangeDepthControls.Task Atom Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (Job)
protected abbrev Conf := Source State Job Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (Conf)
protected abbrev core (maximum : Nat) := Instruction (Parent := Nat) (env maximum) .ready casts bounds
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (core)
protected abbrev machine (maximum : Nat) := machineInstruction (Parent := Nat) (env maximum) .ready casts bounds
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (machine)
protected abbrev Step (maximum : Nat) := SourceStep (machine maximum)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (Step)
protected abbrev Path (maximum : Nat) := Relation.ReflTransGen (Step maximum)

protected def start (ancestor : Option Nat) : State :=
  { ambient := (), names := ⟨[],0⟩, parentScope := fun _ => some []
    parentSourceDepth := fun parent => if parent = site.parent then ancestor else none }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (start)
protected def entered (ancestor : Option Nat) := enterTypedEvalc (env 0) site true (start ancestor) [] call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (entered)
protected def reached (ancestor : Option Nat) :=
  afterGrounded (entered ancestor).state () (.occurrences [(emitted,[])])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (reached)
protected def saved := prepareTypedRange (payload true) (env 0).rangeReturnToken (start none).names [] call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (saved)
protected def cursor := saved.cursor call (payload true) 0
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (cursor)
def demand := ReturnDemand.ofCall call call.range
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (demand)
protected def args : HERawRangeContinuation.Args := ⟨invocation,emitted,.ofAtom Atom.atomType,payload true⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (args)
protected def resumed : HERawRangeContinuation.Resumption :=
  ⟨args,saved.allocation.names.returned,(env 0).rangeReturnToken⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (resumed)
protected def layout := resumed.layout saved.saved.scope saved.saved.scope
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (layout)
protected def armed (ancestor : Option Nat) := prepareRangeCheck (entered none).site resumed layout [] (reached ancestor)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (armed)
protected def rangeWorld (ancestor : Option Nat) := (armed ancestor).2
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (rangeWorld)
protected def queued (ancestor : Option Nat) : HELiveRawRangeDepthControls.Task := .rangeCheck (entered none).site demand (armed ancestor).1 []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (queued)
private def mettaTask (ancestor : Option Nat) : HELiveRawRangeDepthControls.Task := (armed ancestor).1.enter (entered none).site demand []
private def readbackTask (ancestor : Option Nat) (answer : Value) : HELiveRawRangeDepthControls.Task :=
  .rangeReadback (entered none).site (armed ancestor).1.readback answer []
protected def overflow := HERawStackDepth.diagnostic args.mettaInstruction
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (overflow)
protected def pending (state : State) (task : HELiveRawRangeDepthControls.Task) : Conf := ⟨state,[.ordinary task],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (pending)
protected def published (ancestor : Option Nat) (answer : Value) : Conf := ⟨rangeWorld ancestor,[],[.raw (answer,[])]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (published)
protected def beginCall : HELiveRawRangeDepthControls.Task := .invoke site call .typed (.named true)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (beginCall)

private theorem ordinary {maximum : Nat} {before after : State} {task next : HELiveRawRangeDepthControls.Task}
    (event : core maximum task before [.pending next] after) : Step maximum (pending before task) (pending after next) :=
  SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary event)

protected theorem range_cursor_is_reached (ancestor : Option Nat) :
    cursor.Exits (reached ancestor).sharedScopes [] ⟨[],[]⟩ emitted emitted [] :=
  (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (range_cursor_is_reached)

private theorem served (maximum : Nat) (ancestor : Option Nat) :
    (env maximum).groundedAt (reached ancestor) true call bounds .materialized .emitted
      (.occurrences [(emitted,[])]) () :=
  (HERawGroundedInvocation.reached_source_entry_exact (base maximum) execute (reached ancestor) true call bounds
    .materialized .emitted (.occurrences [(emitted,[])]) ()).mpr
      ⟨rfl,rfl,rfl,.active,hook,[],reply,by cbv,rfl,⟨rfl,rfl,rfl,rfl⟩,by cbv⟩

private theorem reaches_the_pending_range (maximum : Nat) (ancestor : Option Nat) :
    HELiveRawRangeDepthControls.Path maximum (pending (start ancestor) beginCall) (pending (rangeWorld ancestor) (queued ancestor)) := by
  let receiver := (entered ancestor).receiver
  let addressed := (entered ancestor).site
  have issue : Step maximum (pending (start ancestor) beginCall)
      (pending (reached ancestor) (.nativeOccurrence addressed receiver call .materialized .emitted (emitted,[]))) := by
    apply ordinary
    refine Instruction.groundedPlain (env := env maximum) (policy := .ready) (casts := casts) (bounds := bounds)
      (site := site) (call := call) (receiver := .typed) (targetSpace := .named true) (before := start ancestor)
      (entered := entered ancestor) ?_ rfl (served maximum ancestor) (by cbv)
    simp [Receiver.mayInvoke,call,invocation,Value.erase,IsErrorRel]
  have read : HERawGroundedInvocation.readValue .materialized [] emitted = emitted := by cbv
  have materialized : Step maximum (pending (reached ancestor)
      (.nativeOccurrence addressed receiver call .materialized .emitted (emitted,[])))
      (pending (reached ancestor) (.produced addressed receiver demand .emitted emitted [])) := by
    apply ordinary
    have offered := Instruction.nativeOccurrence (env := env maximum) (policy := .ready) (casts := casts) (bounds := bounds)
      (site := addressed) (receiver := receiver) (call := call) (mode := .materialized)
      (provenance := .emitted) (reply := (emitted,[])) (before := reached ancestor)
    simpa only [read,demand] using offered
  have receives : Step maximum (pending (reached ancestor) (.produced addressed receiver demand .emitted emitted []))
      (pending (reached ancestor) (.functionValue addressed demand cursor emitted [])) :=
    ordinary (Instruction.emittedValue (by simp [emitted,Value.erase,functionHead]))
  have forwards := range_receives_at_suffix (env := env maximum) (policy := .ready) (casts := casts)
    (bounds := bounds) (site := addressed) (demand := demand) (cursor := cursor)
    (saved := saved.saved) (address := 0) (before := reached ancestor)
    [] [] rfl rfl (range_cursor_is_reached ancestor)
    (resume_range_exact.mpr ⟨resumed,layout,by cbv,rfl,prepare_checked_range (by cbv)⟩)
  exact (((Relation.ReflTransGen.single issue).tail materialized).tail receives).trans forwards

protected theorem empty_exit (visible : String → Bool) (value : Value) :
    RawBindingScopeExit.Exits [] visible ⟨[],[]⟩ value value [] := by
  have complete : RawBindingScopeExit.complete [] visible ⟨[],[]⟩ := by
    simp [RawBindingScopeExit.complete,RawBindingScopeExit.names]
  refine .returnToParent complete ?_ (.nil []) .nil
  exact (RawBindingScopeExit.exposes_iff ..).mpr (by
    simp [RawBindingScopeExit.expose,RawBindingScopeExit.departing,RawBindingScopeExit.names,Value.substitute_identity])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (empty_exit)

private theorem leaves_range (maximum : Nat) (ancestor : Option Nat) (answer : Value)
    (fixed : (armed ancestor).1.readback.all (HERawRangeContinuation.ReturnAction.fixes? answer []) = true) :
    HELiveRawRangeDepthControls.Path maximum (pending (rangeWorld ancestor) (readbackTask ancestor answer)) (published ancestor answer) := by
  have read : HELiveRawRangeDepthControls.Path maximum (pending (rangeWorld ancestor) (readbackTask ancestor answer))
      (pending (rangeWorld ancestor) (.returnValue (entered none).site answer [])) :=
    fixed_range_readback_at_suffix [] [] fixed
  exact read.tail (SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary
    (Instruction.returnValue (visible := []) (schedule := ⟨[],[]⟩) rfl (empty_exit [].contains answer))))

theorem the_configured_limit_checks_the_expanded_range_on_transform :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit (machine 9))) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending (start (some 4)) beginCall)) ∧
      Represents last (ScheduledAlternatives.quiescent Unit (published (some 4) overflow)) ∧
      observePath (publication (ScheduledAlternatives.machine Unit (machine 9))) path = [.raw (overflow,[])] := by
  have guard : Step 9 (pending (rangeWorld (some 4)) (queued (some 4)))
      (pending (rangeWorld (some 4)) (readbackTask (some 4) overflow)) :=
    ordinary (Instruction.rangeGuard (by cbv))
  exact ScheduledAlternatives.source_run_fires Unit
    (((reaches_the_pending_range 9 (some 4)).tail guard).trans (leaves_range 9 (some 4) overflow (by cbv)))

theorem one_more_frame_of_headroom_returns_the_held_value :
    HELiveRawRangeDepthControls.Path 10 (pending (start (some 4)) beginCall) (published (some 4) emitted) := by
  have guard : Step 10 (pending (rangeWorld (some 4)) (queued (some 4)))
      (pending (rangeWorld (some 4)) (mettaTask (some 4))) := ordinary (Instruction.rangeGuard (by cbv))
  have accepts : Step 10 (pending (rangeWorld (some 4)) (mettaTask (some 4)))
      (pending (rangeWorld (some 4)) (readbackTask (some 4) emitted)) :=
    ordinary (Instruction.deliverAtomRange (by cbv))
  exact (((reaches_the_pending_range 10 (some 4)).tail guard).tail accepts).trans
    (leaves_range 10 (some 4) emitted (by cbv))

theorem the_evalc_depth_would_miss_the_overflow :
    HERawStackDepth.atInstruction 9 (some 6) true args.mettaInstruction = .enter ∧
    HERawStackDepth.atInstruction 9 (some 9) true args.mettaInstruction = .overflow := ⟨rfl,rfl⟩

theorem an_unknown_anchor_does_not_authorize_a_bounded_range
    {offers : List (Offer HELiveRawRangeDepthControls.Task Answer)} {after : State} :
    HELiveRawRangeDepthControls.Path 9 (pending (start none) beginCall) (pending (rangeWorld none) (queued none)) ∧
      (rangeWorld none).names.next = (reached none).names.next + 1 ∧
      ¬core 9 (queued none) (rangeWorld none) offers after := by
  refine ⟨reaches_the_pending_range 9 none,rfl,?_⟩
  intro fired
  obtain ⟨_,guard,_,_⟩ := range_guard_step_iff.mp fired
  change (armed none).1.afterGuard 9 (entered none).site demand [] = _ at guard
  have unavailable : (armed none).1.afterGuard 9 (entered none).site demand [] = none := by cbv
  rw [unavailable] at guard
  cases guard

protected def stopped : HERawRangeContinuation.Resumption :=
  {resumed with args := {args with received := .ofAtom Atom.notReducible}}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (stopped)
protected def stoppedLayout := stopped.layout saved.saved.scope saved.saved.scope
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (stoppedLayout)

theorem a_stopped_result_does_not_need_the_anchor :
    core 1 (.functionChild (entered none).site demand cursor (.ofAtom Atom.notReducible) [])
      (reached none) [.pending (.rangeReadback (entered none).site stoppedLayout.shortcutWord invocation [])] (reached none) := by
  exact .rangeDone rfl rfl (resume_range_exact.mpr ⟨stopped,stoppedLayout,by cbv,rfl,prepare_stopped_range (by cbv)⟩)

protected def authoredMetta : Value :=
  .expression .held [.symbol "metta",emitted,.ofAtom Atom.atomType,.grounded (payload true)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (authoredMetta)
protected def badMetta : Value := .expression .held [.symbol "metta"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (badMetta)
protected def authoredInner (instruction : Value) : Value :=
  .expression .active [.symbol "chain",instruction,.var "inner-result",.var "inner-result"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (authoredInner)
protected def authored (instruction : Value) : Value :=
  .expression .active [
    .symbol "chain",
    authoredInner instruction,
    .var "outer-result",
    .var "outer-result"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (authored)
protected def authoredCursor (instruction : Value) : HERawFunctionFrames.Cursor :=
  let outside : HERawFunctionFrames.Chain := ⟨"outer-result",.var "outer-result",
    HERawFunctionFrames.shared (authoredInner instruction) (.var "outer-result"),.active⟩
  let inside : HERawFunctionFrames.Chain := ⟨"inner-result",.var "inner-result",
    outside.scope ++ HERawFunctionFrames.shared instruction (.var "inner-result"),.active⟩
  ⟨instruction,[],[inside,outside],.root⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (authoredCursor)
protected def authoredDemand (instruction : Value) := ReturnDemand.atRoot (authored instruction)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (authoredDemand)
private def authoredActivation (instruction : Value) : BodyActivation :=
  ⟨.pending instruction,authoredDemand instruction,authoredCursor instruction,[]⟩
protected def authoredTask (instruction : Value) : HELiveRawRangeDepthControls.Task :=
  .functionBody site (authoredDemand instruction) (authoredCursor instruction) []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (authoredTask)
protected def authoredFault (instruction : Value) : HELiveRawRangeDepthControls.Task :=
  .functionValue site (authoredDemand instruction) (authoredCursor instruction) (HERawStackDepth.diagnostic instruction) []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (authoredFault)

private theorem authored_opens (maximum : Nat) (instruction : Value) (metta : HERawStackDepth.mettaHead instruction = true) :
    installRoot ((env maximum).diagnostics.display ()) (authored instruction) = some (authoredActivation instruction) := by
  have leaf : HERawFunctionFrames.opening instruction = .primitive := by
    obtain ⟨_,_,rfl⟩ := (HERawStackDepth.metta_head_exact instruction).mp metta
    rfl
  have opened :
      HERawFunctionFrames.plan .throughFunctions [] (authored instruction) [] =
        ⟨.pending instruction,HERawFunctionFrames.asChainFrames (authoredCursor instruction).chains⟩ := by
    apply HERawFunctionFrames.Installs.exact
    exact .descendChain rfl (.descendChain rfl (.pending leaf))
  unfold installRoot
  rw [opened]
  rfl

theorem a_root_with_two_saved_chains_reaches_depth_three :
    pendingBodyDepth none (authoredCursor authoredMetta) [] = some 3 ∧
    pendingBodyDepth (some 100) (authoredCursor authoredMetta) [] = some 3 := by
  have installed := authored_opens 3 authoredMetta rfl
  have count (external : Option Nat) : pendingBodyDepth external (authoredCursor authoredMetta) [] = some 3 := by
    have exactDepth := authored_depth_is_installed_depth installed external
    exact exactDepth.trans (by cbv)
  exact ⟨count none,count (some 100)⟩

theorem an_authored_minimal_metta_checks_saved_frames_before_entry :
    HELiveRawRangeDepthControls.Path 3 (pending (start none) (.start site (authored authoredMetta)))
      (pending (start none) (authoredFault authoredMetta)) ∧
    Step 4 (pending (start none) (authoredTask authoredMetta))
      (pending (start none) (mettaChild site (authoredDemand authoredMetta)
        (.minimal (authoredDemand authoredMetta) (authoredCursor authoredMetta) []) authoredMetta emitted Atom.atomType true [])) := by
  have starts : Step 3 (pending (start none) (.start site (authored authoredMetta)))
      (pending (start none) (authoredTask authoredMetta)) :=
    ordinary (Instruction.start (activation := authoredActivation authoredMetta) (authored_opens 3 authoredMetta rfl))
  have exceeds : Step 3 (pending (start none) (authoredTask authoredMetta))
      (pending (start none) (authoredFault authoredMetta)) :=
    ordinary (Instruction.functionOverflow (by cbv))
  have identifies : HERawInvocationSyntax.Identifies payload (payload true) true := by
    refine ⟨rfl,?_⟩
    intro other same
    cases other with
    | false => exact ((by decide : payload false ≠ payload true) same).elim
    | true => rfl
  have valid : HERawInvocationSyntax.TypedMetta payload authoredMetta emitted Atom.atomType true := by
    simpa only [authoredMetta,Value.erase_ofAtom] using
      HERawInvocationSyntax.TypedMetta.named (status := .held) (operand := emitted)
        (expected := Value.ofAtom Atom.atomType) identifies
  exact ⟨(Relation.ReflTransGen.single starts).tail exceeds,ordinary (Instruction.functionMetta valid (by cbv))⟩

theorem overflow_precedes_the_malformed_metta_diagnostic {out : List (Offer HELiveRawRangeDepthControls.Task Answer)} {after : State} :
    core 3 (authoredTask badMetta) (start none) out after ↔
      after = start none ∧ out = [.pending (authoredFault badMetta)] := by
  have blocked : bodyDepthGuard (env 3).maxStackDepth ((start none).parentSourceDepth site.parent)
      (authoredCursor badMetta) [] ≠ .enter := by decide +kernel
  have exceeds : bodyDepthGuard (env 3).maxStackDepth ((start none).parentSourceDepth site.parent)
      (authoredCursor badMetta) [] = .overflow := by cbv
  change (core 3 (.functionBody site (authoredDemand badMetta) (authoredCursor badMetta) [] [])
      (start none) out after) ↔ after = start none ∧ out = [.pending (.functionValue site
        (authoredDemand badMetta) (authoredCursor badMetta) (HERawStackDepth.diagnostic (authoredCursor badMetta).atom) [] [])]
  simpa only [exceeds,true_and] using
    (blocked_body_step_iff (env := env 3) (policy := .ready) (casts := casts) (bounds := bounds)
      (site := site) (demand := authoredDemand badMetta) (cursor := authoredCursor badMetta)
      (frame := []) (parents := []) (before := start none) (reached := after) (offers := out) blocked)

protected def writtenOperator : Value := .expression .held
  [.var "operation",emitted,.ofAtom Atom.atomType,.grounded (payload true)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (writtenOperator)
protected def operationFrame : RawBindingScopeExit.Frame := [⟨["operation"],"operation",some (.symbol "metta")⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (operationFrame)
protected def materialCall : Call := ⟨writtenOperator,Atom.atomType,[],["operation"],operationFrame⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (materialCall)
protected def materializedMetta : Value := .expression .active
  [.symbol "metta",emitted,.ofAtom Atom.atomType,.grounded (payload true)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (materializedMetta)

private theorem materialization : materialCall.input = materializedMetta := by cbv
private theorem materialHead : HERawStackDepth.mettaHead materialCall.input = true := by rw [materialization]; rfl
private theorem no_host_materialized (maximum : Nat) :
    ¬Spec.Eval.Minimal.HostCall (env maximum).dispatch materializedMetta.erase := by
  rintro ⟨operator,_,shape,executable⟩
  have opened : materializedMetta.erase = .expression
      [.symbol "metta",emitted.erase,Atom.atomType,.grounded (payload true)] := by cbv
  rw [opened] at shape
  have head : Atom.symbol "metta" = operator := (List.cons.inj (Atom.expression.inj shape)).1
  change operator = .grounded hook at executable
  cases head.trans executable

protected def materialFault := HERawStackDepth.diagnostic materializedMetta
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (materialFault)
protected def materialStart := start (some 4)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (materialStart)
protected def materialEntry (maximum : Nat) := typedPrimitiveReplacement (env maximum) site false materialStart [] materialCall
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (materialEntry)
protected def materialWorld (maximum : Nat) := (materialEntry maximum).evalc.state
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (materialWorld)
protected def materialSite := (materialEntry 0).evalc.site
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (materialSite)
private def materialDemand := (materialEntry 0).activation.demand
protected def materialCursor := (materialEntry 0).activation.cursor
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (materialCursor)
private def materialBody : HELiveRawRangeDepthControls.Task := .functionBody materialSite materialDemand materialCursor operationFrame
private def materialOutput (value : Value) : HELiveRawRangeDepthControls.Task := .functionValue materialSite materialDemand materialCursor value operationFrame
protected def materialArgs (value : Value) : HERawRangeContinuation.Args :=
  ⟨materialCall.reduced,value,.ofAtom Atom.atomType,payload false⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (materialArgs)
protected def materialRange := prepareTypedRange (payload false) (env 0).rangeReturnToken materialStart.names [] materialCall
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (materialRange)
protected def materialSaved := materialRange.saved
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (materialSaved)
protected def materialResumption (value : Value) : HERawRangeContinuation.Resumption :=
  ⟨materialArgs value,materialRange.allocation.names.returned,(env 0).rangeReturnToken⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (materialResumption)
protected def materialLayout (value : Value) := (materialResumption value).layout materialSaved.scope materialSaved.scope
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (materialLayout)
protected def materialArmed (maximum : Nat) :=
  prepareRangeCheck materialSite (materialResumption emitted) (materialLayout emitted) operationFrame (materialWorld maximum)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (materialArmed)

private theorem installs_materialized (maximum : Nat) :
    enterEmbedded (env maximum) site .typed .current materialStart materialCall = some (materialEntry maximum) := by
  rw [enter_typed_primitive_exact _ _ _ _ _ (metta_opens_as_primitive materialHead)]
  rfl

private theorem enters_material_body (maximum : Nat) :
    Step maximum (pending materialStart (.invoke site materialCall)) (pending (materialWorld maximum) materialBody) := by
  apply ordinary
  refine Instruction.invokeEmbedded (receiver := .typed) (call := materialCall) ?_ ?_ (.metta materialHead)
    (installs_materialized maximum)
  · simp [Receiver.mayInvoke,materialCall,writtenOperator,Value.erase,IsErrorRel]
  · rw [materialization]
    exact no_host_materialized maximum

private theorem leaves_material_body (maximum : Nat) (value : Value) {next : HELiveRawRangeDepthControls.Task} {after : State}
    (launch : resumeRange (env maximum) materialSite materialDemand materialSaved 0 value operationFrame
      (materialWorld maximum) = some (next,after)) :
    HELiveRawRangeDepthControls.Path maximum (pending (materialWorld maximum) (materialOutput value)) (pending after next) := by
  have projection : materialCursor.Exits (materialWorld maximum).sharedScopes operationFrame ⟨["operation"],[]⟩
      value value operationFrame := by
    change RawBindingScopeExit.Exits operationFrame materialSaved.scope.contains ⟨["operation"],[]⟩
      value value operationFrame
    have nondeparting : ∀ name, RawBindingScopeExit.departing operationFrame materialSaved.scope.contains name = false := by
      intro name
      by_cases same : name = "operation"
      · subst name
        rfl
      · simp [RawBindingScopeExit.departing,RawBindingScopeExit.names,operationFrame,same]
    have complete : RawBindingScopeExit.complete operationFrame materialSaved.scope.contains ⟨["operation"],[]⟩ := by
      decide +kernel
    have exposes : RawBindingScopeExit.Exposes operationFrame materialSaved.scope.contains ["operation"] value value :=
      (RawBindingScopeExit.exposes_iff ..).mpr (by
        simp only [RawBindingScopeExit.expose,nondeparting,Bool.false_eq_true,ite_false,Value.substitute_identity])
    exact .returnToParent complete exposes (.nil _)
      (.cons ((RawBindingScopeExit.refreshes_iff ..).mpr (by cbv)) .nil)
  exact range_receives_at_suffix (env := env maximum) (saved := materialSaved) (address := 0) [] []
    rfl rfl projection launch

theorem materialized_typed_metta_overflows_at_the_evalc_frame :
    pendingBodyDepth ((materialWorld 6).parentSourceDepth materialSite.parent) materialCursor [] = some 6 ∧
    HELiveRawRangeDepthControls.Path 6 (pending materialStart (.invoke site materialCall))
      (pending (materialWorld 6) (.returnValue materialSite materialFault operationFrame)) := by
  have checks : Step 6 (pending (materialWorld 6) materialBody) (pending (materialWorld 6) (materialOutput materialFault)) := by
    apply ordinary
    have same : materialCursor.atom = materializedMetta := materialization
    change core 6 materialBody (materialWorld 6) [.pending (materialOutput (HERawStackDepth.diagnostic materializedMetta))]
      (materialWorld 6)
    rw [← same]
    exact .functionOverflow (by cbv)
  have ready : HELiveRawRangeDepthControls.Path 6 (pending (materialWorld 6) (materialOutput materialFault))
      (pending (materialWorld 6) (.rangeReadback materialSite (materialLayout materialFault).shortcutWord materialFault operationFrame)) :=
    leaves_material_body 6 materialFault (resume_range_exact.mpr
      ⟨materialResumption materialFault,materialLayout materialFault,by cbv,rfl,prepare_stopped_range (by cbv)⟩)
  have readback : HELiveRawRangeDepthControls.Path 6 (pending (materialWorld 6) (.rangeReadback materialSite
      (materialLayout materialFault).shortcutWord materialFault operationFrame))
      (pending (materialWorld 6) (.returnValue materialSite materialFault operationFrame)) :=
    fixed_range_readback_at_suffix [] [] (by cbv)
  exact ⟨(entered_typed_primitive_preserves_evalc_depth (metta_opens_as_primitive materialHead)
      (installs_materialized 6)).trans (by cbv),
    (((Relation.ReflTransGen.single (enters_material_body 6)).tail checks).trans ready).trans readback⟩

theorem a_materialized_metta_may_enter_while_its_generated_range_overflows :
    HELiveRawRangeDepthControls.Path 7 (pending materialStart (.invoke site materialCall))
      (pending (materialArmed 7).2 (.returnValue materialSite
        (HERawStackDepth.diagnostic (materialArgs emitted).mettaInstruction) operationFrame)) := by
  have identifies : HERawInvocationSyntax.Identifies payload (payload true) true := by
    refine ⟨rfl,?_⟩
    intro other same
    cases other with
    | false => exact ((by decide : payload false ≠ payload true) same).elim
    | true => rfl
  have valid : HERawInvocationSyntax.TypedMetta payload materializedMetta emitted Atom.atomType true := by
    simpa only [materializedMetta,Value.erase_ofAtom] using HERawInvocationSyntax.TypedMetta.named
      (status := .active) (operand := emitted) (expected := Value.ofAtom Atom.atomType) identifies
  have reached : HERawInvocationSyntax.TypedMetta (env 7).services.contextPayload materialCursor.atom emitted Atom.atomType true := by
    change HERawInvocationSyntax.TypedMetta payload materialCall.input emitted Atom.atomType true
    rwa [materialization]
  let child := mettaChild materialSite materialDemand (.minimal materialDemand materialCursor [])
    materialCall.input emitted Atom.atomType true operationFrame
  have ready : Step 7 (pending (materialWorld 7) materialBody) (pending (materialWorld 7) child) :=
    ordinary (Instruction.functionMetta reached (by cbv))
  have delivered : Step 7 (pending (materialWorld 7) child) (pending (materialWorld 7) (materialOutput emitted)) :=
    ordinary (Instruction.deliver (origin := .primitiveMetta) (HERawInvocationSyntax.metta_atom_demand ..))
  let result := HERawStackDepth.diagnostic (materialArgs emitted).mettaInstruction
  have checked : HELiveRawRangeDepthControls.Path 7 (pending (materialWorld 7) (materialOutput emitted))
      (pending (materialArmed 7).2 (.rangeCheck materialSite materialDemand (materialArmed 7).1 operationFrame)) :=
    leaves_material_body 7 emitted (resume_range_exact.mpr
      ⟨materialResumption emitted,materialLayout emitted,by cbv,rfl,prepare_checked_range (by cbv)⟩)
  have guard : Step 7 (pending (materialArmed 7).2 (.rangeCheck materialSite materialDemand (materialArmed 7).1 operationFrame))
      (pending (materialArmed 7).2 (.rangeReadback materialSite (materialArmed 7).1.readback result operationFrame)) :=
    ordinary (Instruction.rangeGuard (by dsimp only [result]; cbv))
  have readback : HELiveRawRangeDepthControls.Path 7 (pending (materialArmed 7).2 (.rangeReadback materialSite (materialArmed 7).1.readback result operationFrame))
      (pending (materialArmed 7).2 (.returnValue materialSite result operationFrame)) :=
    fixed_range_readback_at_suffix [] [] (by dsimp only [result]; cbv)
  exact (((((Relation.ReflTransGen.single (enters_material_body 7)).tail ready).tail delivered).trans checked).tail guard).trans readback

theorem minimal_eval_checks_the_replacement_at_its_original_depth :
    let evaluating := Value.expression .held [.symbol "eval",writtenOperator]
    let cursor := authoredCursor evaluating
    let demand := authoredDemand evaluating
    let replaces := primitiveReplacement cursor [] materializedMetta demand []
    HELiveRawRangeDepthControls.Path 3 (pending (start none) (.functionBody site demand cursor operationFrame))
      (pending (start none) (.functionValue site demand replaces.cursor materialFault operationFrame)) := by
  dsimp only
  let evaluating := Value.expression .held [.symbol "eval",writtenOperator]
  let old := authoredCursor evaluating
  let demand := authoredDemand evaluating
  let request := evalCall demand old writtenOperator operationFrame
  let receiver := Receiver.minimal demand old []
  let opened := primitiveReplacement old [] materializedMetta demand []
  have read : request.input = materializedMetta := materialization
  have mark : HERawStackDepth.mettaHead request.input = true := by rw [read]; rfl
  have invokes : Step 3 (pending (start none) (.functionBody site demand old operationFrame))
      (pending (start none) (.invoke site request receiver)) := ordinary (Instruction.functionInvoke .eval)
  have installs : Step 3 (pending (start none) (.invoke site request receiver))
      (pending (start none) (.functionBody site demand opened.cursor operationFrame)) := by
    apply ordinary
    refine Instruction.invokeEmbedded (receiver := receiver) (call := request)
      (entered := ⟨⟨site,receiver,start none,false⟩,opened⟩) trivial ?_ (.metta mark) ?_
    · rw [read]
      exact no_host_materialized 3
    · rw [enter_minimal_primitive_exact _ _ _ _ _ _ _ _ (metta_opens_as_primitive mark),read]
      rfl
  have count : pendingBodyDepth none opened.cursor [] = some 3 := by cbv
  have checks : Step 3 (pending (start none) (.functionBody site demand opened.cursor operationFrame))
      (pending (start none) (.functionValue site demand opened.cursor materialFault operationFrame)) := by
    apply ordinary
    apply Instruction.functionOverflow
    change HERawStackDepth.atInstruction 3 (pendingBodyDepth none opened.cursor []) true opened.cursor.atom = .overflow
    rw [count]
    rfl
  exact ((Relation.ReflTransGen.single invokes).tail installs).tail checks

#print axioms the_configured_limit_checks_the_expanded_range_on_transform
#print axioms one_more_frame_of_headroom_returns_the_held_value
#print axioms the_evalc_depth_would_miss_the_overflow
#print axioms an_unknown_anchor_does_not_authorize_a_bounded_range
#print axioms a_stopped_result_does_not_need_the_anchor
#print axioms a_root_with_two_saved_chains_reaches_depth_three
#print axioms an_authored_minimal_metta_checks_saved_frames_before_entry
#print axioms overflow_precedes_the_malformed_metta_diagnostic
#print axioms materialized_typed_metta_overflows_at_the_evalc_frame
#print axioms a_materialized_metta_may_enter_while_its_generated_range_overflows
#print axioms minimal_eval_checks_the_replacement_at_its_original_depth

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls
