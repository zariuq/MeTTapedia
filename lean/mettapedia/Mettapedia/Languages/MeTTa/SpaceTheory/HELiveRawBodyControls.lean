import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquation
import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEquationFixtures
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# A retained binding reaches an actual equation and a completed collector

The reduced call contains a variable that the preceding return retained.
Reading it at equation entry selects the stored rule. A sibling still
runs a native semantic operation and returns an error. The shared
expression publishes the successful raw occurrence, with its binding,
only after that sibling has finished.
-/

set_option autoImplicit false
set_option maxRecDepth 1800
set_option maxHeartbeats 1700000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodyControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Machines.OrderedProtocol.Completion (SuccessPriorityRel)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open ScheduledAlternatives (Offer Source SourceStep)
open ExpressionCollection (Job)
open Spec.Eval (SelectedTypePolicy NonGroundedCallRel IsErrorRel)
open Spec.Eval.Entry (Value Rel)
open Spec.Eval.Completed (Frame Policy WorldEnvironment scopedLookup)
open RecursiveTasks.Contextual (Continuation)
open HERawTypedPreparation (ReturnTo Presents CastReads)
open HERawEquationEntry (Call finalCall)
open HELiveRawReturns (Session Site)
open HELiveRawBodies

private def receiver : Value := .symbol "paint"
private def key : String := "tint"
private def argument : Value := .var key
private def tint : Value := .symbol "red"
private def painted : Value := .symbol "painted"
private def declaration : Atom := .expression [.symbol "=", .expression [receiver.erase,tint.erase], painted.erase]
private def beforeSpace : Space := .ofList [declaration]
private def marker : Atom := .symbol "older-branch-ran"
private def afterSpace : Space := beforeSpace.add marker
private def errorValue : Value := .ofAtom (mkError (.symbol "side") (.badType (.symbol "A") (.symbol "B")))
private def errorReply : Spec.Eval.Completed.Result := (errorValue,Frame.empty)
private def scope : List String := [key]
private def initial : Session Space Nat := { ambient := beforeSpace, names := ⟨[],0⟩, parentScope := fun _ => some scope }
private def env : Environment Unit Space where
  view world _ := world
  services := {
    contextPayload := fun _ => .int 0
    nativeCall := fun _ before name operation value _ alternatives after =>
      name = .symbol "effects" ∧ operation = .symbol "put" ∧ value = marker ∧
        alternatives = [errorReply] ∧ after = before.add value }
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations world _ := HELiveRawEquationFixtures.authored
    (if world.atoms.contains marker then [declaration,marker] else [declaration])
  classes := fun _ _ => RawBindingReconciliation.structural

private def snapshot (world : Space) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨world,[]⟩, fun _ => .ofList []⟩,0⟩
private def casts : CastReads Space := ⟨Spec.Type.Presentation.TypeSubst,HEImportedPullControls.source,⟨16,20⟩,
  fun world => (snapshot world).read,none⟩
private def bounds := 8
private def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType,Atom.atomType],
  [Atom.atomType], Atom.atomType, rfl⟩
private def typed : HERawTypedPreparation.Job := ⟨⟨[],scope,.active,receiver,[argument],Atom.undefinedType⟩,signature⟩
private def target : ReturnTo := .operand typed receiver [] ⟨argument,.ofAtom Atom.atomType⟩ []
private def site : Site Unit Nat := ⟨0,target,(),[],[],none,none⟩
private def tintClass : RawBindingScopeExit.Class := ⟨[key],key,some tint⟩
private def retained : RawBindingScopeExit.Frame := [tintClass]
private def caller : Bindings := Bindings.empty.assign key tint.erase
private def returned := target.deliver argument retained
private def call : Call := Call.assemble typed receiver [argument] retained
private def issued := enterTypedEvalc env site () initial scope call
private def range := prepareTypedRange (.int 0) env.rangeReturnToken initial.names scope call
private def cursor := range.cursor call (.int 0) initial.sharedScopes.length
private def outputName := (HERawSpaceQuery.queryTarget call issued.state.names).output
private def offered : RawBindingScopeExit.Frame := [⟨[outputName],outputName,some painted⟩,tintClass]
private def hit : HERawSpaceQuery.Hit := ⟨0,painted,offered⟩
private def querySupply (called : Call) (before : TypeReadSupply.Supply) :=
  let query := HERawSpaceQuery.queryTarget called before
  (IndexedSpaceQuery.beginQuery query.supply query.term).supply
private def reached := querySupply call issued.state.names
private def working := {issued.state with names := reached}

private def subject : Atom := .expression [.symbol "paint",.symbol "red"]
private theorem input_read : call.input.erase = subject := by cbv

private theorem caller_presents : Presents caller retained := by
  have graph : RawBindingReadout.ofRecord caller = RawBindingScopeExit.graph retained := by cbv
  refine ⟨by decide +kernel, ?_, fun name => congrArg (List.lookup name) graph⟩
  intro group present
  rcases List.mem_singleton.mp present with rfl
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem the_retained_argument_selects_the_equation :
    call.input.erase = .expression [.symbol "paint",.symbol "red"] ∧
      env.readEquation issued.state () bounds call = some (.bodies Atom.atomType hit [],reached) := by cbv

private def loop : Value := .expression .active [.symbol "F",.var "loop"]
private def cyclicFrame : RawBindingScopeExit.Frame := retained ++ [⟨["loop"],"loop",some loop⟩]
private def cyclicCall := {call with frame := cyclicFrame}
private def cycleSite := site.retaining ["loop"]
private def cycleEntered := enterTypedEvalc env cycleSite () initial (scope ++ ["loop"]) cyclicCall
private def cycleRange := prepareTypedRange (.int 0) env.rangeReturnToken initial.names (scope ++ ["loop"]) cyclicCall
private def cycleCursor := cycleRange.cursor cyclicCall (.int 0) initial.sharedScopes.length
private def cycleReached := querySupply cyclicCall cycleEntered.state.names
private def cycleWorld := {cycleEntered.state with names := cycleReached}

private theorem cyclic_input : cyclicCall.input = call.input := by cbv

private theorem cycle_filtered : env.readEquation cycleEntered.state () bounds cyclicCall =
    some (.unchanged (cyclicCall.reduced,cyclicFrame),cycleReached) := by cbv

theorem cyclic_binding_is_filtered_at_the_query_not_the_argument_read :
    RawBindingReconciliation.looping cyclicFrame = true ∧ cyclicCall.input = call.input ∧
      env.readEquation cycleEntered.state () bounds cyclicCall =
        some (.unchanged (cyclicCall.reduced,cyclicFrame),cycleReached) :=
  ⟨by cbv,cyclic_input,cycle_filtered⟩

theorem coverage_is_not_optional_and_duplicate_definitions_remain :
    env.readEquation initial () 0 call = none ∧
      (HERawSpaceQuery.dispatchFrom (HELiveRawEquationFixtures.authored [declaration,declaration])
        RawBindingReconciliation.structural bounds call initial.names).map (fun (decision,_) => match decision with
          | .unchanged _ => []
          | .bodies _ first rest => (first :: rest).map HERawSpaceQuery.Hit.position) = some [0,1] := by cbv

private abbrev State := Session Space Nat
private abbrev Task := Work Unit Nat
private abbrev Child := Job Task Atom Answer
private abbrev Conf := Source State Child Answer
private def base : ScheduledAlternatives.Instruction State Task Answer := Instruction env .ready (fun _ => casts) bounds
private def steps : ScheduledAlternatives.Instruction State Child Answer := machineInstruction env .ready (fun _ => casts) bounds
private abbrev Path := Relation.ReflTransGen (SourceStep steps)
private def success : Answer := .raw (painted,retained)
private def failure : Answer := .ordinary errorReply
private def returnTask : Task := .live (.returnToParent site (argument,caller))
private def resumeTask : Task := .live (.resumeParent site returned)
private def writer : Task := .live (.ordinary ()
  (.work (.minimal [] [] none (.expression .active [.symbol "call-native",.symbol "effects",.symbol "put",.ofAtom marker])
    Frame.empty)) [])

private theorem next {before after : State} {task : Task} {word : List (Offer Task Answer)}
    (ran : base task before word after) (older : List Child) (past : List Answer) :
    SourceStep steps ⟨before,older ++ [.ordinary task],past⟩
      ⟨after,older ++ (word.map ExpressionCollection.embedOffer).filterMap Offer.work?,
        past ++ (word.map (ExpressionCollection.embedOffer (Original := Atom))).filterMap Offer.answer?⟩ := by
  simpa only [ScheduledAlternatives.pushes_exact, steps, base] using
    (SourceStep.pop (waiting := older) (past := past)
      (ExpressionCollection.Instruction.ordinary (policy := expression) (opening := Opens .ready env.dispatch) ran))

private theorem operand_exit : target.ExitsAt scope (argument,caller) returned :=
  ⟨retained,⟨scope,[]⟩,argument,retained,caller_presents,(RawBindingScopeExit.exit_exact ..).mpr (by cbv),rfl⟩

private def demand := ReturnDemand.ofCall call Atom.atomType

private theorem query_ready : base (.invoke site call) initial
    [.pending (.equationResult issued.site demand hit issued.receiver)] working := by
  refine Instruction.queryPlain (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
    (receiver := .typed) (targetSpace := .current) (entered := issued)
    (decision := .bodies Atom.atomType hit []) ?_ ?_ ?_ rfl ?_ (by cbv)
  · simp [Receiver.mayInvoke,call,Call.assemble,receiver,Value.erase,IsErrorRel]
  · rw [the_retained_argument_selects_the_equation.1]
    simp [NonGroundedCallRel, Spec.Eval.Minimal.HostCall, Spec.Eval.Minimal.embeddedInstruction, env]
  · rw [the_retained_argument_selects_the_equation.1]
    cbv
  · exact the_retained_argument_selects_the_equation.2

private theorem body_ready : base (.equationResult issued.site demand hit issued.receiver) working
    [.pending (.produced issued.site issued.receiver demand .emitted painted offered)] working :=
  Instruction.equationResult

private theorem plain_ready : base (.produced issued.site issued.receiver demand .emitted painted offered) working
    [.pending (.functionValue issued.site demand cursor painted offered)] working :=
  Instruction.emittedValue (by simp [functionHead,painted,Value.erase])

private def rangeArgs : HERawRangeContinuation.Args := ⟨call.reduced,painted,.ofAtom Atom.atomType,.int 0⟩
private def resumption : HERawRangeContinuation.Resumption :=
  ⟨rangeArgs,range.allocation.names.returned,env.rangeReturnToken⟩
private def rangeLayout := resumption.layout range.saved.scope range.saved.scope
private def armed := prepareRangeCheck issued.site resumption rangeLayout retained working
private def rangeWorld := armed.2
private def rangeTask : Task := armed.1.enter issued.site demand retained
private def readbackTask : Task := .rangeReadback issued.site armed.1.readback painted retained
private def finalTask : Task := .returnValue issued.site painted retained

private theorem body_projection (older : List Child) (past : List Answer) :
    Path ⟨working,older ++ [.ordinary (.functionValue issued.site demand cursor painted offered)],past⟩
      ⟨rangeWorld,older ++ [.ordinary rangeTask],past⟩ := by
  have planned : Path ⟨working,older ++ [.ordinary (.functionValue issued.site demand cursor painted offered)],past⟩
      ⟨rangeWorld,older ++ [.ordinary (.rangeCheck issued.site demand armed.1 retained)],past⟩ := by
    have exits : cursor.Exits working.sharedScopes offered ⟨[outputName,key],[⟨outputName,[key]⟩]⟩
        painted painted retained :=
      (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
    apply range_receives_at_suffix (env := env) (policy := .ready) (casts := fun _ => casts)
      (bounds := bounds) (site := issued.site) (demand := demand) (cursor := cursor)
      (saved := range.saved) (address := initial.sharedScopes.length) older past rfl rfl exits
    exact resume_range_exact.mpr ⟨resumption,rangeLayout,by cbv,rfl,prepare_checked_range (by cbv)⟩
  apply planned.tail
  exact SourceStep.pop (waiting := older) (past := past) (ExpressionCollection.Instruction.ordinary
    (Instruction.rangeGuard (pending_range_unbounded ..)))

private theorem range_delivers : base rangeTask rangeWorld [.pending readbackTask] rangeWorld :=
  Instruction.deliverAtomRange (by cbv)

private theorem body_delivery : base finalTask rangeWorld [.finished success] rangeWorld :=
  Instruction.returnValue (visible := scope) rfl
    ((RawBindingScopeExit.exit_exact retained scope.contains ⟨[key],[]⟩ painted painted retained).mpr (by cbv))

private theorem painted_branch (older : List Child) (past : List Answer) :
    Path ⟨initial,older ++ [.ordinary returnTask],past⟩ ⟨rangeWorld,older,past ++ [success]⟩ := by
  have first := next (task := returnTask) (after := initial)
    (Instruction.live (HELiveRawReturns.Instruction.scopeExit rfl operand_exit)) older past
  have second := next (task := resumeTask) (before := initial)
    (Instruction.resume rfl (by simp [returned,HERawTypedPreparation.ReturnTo.deliver,retained]) (by cbv)) older past
  have query := next query_ready older past
  have body := next body_ready older past
  have plain := next plain_ready older past
  have project := body_projection older past
  have check := next range_delivers older past
  have readback : Path ⟨rangeWorld,older ++ [.ordinary readbackTask],past⟩
      ⟨rangeWorld,older ++ [.ordinary finalTask],past⟩ := fixed_range_readback_at_suffix older past (by cbv)
  have finish := next body_delivery older past
  simp only [List.map_cons,List.map_nil,List.filterMap_cons,List.filterMap_nil,ExpressionCollection.embedOffer,
    mapLive,Offer.work?,Offer.answer?,List.append_nil] at first second query body plain check finish
  exact (((((((Relation.ReflTransGen.single first).tail second).tail query).tail body).tail plain).trans project).tail check).trans readback |>.tail finish

private def finishedWriter := {rangeWorld with ambient := afterSpace}
private def hostResult : HELiveRawReturns.Work Unit Nat := .ordinary () (.returning [errorReply]) []
private def stop : HELiveRawReturns.Work Unit Nat := .ordinary () (.returning []) []

private theorem written : base writer rangeWorld [.pending (.live hostResult)] finishedWriter := by
  refine Instruction.live (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
    (word := [.pending hostResult]) ?_
  apply HELiveRawReturns.Instruction.ordinaryMove
  apply RecursiveMachine.Contextual.WorldLocalStepWith.native
  simp [env,rangeWorld,armed,prepareRangeCheck,working,issued,enterTypedEvalc,TypedRangeFrame.install,initial,afterSpace,Value.erase]

private theorem writing_branch (past : List Answer) :
    Path ⟨rangeWorld,[.ordinary writer],past⟩ ⟨finishedWriter,[],past ++ [failure]⟩ := by
  have write := next written [] past
  have report := next (task := .live hostResult) (before := finishedWriter)
    (Instruction.live (HELiveRawReturns.Instruction.ordinaryReport rfl)) [] past
  have done := next (task := .live stop) (before := finishedWriter)
    (Instruction.live HELiveRawReturns.Instruction.ordinaryDone) [] (past ++ [failure])
  simp only [List.map_cons,List.map_nil,List.filterMap_cons,List.filterMap_nil,ExpressionCollection.embedOffer,
    mapLive,Offer.work?,Offer.answer?,List.append_nil,List.nil_append] at write report done
  exact ((Relation.ReflTransGen.single write).tail report).tail done

private def children : Conf := ⟨initial,[.ordinary writer,.ordinary returnTask],[]⟩
private def entered : Conf := ExpressionCollection.enclose [] call.reduced.erase [] children
private def leaves : Conf := ⟨finishedWriter,[],[success]⟩

private theorem priority : SuccessPriorityRel expression.isError ([success,failure].filter expression.keep) [success] := by
  have retainedBoth : ([success,failure].filter expression.keep) = [success,failure] := by cbv
  have select : ([success,failure].filter fun reply => !expression.isError reply) = [success] := by cbv
  rw [retainedBoth, ← select]
  exact .successes ⟨success,List.mem_cons_self,by cbv⟩

theorem the_shared_expression_keeps_success_and_the_later_write : Path entered leaves := by
  have all := (painted_branch [.ordinary writer] []).trans (writing_branch [success])
  have closed := ExpressionCollection.completed_expression [] call.reduced.erase [] all priority
  have marked : expression.mark call.reduced.erase success = success := by cbv
  change Relation.ReflTransGen (SourceStep (ExpressionCollection.Instruction base expression (Opens .ready env.dispatch))) entered leaves
  simpa only [List.map_cons,List.map_nil,List.reverse_singleton,List.nil_append,List.singleton_append,
    marked,entered,children,leaves,base] using closed

theorem the_completed_expression_fires_with_its_raw_binding :
    ∃ (first last : Fired (ScheduledAlternatives.machine Continuation steps)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Continuation entered) ∧
      Represents last (ScheduledAlternatives.quiescent Continuation leaves) ∧
      observePath (publication (ScheduledAlternatives.machine Continuation steps)) path = [success] := by
  obtain ⟨first,last,path,started,finished,reported⟩ :=
    ScheduledAlternatives.source_run_fires Continuation the_shared_expression_keeps_success_and_the_later_write
  exact ⟨first,last,path,started,finished,reported⟩

theorem the_child_evaluation_records_the_suppressed_error_in_the_reached_world :
    ScheduledAlternatives.EvalAgenda steps initial [.ordinary returnTask,.ordinary writer]
      [success,failure] finishedWriter ∧
    ExpressionCollection.Closes steps expression call.reduced.erase (.selected none)
      finishedWriter [success,failure] [success] finishedWriter := by
  constructor
  · have raw := (painted_branch [.ordinary writer] []).trans (writing_branch [success])
    exact (ScheduledAlternatives.completed_source_run_iff steps initial finishedWriter _ _).mpr raw
  · have marked : expression.mark call.reduced.erase success = success := by cbv
    simpa only [List.map_cons,List.map_nil,List.reverse_singleton,marked] using
      (ExpressionCollection.Closes.publish (semantics := steps) (original := call.reduced.erase)
        (world := finishedWriter) priority)

theorem successful_completion_keeps_the_later_write :
    ScheduledAlternatives.EvalWork steps initial
      (.collect call.reduced.erase [.ordinary writer,.ordinary returnTask] []) [success] finishedWriter :=
  ExpressionCollection.complete_collection (ExpressionCollection.PrivateRun.of_plain_agenda
    (ExpressionCollection.Completion.selected_plain _ _)
    the_child_evaluation_records_the_suppressed_error_in_the_reached_world.1)
    the_child_evaluation_records_the_suppressed_error_in_the_reached_world.2

theorem success_alone_does_not_close_the_expression :
    ¬steps (.collect call.reduced.erase [.ordinary writer] [success]) rangeWorld
      [.pending (.deliver success)] rangeWorld := by
  intro premature
  obtain ⟨_,_,_,impossible⟩ := ExpressionCollection.unfinished_requires_child premature (List.cons_ne_nil _ _)
  cases impossible

theorem the_filtered_call_returns_with_its_raw_frame :
    Relation.ReflTransGen (SourceStep steps) ⟨initial,[.ordinary (.invoke cycleSite cyclicCall)],[]⟩
      ⟨cycleWorld,[],[.raw (cyclicCall.reduced,cyclicFrame)]⟩ := by
  let sentinel := Value.ofAtom Atom.notReducible
  let demand := ReturnDemand.ofCall cyclicCall Atom.atomType
  let args : HERawRangeContinuation.Args := ⟨cyclicCall.reduced,sentinel,.ofAtom Atom.atomType,.int 0⟩
  let resumed : HERawRangeContinuation.Resumption := ⟨args,cycleRange.allocation.names.returned,env.rangeReturnToken⟩
  let layout := resumed.layout cycleRange.saved.scope cycleRange.saved.scope
  have dispatch : base (.invoke cycleSite cyclicCall) initial
      [.pending (.functionValue cycleEntered.site demand cycleCursor sentinel cyclicFrame)] cycleWorld := by
    refine Instruction.queryPlain (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
      (receiver := .typed) (targetSpace := .current) (entered := cycleEntered)
      (decision := .unchanged (cyclicCall.reduced,cyclicFrame)) ?_ ?_ ?_ rfl cycle_filtered rfl
    · simp [Receiver.mayInvoke,cyclicCall,call,Call.assemble,receiver,Value.erase,IsErrorRel]
    · rw [cyclic_input,input_read]
      simp [subject,NonGroundedCallRel,Spec.Eval.Minimal.HostCall,Spec.Eval.Minimal.embeddedInstruction,env]
    · rw [cyclic_input,input_read]
      cbv
  have exposed : RawBindingScopeExit.Exits cyclicFrame [key,"loop"].contains ⟨[key,"loop"],[]⟩
      cyclicCall.reduced cyclicCall.reduced cyclicFrame :=
    (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have resumes := range_receives_at_suffix (env := env) (policy := .ready) (casts := fun _ => casts)
    (bounds := bounds) (site := cycleEntered.site) (demand := demand) (cursor := cycleCursor)
    (saved := cycleRange.saved) (address := initial.sharedScopes.length) (before := cycleWorld)
    (value := sentinel) (projected := sentinel) (frame := cyclicFrame) (kept := cyclicFrame)
    (schedule := ⟨[key,"loop"],[]⟩) [] [] rfl rfl
    ((RawBindingScopeExit.exit_exact ..).mpr (by dsimp only [sentinel]; cbv))
    (resume_range_exact.mpr ⟨resumed,layout,by dsimp only [resumed,layout,args,sentinel]; cbv,rfl,
      prepare_stopped_range (by dsimp only [resumed,args,sentinel]; cbv)⟩)
  have readback : Path ⟨cycleWorld,[.ordinary (.rangeReadback cycleEntered.site layout.shortcutWord cyclicCall.reduced cyclicFrame)],[]⟩
      ⟨cycleWorld,[.ordinary (.returnValue cycleEntered.site cyclicCall.reduced cyclicFrame)],[]⟩ :=
    fixed_range_readback_at_suffix [] [] (by dsimp only [layout,resumed,args,sentinel]; cbv)
  have leave := Instruction.returnValue (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
    (site := cycleEntered.site) (before := cycleWorld) rfl exposed
  exact (((Relation.ReflTransGen.single (next dispatch [] [])).trans resumes).trans readback).tail (next leave [] [])

#print axioms the_retained_argument_selects_the_equation
#print axioms cyclic_binding_is_filtered_at_the_query_not_the_argument_read
#print axioms coverage_is_not_optional_and_duplicate_definitions_remain
#print axioms the_shared_expression_keeps_success_and_the_later_write
#print axioms the_completed_expression_fires_with_its_raw_binding
#print axioms the_child_evaluation_records_the_suppressed_error_in_the_reached_world
#print axioms successful_completion_keeps_the_later_write
#print axioms success_alone_does_not_close_the_expression
#print axioms the_filtered_call_returns_with_its_raw_frame

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodyControls
