import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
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
open HERawEquationEntry (Call capture finalCall)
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
private def initial : Session Space Nat := ⟨beforeSpace,⟨[],0⟩,fun _ => some scope,[]⟩
private def env : WorldEnvironment Unit Space where
  view world _ := world
  services := {
    contextPayload := fun _ => .int 0
    nativeCall := fun _ before name operation value _ alternatives after =>
      name = .symbol "effects" ∧ operation = .symbol "put" ∧ value = marker ∧
        alternatives = [errorReply] ∧ after = before.add value }
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup

private def snapshot (world : Space) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨world,[]⟩, fun _ => .ofList []⟩,0⟩
private def casts : CastReads Space := ⟨Spec.Type.Presentation.TypeSubst,HEImportedPullControls.source,⟨16,20⟩,
  fun world => (snapshot world).read⟩
private def bounds := 8
private def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType,Atom.atomType],
  [Atom.atomType], Atom.atomType, rfl⟩
private def typed : HERawTypedPreparation.Job := ⟨⟨[],scope,.active,receiver,[argument],Atom.undefinedType⟩,signature⟩
private def target : ReturnTo := .operand typed receiver [] ⟨argument,.ofAtom Atom.atomType⟩ []
private def site : Site Unit Nat := ⟨0,target,(),[],[],none⟩
private def tintClass : RawBindingScopeExit.Class := ⟨[key],key,some tint⟩
private def retained : RawBindingScopeExit.Frame := [tintClass]
private def caller : Bindings := Bindings.empty.assign key tint.erase
private def returned := target.deliver argument retained
private def call : Call := Call.assemble typed receiver [argument] retained
private def outputName := "query-result#0"
private def hitRecord := (Bindings.empty.assign outputName painted.erase).assign key tint.erase
private def hit : HERawEquationEntry.Match := ⟨0,painted.erase,hitRecord⟩
private def offered : RawBindingScopeExit.Frame := [⟨[outputName],outputName,some painted⟩,tintClass]
private def reached := (HERawEquationEntry.prepare call caller beforeSpace initial.names).2
private def working := {initial with names := reached}

private def subject : Atom := .expression [.symbol "paint",.symbol "red"]
private def query : Atom := .expression [.symbol "=", subject, .var outputName]
private def rawMatch := Bindings.empty.assign outputName painted.erase
private def oneRow (incoming : Bindings) := HERawEquationEntry.queryRows query outputName incoming [(declaration,0)]

private theorem input_read : call.input.erase = subject := by cbv

private theorem prepared_row : (HERawEquationEntry.prepare call caller beforeSpace initial.names).1 = oneRow caller := by
  rw [HERawEquationEntry.prepare,input_read]
  let entered := HERawEquationEntry.inputData call subject caller beforeSpace initial.names
  have shape : entered.query = query := by cbv
  have keyName : entered.output = outputName := by cbv
  have rows : entered.rows = [(declaration,0)] := by cbv
  change HERawEquationEntry.queryRows entered.query entered.output caller entered.rows = oneRow caller
  rw [shape,keyName,rows]
  rfl

private theorem match_word : evalMatch bounds (.atoms query declaration) = [rawMatch] := by cbv
private theorem match_covered : matchCovered bounds (.atoms query declaration) = true := by cbv
private theorem joined_word : evalMatch bounds (.merge rawMatch caller) = [hitRecord] := by cbv
private theorem joined_covered : matchCovered bounds (.merge rawMatch caller) = true := by cbv

private theorem raw_row_covered : MatchDepth.queryCovered bounds (oneRow caller) = true := by
  simp [oneRow, HERawEquationEntry.queryRows, MatchDepth.queryCovered, flatTraverse, run_map, run_bind,
    run, match_word, joined_word, match_covered, joined_covered]

private theorem row_result (position : Nat) : HERawEquationEntry.finish outputName position hitRecord =
    some ⟨position,painted.erase,hitRecord⟩ := by
  have value : HERawEquationEntry.resolveOutput hitRecord outputName = some painted.erase := by
    unfold HERawEquationEntry.resolveOutput
    rw [RawBindingReadout.resolve_unfold]
    cbv
  have noCycle : hitRecord.hasLoop = false := by cbv
  simp [HERawEquationEntry.finish,value,noCycle]

private theorem caller_presents : Presents caller retained := by
  have graph : RawBindingReadout.ofRecord caller = RawBindingScopeExit.graph retained := by cbv
  refine ⟨by decide +kernel, ?_, fun name => congrArg (List.lookup name) graph⟩
  intro group present
  rcases List.mem_singleton.mp present with rfl
  exact ⟨by decide +kernel, by decide +kernel⟩

private theorem body_presents : Presents hitRecord offered := by
  have graph : RawBindingReadout.ofRecord hitRecord = RawBindingScopeExit.graph offered := by cbv
  refine ⟨by decide +kernel, ?_, fun name => congrArg (List.lookup name) graph⟩
  intro group present
  simp only [offered,List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl <;> exact ⟨by decide +kernel,by decide +kernel⟩

theorem the_retained_argument_selects_the_equation :
    call.input.erase = .expression [.symbol "paint",.symbol "red"] ∧
    capture call caller beforeSpace initial.names bounds = some ([hit],reached) := by
  refine ⟨input_read, HERawEquationEntry.preparedCapture prepared_row raw_row_covered ?_⟩
  simp [oneRow, HERawEquationEntry.queryRows, flatTraverse, run_map, run_bind,
    run, match_word, joined_word, row_result, hit]

private def loop : Value := .expression .active [.symbol "F",.var "loop"]
private def cyclicCaller := caller.assign "loop" loop.erase
private def cyclicFrame : RawBindingScopeExit.Frame := retained ++ [⟨["loop"],"loop",some loop⟩]
private def cyclicCall := {call with frame := cyclicFrame}
private def cyclicHit := hitRecord.assign "loop" loop.erase

private theorem cyclic_input : cyclicCall.input = call.input := by cbv
private theorem cyclic_plan : (HERawEquationEntry.prepare cyclicCall cyclicCaller beforeSpace initial.names).1 =
    oneRow cyclicCaller := by
  rw [HERawEquationEntry.prepare,cyclic_input,input_read]
  let entered := HERawEquationEntry.inputData cyclicCall subject cyclicCaller beforeSpace initial.names
  have shape : entered.query = query := by cbv
  have keyName : entered.output = outputName := by cbv
  have rows : entered.rows = [(declaration,0)] := by cbv
  change HERawEquationEntry.queryRows entered.query entered.output cyclicCaller entered.rows = oneRow cyclicCaller
  rw [shape,keyName,rows]
  rfl
private theorem cyclic_merge : evalMatch bounds (.merge rawMatch cyclicCaller) = [cyclicHit] := by cbv
private theorem cyclic_merge_covered : matchCovered bounds (.merge rawMatch cyclicCaller) = true := by cbv
private theorem cyclic_row_covered : MatchDepth.queryCovered bounds (oneRow cyclicCaller) = true := by
  simp [oneRow, HERawEquationEntry.queryRows, MatchDepth.queryCovered, flatTraverse, run_map, run_bind,
    run, match_word, cyclic_merge, match_covered, cyclic_merge_covered]
private theorem cyclic_row_result : HERawEquationEntry.finish outputName 0 cyclicHit = none := by
  have value : HERawEquationEntry.resolveOutput cyclicHit outputName = some painted.erase := by
    unfold HERawEquationEntry.resolveOutput
    rw [RawBindingReadout.resolve_unfold]
    cbv
  have cycle : cyclicHit.hasLoop = true := by cbv
  simp [HERawEquationEntry.finish,value,cycle]

private def cycleReached := (HERawEquationEntry.prepare cyclicCall cyclicCaller beforeSpace initial.names).2

private theorem cycle_filtered : capture cyclicCall cyclicCaller beforeSpace initial.names bounds = some ([],cycleReached) :=
  HERawEquationEntry.preparedCapture cyclic_plan cyclic_row_covered (by
    simp [oneRow, HERawEquationEntry.queryRows, flatTraverse, run_map, run_bind, run, match_word, cyclic_merge, cyclic_row_result])

theorem cyclic_binding_is_filtered_at_the_query_not_the_argument_read :
    cyclicCaller.hasLoop = true ∧ cyclicCall.input = call.input ∧
      (capture cyclicCall cyclicCaller beforeSpace initial.names bounds).map (fun r => r.1.length) = some 0 := by
  exact ⟨by cbv,cyclic_input,by simp [cycle_filtered]⟩

theorem coverage_is_not_optional_and_duplicate_definitions_remain :
    capture call caller beforeSpace initial.names 0 = none ∧
      (capture call caller (.ofList [declaration,declaration]) initial.names bounds).map
        (fun answer => answer.1.map HERawEquationEntry.Match.position) = some [0,1] := by
  constructor
  · have uncovered : matchCovered 0 (.atoms query declaration) = false := rfl
    simp [capture, prepared_row, oneRow, HERawEquationEntry.queryRows, MatchDepth.queryCovered, flatTraverse,
      run_map, run_bind, run, uncovered]
  · have prepared : (HERawEquationEntry.prepare call caller (.ofList [declaration,declaration]) initial.names).1 =
        HERawEquationEntry.queryRows query outputName caller [(declaration,0),(declaration,1)] := by
      rw [HERawEquationEntry.prepare,input_read]
      let entered := HERawEquationEntry.inputData call subject caller (.ofList [declaration,declaration]) initial.names
      have shape : entered.query = query := by cbv
      have keyName : entered.output = outputName := by cbv
      have rows : entered.rows = [(declaration,0),(declaration,1)] := by cbv
      change HERawEquationEntry.queryRows entered.query entered.output caller entered.rows = _
      rw [shape,keyName,rows]
    simp [capture, prepared, HERawEquationEntry.queryRows, MatchDepth.queryCovered, flatTraverse, run_map, run_bind,
      run, match_word, joined_word, match_covered, joined_covered, row_result]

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

private theorem query_ready : base (.invoke site call) initial [.pending (.equationResult site demand hit)] working := by
  refine Instruction.query (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
    (receiver := .typed) (targetSpace := .current) (decision := .bodies Atom.atomType [hit]) ?_ ?_ ?_ ?_
  · simp [Receiver.mayInvoke,call,Call.assemble,receiver,Value.erase,IsErrorRel]
  · rw [the_retained_argument_selects_the_equation.1]
    simp [NonGroundedCallRel, Spec.Eval.Minimal.HostCall, Spec.Eval.Minimal.embeddedInstruction, env]
  · rw [the_retained_argument_selects_the_equation.1]
    cbv
  · exact .opened caller_presents the_retained_argument_selects_the_equation.2

private theorem body_ready : base (.equationResult site demand hit) working
    [.pending (.produced site .typed demand .emitted painted offered)] working := by
  have raw := Instruction.equationResult (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
    (site := site) (demand := demand) (work := hit) (before := working) (merged := offered) (receiver := .typed) body_presents
  have value : Value.ofAtom hit.result = painted := by cbv
  rw [value] at raw
  exact raw

private theorem plain_ready : base (.produced site .typed demand .emitted painted offered) working
    [.pending (.returned site demand painted offered)] working :=
  Instruction.emittedValue (by simp [functionHead,painted,Value.erase])

private theorem body_projection : base (.returned site demand painted offered) working [.pending (.entry site demand painted retained)] working := by
  have step := Instruction.projectReturn (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
    (site := site) (demand := demand) (value := painted) (frame := offered) (before := working)
    (visible := scope) (schedule := ⟨[outputName,key],[⟨outputName,[key]⟩]⟩) (projected := painted) (kept := retained)
    rfl ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have queued : afterReturn site demand painted retained = [.pending (.entry site demand painted retained)] := by cbv
  rw [queued] at step
  exact step

private theorem body_delivery : base (.entry site demand painted retained) working [.finished success] working :=
  Instruction.deliver (Spec.Eval.Entry.atom_demand _ _ _)

private theorem painted_branch (older : List Child) (past : List Answer) :
    Path ⟨initial,older ++ [.ordinary returnTask],past⟩ ⟨working,older,past ++ [success]⟩ := by
  have first := next (task := returnTask) (after := initial)
    (Instruction.live (HELiveRawReturns.Instruction.scopeExit rfl operand_exit)) older past
  have second := next (task := resumeTask) (before := initial)
    (Instruction.resume rfl (by simp [returned,HERawTypedPreparation.ReturnTo.deliver,retained]) (by cbv)) older past
  have query := next query_ready older past
  have body := next body_ready older past
  have plain := next plain_ready older past
  have project := next body_projection older past
  have finish := next body_delivery older past
  simp only [List.map_cons,List.map_nil,List.filterMap_cons,List.filterMap_nil,ExpressionCollection.embedOffer,
    mapLive,Offer.work?,Offer.answer?,List.append_nil] at first second query body plain project finish
  exact ((((((Relation.ReflTransGen.single first).tail second).tail query).tail body).tail plain).tail project).tail finish

private def finishedWriter := {working with ambient := afterSpace}
private def hostResult : HELiveRawReturns.Work Unit Nat := .ordinary () (.returning [errorReply]) []
private def stop : HELiveRawReturns.Work Unit Nat := .ordinary () (.returning []) []

private theorem written : base writer working [.pending (.live hostResult)] finishedWriter := by
  refine Instruction.live (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
    (word := [.pending hostResult]) ?_
  apply HELiveRawReturns.Instruction.ordinaryMove
  apply RecursiveMachine.Contextual.WorldLocalStepWith.native
  simp [env,working,initial,afterSpace,Value.erase]

private theorem writing_branch (past : List Answer) :
    Path ⟨working,[.ordinary writer],past⟩ ⟨finishedWriter,[],past ++ [failure]⟩ := by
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

theorem success_alone_does_not_close_the_expression :
    ¬steps (.collect call.reduced.erase [.ordinary writer] [success]) working
      [.pending (.deliver success)] working := by
  intro premature
  obtain ⟨_,_,_,impossible⟩ := ExpressionCollection.unfinished_requires_child premature (List.cons_ne_nil _ _)
  cases impossible

theorem the_filtered_call_returns_with_its_raw_frame :
    Relation.ReflTransGen (SourceStep steps) ⟨initial,[.ordinary (.invoke (site.retaining ["loop"]) cyclicCall)],[]⟩
      ⟨{initial with names := cycleReached},[],[.raw (cyclicCall.reduced,cyclicFrame)]⟩ := by
  have graph : RawBindingReadout.ofRecord cyclicCaller = RawBindingScopeExit.graph cyclicFrame := by cbv
  have keeps : Presents cyclicCaller cyclicFrame := by
    refine ⟨by decide +kernel, ?_, fun name => congrArg (List.lookup name) graph⟩
    intro group present
    simp only [cyclicFrame,retained,List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl | rfl <;> exact ⟨by decide +kernel,by decide +kernel⟩
  have compared : HERawEquationEntry.Enter cyclicCall beforeSpace initial.names bounds
      (.unchanged (cyclicCall.reduced,cyclicFrame)) cycleReached := .opened keeps cycle_filtered
  have dispatch : base (.invoke (site.retaining ["loop"]) cyclicCall) initial
      [.pending (.returnValue (site.retaining ["loop"]) cyclicCall.reduced cyclicFrame)]
      {initial with names := cycleReached} := by
    refine Instruction.query (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
      (receiver := .typed) (targetSpace := .current)
      (decision := .unchanged (cyclicCall.reduced,cyclicFrame)) ?_ ?_ ?_ compared
    · simp [Receiver.mayInvoke,cyclicCall,call,Call.assemble,receiver,Value.erase,IsErrorRel]
    · rw [cyclic_input,input_read]
      simp [subject,NonGroundedCallRel,Spec.Eval.Minimal.HostCall,Spec.Eval.Minimal.embeddedInstruction,env]
    · rw [cyclic_input,input_read]
      cbv
  have exposed : RawBindingScopeExit.Exits cyclicFrame [key,"loop"].contains ⟨[key,"loop"],[]⟩
      cyclicCall.reduced cyclicCall.reduced cyclicFrame :=
    (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have leave := Instruction.returnValue (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := bounds)
    (site := site.retaining ["loop"]) (before := {initial with names := cycleReached}) rfl exposed
  exact (Relation.ReflTransGen.single (next dispatch [] [])).tail (next leave [] [])

#print axioms the_retained_argument_selects_the_equation
#print axioms cyclic_binding_is_filtered_at_the_query_not_the_argument_read
#print axioms coverage_is_not_optional_and_duplicate_definitions_remain
#print axioms the_shared_expression_keeps_success_and_the_later_write
#print axioms the_completed_expression_fires_with_its_raw_binding
#print axioms success_alone_does_not_close_the_expression
#print axioms the_filtered_call_returns_with_its_raw_frame

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodyControls
