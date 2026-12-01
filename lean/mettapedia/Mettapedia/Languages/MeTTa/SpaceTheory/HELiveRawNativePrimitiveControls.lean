import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawNativePrimitive

/-!
# Explicit native return frames on the shared scheduler

One native word offers a function, a variable occurrence, and a chain.
The chain runs first and extends the shared invocation's visible names.
The next occurrence can retain its binding. The function's missing
return names the saved invocation, with both original child marks.
-/

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawNativePrimitiveControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (SelectedTypePolicy)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open HERawTypedPreparation (CastReads)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawFunctionFrames (Cursor Chain Finish WrapperFrame)
open HERawNativePrimitive (Invocation Ready Result Emission)
open ScheduledAlternatives (EvalAgenda EvalWork Offer Source SourceStep)

private def hook : GroundedValue := .custom "Native" "shared-call"
private def label : Value := .expression .held [.symbol "producer"]
private def args : Value := .expression .held [.symbol "argument"]
private def call : Invocation := ⟨.held,label,hook,args⟩
private def terminal : Value := .expression .held [.symbol "no-explicit-return"]
private def function : Value := .expression .held [.symbol "function",terminal]
private def key := "newLocal"
private def sibling : Value := .var key
private def kept : Value := .expression .held
  [.symbol "function",.expression .held [.symbol "return",.symbol "not-executed"]]
private def siblingFrame : RawBindingScopeExit.Frame := [⟨[key],key,some kept⟩]
private def child : Value := .expression .held [.symbol "left",sibling]
private def template : Value := .expression .held [.symbol "pair",.var "result",sibling]
private def entry : Value := .expression .held [.symbol "chain",child,.var "result",template]
private def results : List Result := [(function,[]),(sibling,siblingFrame),(entry,[])]
private def emissions : List (Emission Nat) := results.map (fun result => ⟨1,result⟩)
private def filled := HERawFunctionFrames.fill "result" child template
private def diagnostic := HERawFunctionFrames.noReturn call.saved

private def env : Environment Unit Nat where
  view _ _ := Space.empty
  services := { contextPayload := fun _ => .custom "Space" "home"
                nativeCall := fun _ _ _ _ _ _ _ _ => False }
  dispatch := { executable := fun _ => False
                outcome := fun _ _ _ => False }
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
  diagnostics := { (HERawPrimitiveFaults.Access.structural (fun (_ : Unit) => .custom "Space" "home")) with
    kind := fun _ kind token => if kind = .nativeFunction ∧ token = hook then some true else none }
  callNative _ before token operand binding word after :=
    token = hook ∧ operand = args ∧ binding = [] ∧ word = emissions ∧ after = before + 1

private def typeSource : HEImportedPullApplicability.TypeSource TypeSubst where
  external := fun kind name => .grounded (.custom kind name)
  freshName := "subtype"
  comparisons := .structural (· == ·)
  probes := 2
  matcher := HEInferenceFamilies.Matcher.ofTotal [] (fun frame actual expected => if actual = expected then [frame] else []) TypeSubst.apply

private def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨Space.empty,[]⟩,fun _ => Space.empty⟩,1⟩
private def views : Unit → CastReads Nat := fun _ => ⟨TypeSubst,typeSource,⟨10,10⟩,fun _ => snapshot.read,none⟩
private def depth := 10
private def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
private def site : Site Unit Nat :=
  ⟨0,.head ⟨⟨[],[],.active,.symbol "authored",[],Atom.atomType⟩,signature⟩,(),[],[],none,none⟩

private abbrev State := Session Nat Nat
private abbrev Task := Work Unit Nat
private abbrev Job := ExpressionCollection.Job Task Atom Answer
private abbrev Conf := Source State Job Answer
private def start : State :=
  { ambient := 0, names := ⟨[],0⟩, parentScope := fun _ => none, sharedScopes := [["unrelated"]] }
private def issued : State := {start with ambient := 1, sharedScopes := [["unrelated"],[]]}
private def grown : State := {issued with sharedScopes := [["unrelated"],[key]]}
private def root : Cursor := ⟨call.atom,[],[],.root⟩
private def demand := ReturnDemand.atRoot call.atom
private def receiver : Receiver := .minimal demand root []
private def nativeFinish : Finish := .callResult call.saved 1
private def nativeParents : LocalParents := [(demand,root)]
private def chain : Chain := ⟨"result",template,[key],.held⟩
private def chainCursor : Cursor := ⟨child,[],[chain],nativeFinish⟩
private def nextCursor : Cursor := ⟨filled,[],[],nativeFinish⟩
private def siblingCursor : Cursor := ⟨sibling,[],[],nativeFinish⟩
private def functionCursor : Cursor := ⟨terminal,[],[],.functionResult .held⟩
private def saved : Cursor := ⟨(WrapperFrame.function .held []).savedAtom,[],[],nativeFinish⟩
private def functionDemand : ReturnDemand := {demand with savedParent := some (.fixed call.saved)}
private def functionParents : LocalParents := (demand,saved) :: nativeParents
private def functionWork : Task := .functionBody site functionDemand functionCursor [] functionParents
private def siblingWork : Task := .functionBody site demand siblingCursor siblingFrame nativeParents
private def chainWork : Task := .functionBody site demand chainCursor [] nativeParents
private def first : Answer := .raw (filled,[])
private def second : Answer := .raw (sibling,siblingFrame)
private def third : Answer := .raw (diagnostic,[])

private abbrev core := Instruction (Parent := Nat) env .ready views depth
private abbrev machine := machineInstruction (Parent := Nat) env .ready views depth
private abbrev Step := SourceStep machine
private abbrev Path := Relation.ReflTransGen Step

private def atWork (state : State) (waiting : List Job) (work : Task) (past : List Answer) : Conf :=
  ⟨state,waiting ++ [.ordinary work],past⟩

private theorem queued {before after : State} {work next : Task}
    (waiting : List Job) (past : List Answer) (event : core work before [.pending next] after) :
    Step (atWork before waiting work past) (atWork after waiting next past) :=
  SourceStep.pop (waiting := waiting) (past := past) (ExpressionCollection.Instruction.ordinary event)

private def unchanged : RawBindingScopeExit.Schedule := ⟨[],[]⟩
private theorem empty_exit (visible : String → Bool) (value : Value) :
    RawBindingScopeExit.Exits [] visible unchanged value value [] := by
  have covers : RawBindingScopeExit.complete [] visible unchanged := by
    simp [RawBindingScopeExit.complete,RawBindingScopeExit.names,unchanged]
  refine .returnToParent covers ?_ (.nil []) .nil
  exact (RawBindingScopeExit.exposes_iff ..).mpr (by
    simp [RawBindingScopeExit.expose,RawBindingScopeExit.departing,RawBindingScopeExit.names,Value.substitute_identity])

private theorem joins_root (cursor : Cursor) (value : Value) (frame : RawBindingScopeExit.Frame)
    (waiting : List Job) (past : List Answer) (handles : cursor.finish.hasHandler = true)
    (noChain : cursor.chains = []) (forwarding : demand.completeAt cursor.finish value = .returned value) :
    Path (atWork grown waiting (.functionChild site demand cursor value frame nativeParents) past)
      ⟨grown,waiting,past ++ [.raw (value,frame)]⟩ := by
  have forwardingStep := queued waiting past (Instruction.frameDoneInside
    (site := site) (frame := frame) (outer := demand) (saved := root) (parents := []) (before := grown)
    handles noChain forwarding)
  have rootReady : Step (atWork grown waiting (.functionValue site demand root value frame) past)
      (atWork grown waiting (.functionChild site demand root value frame) past) :=
    queued waiting past ((root_value_step_iff rfl).mpr ⟨rfl,rfl⟩)
  have publishes : Step (atWork grown waiting (.functionChild site demand root value frame) past)
      ⟨grown,waiting,past ++ [.raw (value,frame)]⟩ :=
    SourceStep.pop (waiting := waiting) (past := past)
      (ExpressionCollection.Instruction.ordinary (Instruction.operandDone rfl rfl))
  exact ((Relation.ReflTransGen.single forwardingStep).tail rootReady).tail publishes

private theorem available : Ready env.diagnostics start.ambient root.atom call := ⟨rfl,by cbv⟩

private theorem the_callback_installs_one_pending_word :
    Path (atWork start [] (.start site call.atom) [])
      (atWork issued [.ordinary functionWork,.ordinary siblingWork] chainWork []) := by
  have launch : Step (atWork start [] (.start site call.atom) [])
      (atWork start [] (.functionBody site demand root []) []) :=
    queued [] [] (Instruction.start (activation := ⟨.pending call.atom,demand,root,[]⟩) (by cbv))
  have prepared : nativePrimitiveOffers env.diagnostics.display start.sharedScopes.length
      site receiver demand call root.scope emissions = some [.pending functionWork,.pending siblingWork,.pending chainWork] := by cbv
  have reached : ({start with ambient := 1, sharedScopes := scopeAfterNative start.sharedScopes call root.scope emissions} : State) =
      issued := by cbv
  have production : core (.functionBody site demand root []) start
      [.pending functionWork,.pending siblingWork,.pending chainWork] issued := by
    rw [← reached]
    exact Instruction.functionNativePrimitive (word := emissions) (after := 1)
      available ⟨rfl,rfl,rfl,rfl,rfl⟩ prepared
  have offers : Step (atWork start [] (.functionBody site demand root []) [])
      (atWork issued [.ordinary functionWork,.ordinary siblingWork] chainWork []) :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary production)
  exact (Relation.ReflTransGen.single launch).tail offers

private theorem the_last_offer_adds_a_name_first :
    Path (atWork issued [.ordinary functionWork,.ordinary siblingWork] chainWork [])
      ⟨grown,[.ordinary functionWork,.ordinary siblingWork],[first]⟩ := by
  let waiting : List Job := [.ordinary functionWork,.ordinary siblingWork]
  have reads : Step (atWork issued waiting chainWork [])
      (atWork issued waiting (.functionChild site demand chainCursor child [] nativeParents) []) :=
    queued waiting [] (Instruction.bodyTerminal (schedule := unchanged) (body_depth_unbounded ..) (by cbv) (empty_exit [key].contains child))
  have fills : Step (atWork issued waiting (.functionChild site demand chainCursor child [] nativeParents) [])
      (atWork grown waiting (.functionBody site demand nextCursor [] nativeParents) []) :=
    queued waiting [] (Instruction.chainNext (chain := chain) (remaining := [])
      (activation := ⟨.pending filled,demand,nextCursor,nativeParents⟩) rfl (by cbv))
  have scopeExit : nextCursor.Exits grown.sharedScopes [] unchanged filled filled [] :=
    empty_exit [key].contains filled
  have reachesCall : Step (atWork grown waiting (.functionBody site demand nextCursor [] nativeParents) [])
      (atWork grown waiting (.functionChild site demand nextCursor filled [] nativeParents) []) :=
    queued waiting [] (Instruction.bodyTerminal (body_depth_unbounded ..) (by cbv) scopeExit)
  exact (((Relation.ReflTransGen.single reads).tail fills).tail reachesCall).trans
    (joins_root nextCursor filled [] waiting [] rfl rfl rfl)

private theorem the_sibling_keeps_the_live_binding :
    Path (atWork grown [.ordinary functionWork] siblingWork [first])
      ⟨grown,[.ordinary functionWork],[first,second]⟩ := by
  let waiting : List Job := [.ordinary functionWork]
  have scopeExit : siblingCursor.Exits grown.sharedScopes siblingFrame ⟨[key],[]⟩ sibling sibling siblingFrame :=
    (RawBindingScopeExit.exit_exact siblingFrame [key].contains ⟨[key],[]⟩ sibling sibling siblingFrame).mpr (by cbv)
  have returns : Step (atWork grown waiting siblingWork [first])
      (atWork grown waiting (.functionChild site demand siblingCursor sibling siblingFrame nativeParents) [first]) :=
    queued waiting [first] (Instruction.bodyTerminal (body_depth_unbounded ..) (by cbv) scopeExit)
  exact (Relation.ReflTransGen.single returns).trans
    (joins_root siblingCursor sibling siblingFrame waiting [first] rfl rfl rfl)

private theorem a_function_names_the_saved_invocation :
    Path (atWork grown [] functionWork [first,second]) ⟨grown,[],[first,second,third]⟩ := by
  have runsBody : Step (atWork grown [] functionWork [first,second])
      (atWork grown [] (.functionChild site functionDemand functionCursor terminal [] functionParents) [first,second]) :=
    queued [] [first,second] (Instruction.bodyTerminal (schedule := unchanged) (body_depth_unbounded ..) (by cbv) (empty_exit [].contains terminal))
  have namesParent : Step
      (atWork grown [] (.functionChild site functionDemand functionCursor terminal [] functionParents) [first,second])
      (atWork grown [] (.functionValue site demand saved diagnostic [] nativeParents) [first,second]) :=
    queued [] [first,second] (Instruction.frameDoneInside rfl rfl (by cbv))
  have scopeExit : saved.Exits grown.sharedScopes [] unchanged diagnostic diagnostic [] :=
    empty_exit [key].contains diagnostic
  have reachesCall : Step (atWork grown [] (.functionValue site demand saved diagnostic [] nativeParents) [first,second])
      (atWork grown [] (.functionChild site demand saved diagnostic [] nativeParents) [first,second]) :=
    queued [] [first,second] (Instruction.functionValue scopeExit)
  exact (((Relation.ReflTransGen.single runsBody).tail namesParent).tail reachesCall).trans
    (joins_root saved diagnostic [] [] [first,second] rfl rfl rfl)

theorem shared_native_invocation_fires_with_its_actual_returns :
    ∃ (firstFire lastFire : Fired (ScheduledAlternatives.machine Unit machine)) (path : Quiver.Path firstFire lastFire),
      Represents firstFire (ScheduledAlternatives.quiescent Unit (atWork start [] (.start site call.atom) [])) ∧
      Represents lastFire (ScheduledAlternatives.quiescent Unit ⟨grown,[],[first,second,third]⟩) ∧
      observePath (publication (ScheduledAlternatives.machine Unit machine)) path = [first,second,third] :=
  ScheduledAlternatives.source_run_fires Unit
    ((the_callback_installs_one_pending_word.trans the_last_offer_adds_a_name_first).trans
      (the_sibling_keeps_the_live_binding.trans a_function_names_the_saved_invocation))

theorem copying_the_entry_scope_loses_the_siblings_binding :
    (RawBindingScopeExit.exit siblingFrame [].contains ⟨[key],[⟨key,[]⟩]⟩ sibling).map Prod.snd = some [] ∧
      grown.sharedScopes[1]? = some [key] ∧ grown.sharedScopes[0]? = some ["unrelated"] := by cbv

theorem the_diagnostic_keeps_the_invocation_marks :
    diagnostic = .expression .active [.symbol "Error",.expression .active [label,args],.symbol "NoReturn"] ∧
      call.saved ≠ call.atom := by
  refine ⟨rfl,?_⟩
  intro same
  have mark := (Value.expression.inj same).1
  cases mark

theorem a_native_variable_is_installed_before_its_public_read :
    installNativePrimitiveResult (env.diagnostics.display 1) call [] 1 demand receiver sibling =
      some ⟨.pending sibling,demand,siblingCursor,nativeParents⟩ ∧
    startsFunction (RawBindingReadout.materialize (RawBindingScopeExit.graph siblingFrame) sibling) = true := by
  exact ⟨by cbv,by cbv⟩

private def bad : Value := .expression .held [.symbol "function",.symbol "not-a-body"]
private def badCursor : Cursor := ⟨bad,[],[],nativeFinish⟩
private def displays : Nat → String
  | 0 => "earlier"
  | _ => "later"
private def badWork (world : Nat) : Task :=
  .functionValue site demand badCursor (HERawFunctionFrames.WrapperKind.function.diagnostic bad (displays world))
    [] nativeParents
private def badEmissions : List (Emission Nat) := [⟨0,(bad,[])⟩,⟨1,(bad,[])⟩]

theorem each_emission_is_installed_in_its_own_reached_world :
    nativePrimitiveOffers (fun world _ => some (displays world)) 1 site receiver demand call [] badEmissions =
      some [.pending (badWork 0),.pending (badWork 1)] ∧
    nativePrimitiveOffers (fun _ _ => some (displays 1)) 1 site receiver demand call [] badEmissions =
      some [.pending (badWork 1),.pending (badWork 1)] ∧ badWork 0 ≠ badWork 1 := by
  refine ⟨by cbv,by cbv,?_⟩
  intro same
  have unequal : ∀ earlier later : Value,
      earlier = HERawFunctionFrames.WrapperKind.function.diagnostic bad "earlier" →
      later = HERawFunctionFrames.WrapperKind.function.diagnostic bad "later" → earlier ≠ later := by
    rintro _ _ rfl rfl equal
    have erased := congrArg Value.erase equal
    simp [HERawFunctionFrames.WrapperKind.diagnostic,HERawFunctionFrames.WrapperKind.expected,Value.erase] at erased
  exact unequal _ _ rfl rfl (Work.functionValue.inj same).2.2.2.1

private def emptyEnv : Environment Unit Nat :=
  {env with callNative := fun _ before token operand frame word after =>
    token = hook ∧ operand = args ∧ frame = [] ∧ word = [] ∧ after = before + 1}
private def emptyAfter : State := {start with ambient := 1}

theorem a_completed_empty_word_has_no_answer_and_keeps_its_effect :
    ExpressionCollection.CompletedCall (Instruction emptyEnv .ready views depth) expression (Opens .ready emptyEnv.dispatch)
      start (.start site call.atom) [] emptyAfter := by
  have enters : Instruction emptyEnv .ready views depth (.start site call.atom) start
      [.pending (.functionBody site demand root [])] start :=
    .start (activation := ⟨.pending call.atom,demand,root,[]⟩) (by cbv)
  have invokes : Instruction emptyEnv .ready views depth (.functionBody site demand root []) start [] emptyAfter :=
    .functionNativePrimitive (word := []) (after := 1) available ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl
  have finishes : ExpressionCollection.CompletedCall (Instruction emptyEnv .ready views depth)
      expression (Opens .ready emptyEnv.dispatch) start (.functionBody site demand root []) [] emptyAfter :=
    .direct invokes (.empty _)
  exact .direct enters (EvalAgenda.singleton_iff.mpr (ExpressionCollection.completed_call_iff.mp finishes))

theorem eval_can_enter_the_same_explicit_native_primitive :
    let expressionToRun := Value.expression .active [.symbol "eval",call.atom]
    ExpressionCollection.CompletedCall (Instruction emptyEnv .ready views depth) expression (Opens .ready emptyEnv.dispatch)
      start (.start site expressionToRun) [] emptyAfter := by
  let expressionToRun := Value.expression .active [.symbol "eval",call.atom]
  let nextDemand := ReturnDemand.atRoot expressionToRun
  let cursor : Cursor := ⟨expressionToRun,[],[],.root⟩
  let request := evalCall nextDemand cursor call.atom []
  let receiver := Receiver.minimal nextDemand cursor []
  have enters : Instruction emptyEnv .ready views depth (.start site expressionToRun) start
      [.pending (.functionBody site nextDemand cursor [])] start := by
    apply Instruction.start (activation := ⟨.pending expressionToRun,nextDemand,cursor,[]⟩)
    dsimp only [expressionToRun,nextDemand,cursor]
    cbv
  have evaluates : Instruction emptyEnv .ready views depth (.functionBody site nextDemand cursor []) start
      [.pending (.invoke site request receiver)] start :=
    .functionInvoke .eval
  have admitted : Ready emptyEnv.diagnostics start.ambient request.input call := available
  have noHost : ¬Spec.Eval.Minimal.HostCall emptyEnv.dispatch request.input.erase := by
    rintro ⟨_,_,_,impossible⟩
    exact impossible
  have invokes : Instruction emptyEnv .ready views depth (.invoke site request receiver) start [] emptyAfter :=
    (invoked_native_primitive_step_iff (env := emptyEnv) (receiver := receiver) admitted True.intro noHost).mpr
      ⟨[],[],1,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,.nil,rfl⟩
  let semantics := machineInstruction (Parent := Nat) emptyEnv .ready views depth
  have completedInvoke : EvalWork semantics start (.ordinary (.invoke site request receiver)) [] emptyAfter :=
    EvalWork.fire (ExpressionCollection.Instruction.ordinary invokes) (.empty _)
  have completedBody : EvalWork semantics start (.ordinary (.functionBody site nextDemand cursor [])) [] emptyAfter :=
    EvalWork.fire (ExpressionCollection.Instruction.ordinary evaluates) (EvalAgenda.singleton_iff.mpr completedInvoke)
  exact .direct enters (EvalAgenda.singleton_iff.mpr completedBody)

private def unavailableEnv : Environment Unit Nat := {env with callNative := fun _ _ _ _ _ _ _ => False}

theorem an_unavailable_native_callback_does_not_complete_empty {offers : List (Offer Task Answer)} {reached : State} :
    ¬Instruction unavailableEnv .ready views depth (.functionBody site demand root []) start offers reached := by
  intro entered
  obtain ⟨_,_,impossible,_,_⟩ := (native_primitive_step_iff (env := unavailableEnv) available).mp entered
  exact impossible

#print axioms shared_native_invocation_fires_with_its_actual_returns
#print axioms copying_the_entry_scope_loses_the_siblings_binding
#print axioms the_diagnostic_keeps_the_invocation_marks
#print axioms a_native_variable_is_installed_before_its_public_read
#print axioms each_emission_is_installed_in_its_own_reached_world
#print axioms a_completed_empty_word_has_no_answer_and_keeps_its_effect
#print axioms eval_can_enter_the_same_explicit_native_primitive
#print axioms an_unavailable_native_callback_does_not_complete_empty

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawNativePrimitiveControls
