import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEmbedded

/-!
# A named evalc enters a binding-read wrapper

A native invocation first offers a dormant evalc and a chain. The chain
executes first, extending their shared invocation scope. The evalc then
reads its operand from its own frame and installs the resulting function
with the reached scope. Its named lookup context does not become the
current context of the embedded function.
-/

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 3000000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEmbeddedControls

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
open HERawFunctionFrames (Cursor Finish Chain WrapperFrame WrapperInput)
open HERawNativePrimitive (Invocation Emission)
open ScheduledAlternatives (Offer Source SourceStep)

private def payload : Bool → GroundedValue
  | false => .custom "Space" "current"
  | true => .custom "Space" "named"
private def hook : GroundedValue := .custom "Native" "wrapper"
private def invocation : Invocation := ⟨.active,.symbol "producer",hook,.symbol "request"⟩
private def key := "wrapped"
private def localRead : Value := .expression .active [.symbol "context-space"]
private def current : Value := .grounded (payload false)
private def nextTemplate : Value := .expression .held [.symbol "return",.var "label"]
private def body : Value := .expression .held [.symbol "chain",localRead,.var "label",nextTemplate]
private def stored : Value := .expression .held [.symbol "function",body]
private def exposed : Value := .expression .active [.symbol "function",body]
private def binding : RawBindingScopeExit.Frame := [⟨[key],key,some stored⟩]
private def evalc : Value := .expression .held [.symbol "evalc",.var key,.grounded (payload true)]
private def seed : Value := .expression .held [.symbol "left",.var key]
private def growTemplate : Value := .expression .held [.symbol "pair",.var "v",.var key]
private def grow : Value := .expression .held [.symbol "chain",seed,.var "v",growTemplate]
private def expanded := HERawFunctionFrames.fill "v" seed growTemplate
private def emissions : List (Emission Nat) := [⟨1,(evalc,binding)⟩,⟨1,(grow,[])⟩]

private def env : Environment Bool Nat where
  view _ _ := Space.empty
  services := { contextPayload := payload
                nativeCall := fun _ _ _ _ _ _ _ _ => False }
  dispatch := { executable := fun _ => False
                outcome := fun _ _ _ => False }
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
  diagnostics := { (HERawPrimitiveFaults.Access.structural payload) with
    kind := fun _ kind token => if kind = .nativeFunction ∧ token = hook then some true else none }
  callNative label before token args frame word after :=
    label = false ∧ token = hook ∧ args = invocation.args ∧ frame = [] ∧ word = emissions ∧ after = before + 1

private def typeSource : HEImportedPullApplicability.TypeSource TypeSubst where
  external := fun kind name => .grounded (.custom kind name)
  freshName := "subtype"
  comparisons := .structural (· == ·)
  probes := 2
  matcher := HEInferenceFamilies.Matcher.ofTotal [] (fun frame actual expected => if actual = expected then [frame] else []) TypeSubst.apply

private def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨Space.empty,[]⟩,fun _ => Space.empty⟩,1⟩
private def views : Bool → CastReads Nat := fun _ => ⟨TypeSubst,typeSource,⟨10,10⟩,fun _ => snapshot.read,none⟩
private def depth := 10
private def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
private def site : Site Bool Nat :=
  ⟨0,.head ⟨⟨[],[],.active,.symbol "authored",[],Atom.atomType⟩,signature⟩,false,[],[],none,none⟩

private abbrev State := Session Nat Nat
private abbrev Task := Work Bool Nat
private abbrev Job := ExpressionCollection.Job Task Atom Answer
private abbrev Conf := Source State Job Answer
private def start : State := { ambient := 0, names := ⟨[],0⟩, parentScope := fun _ => none }
private def issued : State := {start with ambient := 1, sharedScopes := [[]]}
private def live : State := {issued with sharedScopes := [[key]]}
private def root : Cursor := ⟨invocation.atom,[],[],.root⟩
private def demand := ReturnDemand.atRoot invocation.atom
private def rootReceiver : Receiver := .minimal demand root []
private def finish : Finish := .callResult invocation.saved 0
private def nativeParents : LocalParents := [(demand,root)]
private def growChain : Chain := ⟨"v",growTemplate,[key],.held⟩
private def growCursor : Cursor := ⟨seed,[],[growChain],finish⟩
private def expandedCursor : Cursor := ⟨expanded,[],[],finish⟩
private def evalCursor : Cursor := ⟨evalc,[],[],finish⟩
private def reader : Task := .functionBody site demand evalCursor binding nativeParents
private def grower : Task := .functionBody site demand growCursor [] nativeParents
private def evalReceiver : Receiver := .minimal demand evalCursor nativeParents
private def request := evalCall demand evalCursor (.var key) binding
private def saved : Cursor := ⟨(WrapperFrame.function .active [key]).savedAtom,[key],[],finish⟩
private def innerDemand : ReturnDemand := {demand with savedParent := some (.fixed invocation.saved)}
private def innerParents : LocalParents := (demand,saved) :: nativeParents
private def returnChain : Chain := ⟨"label",nextTemplate,[key],.held⟩
private def inner : Cursor := ⟨localRead,[key],[returnChain],.functionResult .active⟩
private def returned := HERawFunctionFrames.fill "label" current nextTemplate
private def last : Cursor := ⟨returned,[key,key],[],.functionResult .active⟩
private def initialReport : Answer := .raw (expanded,[])
private def finalReport : Answer := .raw (current,binding)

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
private def retained : RawBindingScopeExit.Schedule := ⟨[key],[]⟩
private theorem empty_exit (visible : String → Bool) (value : Value) :
    RawBindingScopeExit.Exits [] visible unchanged value value [] := by
  have covers : RawBindingScopeExit.complete [] visible unchanged := by
    simp [RawBindingScopeExit.complete,RawBindingScopeExit.names,unchanged]
  refine .returnToParent covers ?_ (.nil []) .nil
  exact (RawBindingScopeExit.exposes_iff ..).mpr (by
    simp [RawBindingScopeExit.expose,RawBindingScopeExit.departing,RawBindingScopeExit.names,Value.substitute_identity])

private theorem joins_root (cursor : Cursor) (value : Value) (frame : RawBindingScopeExit.Frame)
    (waiting : List Job) (past : List Answer)
    (handler : cursor.finish.hasHandler = true) (noChain : cursor.chains = [])
    (returned : demand.completeAt cursor.finish value = .returned value) :
    Path (atWork live waiting (.functionChild site demand cursor value frame nativeParents) past)
      ⟨live,waiting,past ++ [.raw (value,frame)]⟩ := by
  have reaches : Step (atWork live waiting (.functionChild site demand cursor value frame nativeParents) past)
      (atWork live waiting (.functionValue site demand root value frame) past) :=
    queued waiting past (Instruction.frameDoneInside handler noChain returned)
  have ready : Step (atWork live waiting (.functionValue site demand root value frame) past)
      (atWork live waiting (.functionChild site demand root value frame) past) :=
    queued waiting past ((root_value_step_iff rfl).mpr ⟨rfl,rfl⟩)
  have emits : Step (atWork live waiting (.functionChild site demand root value frame) past)
      ⟨live,waiting,past ++ [.raw (value,frame)]⟩ :=
    SourceStep.pop (waiting := waiting) (past := past)
      (ExpressionCollection.Instruction.ordinary (Instruction.operandDone rfl rfl))
  exact ((Relation.ReflTransGen.single reaches).tail ready).tail emits

private theorem emits_the_two_siblings :
    Path (atWork start [] (.start site invocation.atom) []) (atWork issued [.ordinary reader] grower []) := by
  have opened : Step (atWork start [] (.start site invocation.atom) [])
      (atWork start [] (.functionBody site demand root []) []) :=
    queued [] [] (.start (activation := ⟨.pending invocation.atom,demand,root,[]⟩) (by cbv))
  have authorized : HERawNativePrimitive.Ready env.diagnostics start.ambient root.atom invocation := ⟨rfl,by cbv⟩
  have installation : nativePrimitiveOffers env.diagnostics.display start.sharedScopes.length
      site rootReceiver demand invocation root.scope emissions = some [.pending reader,.pending grower] := by cbv
  have state : ({start with
    ambient := 1
    sharedScopes := scopeAfterNative start.sharedScopes invocation root.scope emissions} : State) = issued := by cbv
  have nativeStep : core (.functionBody site demand root []) start [.pending reader,.pending grower] issued := by
    rw [← state]
    exact .functionNativePrimitive (word := emissions) (after := 1)
      authorized ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ installation
  have pending : Step (atWork start [] (.functionBody site demand root []) [])
      (atWork issued [.ordinary reader] grower []) :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary nativeStep)
  exact (Relation.ReflTransGen.single opened).tail pending

private theorem the_last_sibling_grows_the_scope :
    Path (atWork issued [.ordinary reader] grower []) (atWork live [] reader [initialReport]) := by
  let waiting : List Job := [.ordinary reader]
  have reads : Step (atWork issued waiting grower [])
      (atWork issued waiting (.functionChild site demand growCursor seed [] nativeParents) []) :=
    queued waiting [] (Instruction.bodyTerminal (schedule := unchanged) (body_depth_unbounded ..) (by cbv) (empty_exit [key].contains seed))
  have grows : Step (atWork issued waiting (.functionChild site demand growCursor seed [] nativeParents) [])
      (atWork live waiting (.functionBody site demand expandedCursor [] nativeParents) []) :=
    queued waiting [] (Instruction.chainNext (chain := growChain) (remaining := [])
      (activation := ⟨.pending expanded,demand,expandedCursor,nativeParents⟩) rfl (by cbv))
  have facesCall : Step (atWork live waiting (.functionBody site demand expandedCursor [] nativeParents) [])
      (atWork live waiting (.functionChild site demand expandedCursor expanded [] nativeParents) []) :=
    queued waiting [] (Instruction.bodyTerminal (schedule := unchanged) (body_depth_unbounded ..) (by cbv) (empty_exit [key].contains expanded))
  exact (((Relation.ReflTransGen.single reads).tail grows).tail facesCall).trans
    (joins_root expandedCursor expanded [] waiting [] rfl rfl rfl)

private theorem addressed : HERawInvocationSyntax.Identifies payload (payload true) true := by
  refine ⟨rfl,?_⟩
  intro other same
  cases other with
  | false => exact ((by decide : payload false ≠ payload true) same).elim
  | true => rfl

private theorem readsWrapper : request.input = exposed := by cbv
private theorem selectsWrapper : WrapperInput request.input := by rw [readsWrapper]; exact .function
private theorem notGrounded : ¬Spec.Eval.Minimal.HostCall env.dispatch request.input.erase := by
  rintro ⟨_,_,_,impossible⟩
  exact impossible

private theorem enters_the_exposed_wrapper :
    Path (atWork live [] reader [initialReport])
      (atWork live [] (.functionBody site innerDemand inner binding innerParents) [initialReport]) := by
  have invokes : Step (atWork live [] reader [initialReport])
      (atWork live [] (.invoke site request evalReceiver (.named true)) [initialReport]) :=
    queued [] [initialReport] (Instruction.functionInvoke (.evalc addressed))
  have prepared : reinstallEmbedded (env.diagnostics.display live.ambient) live.sharedScopes
      evalCursor request.input demand nativeParents = some ⟨.pending localRead,innerDemand,inner,innerParents⟩ := by cbv
  have installed : Step (atWork live [] (.invoke site request evalReceiver (.named true)) [initialReport])
      (atWork live [] (.functionBody site innerDemand inner binding innerParents) [initialReport]) :=
    queued [] [initialReport] (Instruction.invokeEmbedded (receiver := evalReceiver) (call := request)
      trivial notGrounded (.wrapper selectsWrapper)
      (enter_minimal_embedded_iff.mpr ⟨_,prepared,rfl⟩))
  exact (Relation.ReflTransGen.single invokes).tail installed

private theorem installed_wrapper_returns_the_current_context :
    Path (atWork live [] (.functionBody site innerDemand inner binding innerParents) [initialReport])
      ⟨live,[],[initialReport,finalReport]⟩ := by
  let past := [initialReport]
  have localStep : Step (atWork live [] (.functionBody site innerDemand inner binding innerParents) past)
      (atWork live [] (.functionValue site innerDemand inner current binding innerParents) past) :=
    queued [] past (Instruction.functionLocal .contextSpace)
  have exitScope : inner.Exits live.sharedScopes binding retained current current binding :=
    (RawBindingScopeExit.exit_exact binding [key].contains retained current current binding).mpr (by cbv)
  have returnsContext : Step (atWork live [] (.functionValue site innerDemand inner current binding innerParents) past)
      (atWork live [] (.functionChild site innerDemand inner current binding innerParents) past) :=
    queued [] past (Instruction.functionValue exitScope)
  have finishesChain : Step (atWork live [] (.functionChild site innerDemand inner current binding innerParents) past)
      (atWork live [] (.functionBody site innerDemand last binding innerParents) past) :=
    queued [] past (Instruction.chainNext (chain := returnChain) (remaining := [])
      (activation := ⟨.pending returned,innerDemand,last,innerParents⟩) rfl (by cbv))
  have exitLast : last.Exits live.sharedScopes binding retained returned returned binding :=
    (RawBindingScopeExit.exit_exact binding [key,key].contains retained returned returned binding).mpr (by cbv)
  have leaves : Step (atWork live [] (.functionBody site innerDemand last binding innerParents) past)
      (atWork live [] (.functionChild site innerDemand last returned binding innerParents) past) :=
    queued [] past (Instruction.bodyTerminal (body_depth_unbounded ..) (by cbv) exitLast)
  have restoresCall : Step (atWork live [] (.functionChild site innerDemand last returned binding innerParents) past)
      (atWork live [] (.functionValue site demand saved current binding nativeParents) past) :=
    queued [] past (Instruction.frameDoneInside rfl rfl (by cbv))
  have exitCall : saved.Exits live.sharedScopes binding retained current current binding := exitScope
  have forward : Step (atWork live [] (.functionValue site demand saved current binding nativeParents) past)
      (atWork live [] (.functionChild site demand saved current binding nativeParents) past) :=
    queued [] past (Instruction.functionValue exitCall)
  exact ((((((Relation.ReflTransGen.single localStep).tail returnsContext).tail finishesChain).tail leaves).tail
    restoresCall).tail forward).trans (joins_root saved current binding [] past rfl rfl rfl)

theorem binding_read_wrapper_keeps_the_reached_scope_and_original_context :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit machine)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (atWork start [] (.start site invocation.atom) [])) ∧
      Represents last (ScheduledAlternatives.quiescent Unit ⟨live,[],[initialReport,finalReport]⟩) ∧
      observePath (publication (ScheduledAlternatives.machine Unit machine)) path =
        [initialReport,.raw (.grounded (payload false),binding)] ∧ payload false ≠ payload true := by
  obtain ⟨first,last,path,opens,closes,reports⟩ := ScheduledAlternatives.source_run_fires Unit
    ((emits_the_two_siblings.trans the_last_sibling_grows_the_scope).trans
      (enters_the_exposed_wrapper.trans installed_wrapper_returns_the_current_context))
  exact ⟨first,last,path,opens,closes,reports,by decide⟩

theorem a_missing_shared_parent_is_not_replaced_by_the_copied_scope
    {offers : List (Offer Task Answer)} {reached : State} :
    ¬ core (.invoke site request evalReceiver (.named true)) {live with sharedScopes := []} offers reached := by
  intro ran
  obtain ⟨outside,_,_,read,_,_,_,_⟩ := (invoked_wrapper_step_iff selectsWrapper notGrounded).mp ran
  change none = some outside at read
  cases read

#print axioms binding_read_wrapper_keeps_the_reached_scope_and_original_context
#print axioms a_missing_shared_parent_is_not_replaced_by_the_copied_scope

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEmbeddedControls
