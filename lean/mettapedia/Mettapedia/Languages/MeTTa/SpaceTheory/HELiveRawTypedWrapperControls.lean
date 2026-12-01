import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedWrapper

/-!
# Typed wrapper results under HE's generated continuation

A reached binding exposes a function wrapper in a named space. Returning
a held expression inserts that very expression into the result slot. A
non-returning body instead names the waiting chain, and consequently its
diagnostic mentions the private result slot it would be assigned to.
-/

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 3000000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedWrapperControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (SelectedTypePolicy IsErrorRel)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open HERawTypedPreparation (CastReads)
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HELiveRawBodies
open HERawFunctionFrames (Cursor Chain WrapperFrame WrapperInput)
open HERawRangeContinuation (Allocation Args)
open ScheduledAlternatives (Offer Source SourceStep)

private def payload : Bool → GroundedValue
  | false => .custom "Space" "current"
  | true => .custom "Space" "named"

private def env : Environment Bool Unit where
  view _ _ := Space.empty
  services := {contextPayload := payload, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural

private def typeSource : HEImportedPullApplicability.TypeSource TypeSubst where
  external := fun kind name => .grounded (.custom kind name)
  freshName := "subtype"
  comparisons := .structural (· == ·)
  probes := 2
  matcher := HEInferenceFamilies.Matcher.ofTotal [] (fun frame actual expected => if actual = expected then [frame] else []) TypeSubst.apply

private def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨Space.empty,[]⟩,fun _ => Space.empty⟩,1⟩
private def views : Bool → CastReads Unit := fun _ => ⟨TypeSubst,typeSource,⟨10,10⟩,fun _ => snapshot.read,none⟩
private def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
private def site : Site Bool Nat :=
  ⟨0,.head ⟨⟨[],[],.active,.symbol "outer",[],Atom.atomType⟩,signature⟩,false,[],[],none,none⟩
private def remote := site.withTypeContext true

private abbrev State := Session Unit Nat
private abbrev Task := Work Bool Nat
private abbrev Job := ExpressionCollection.Job Task Atom Answer
private abbrev Conf := Source State Job Answer
private abbrev core := Instruction (Parent := Nat) env .ready views 10
private abbrev machine := machineInstruction (Parent := Nat) env .ready views 10
private abbrev Step := SourceStep machine
private abbrev Path := Relation.ReflTransGen Step

private def visible := ["operation","result#0"]
private def start : State :=
  { ambient := (), names := ⟨["ret#1"],0⟩, parentScope := fun _ => some visible }
private def binding : RawBindingScopeExit.Frame := [⟨["operation"],"operation",some (.symbol "function")⟩]
private def scopeSchedule : RawBindingScopeExit.Schedule := ⟨["operation"],[]⟩
private def call (body : Value) : Call :=
  ⟨.expression .active [.var "operation",body],Atom.atomType,[],[],binding⟩
private def allocation (body : Value) : Allocation :=
  HERawRangeContinuation.allocate start.names (HERawRangeContinuation.protectedNames visible (call body))
private def saved (body : Value) : Chain :=
  HERawRangeContinuation.chain (allocation body).names (call body) (payload true) env.rangeReturnToken
    (HERawRangeContinuation.enclosingNames visible (call body) (payload true))
private def reached (body : Value) : State :=
  {start with names := (allocation body).supply, sharedScopes := [(saved body).scope]}
private def demand (body : Value) := ReturnDemand.ofCall (call body) Atom.atomType
private def innerDemand (body : Value) : ReturnDemand :=
  {demand body with savedParent := some (.fixed (saved body).savedAtom)}
private def inner (body : Value) : Cursor := ⟨body,(saved body).scope,[],.functionResult .active⟩
private def outer (body : Value) : Cursor :=
  ⟨(WrapperFrame.function .active (saved body).scope).savedAtom,
    (saved body).scope,[],.rangeResult (saved body) 0⟩
private def parents (body : Value) : LocalParents := [(demand body,outer body)]
private def installation (body : Value) : TypedWrapperEntry :=
  ⟨allocation body,saved body,⟨.pending body,innerDemand body,inner body,parents body⟩⟩

private def wrapperResumption (body output : Value) : HERawRangeContinuation.Resumption :=
  ⟨⟨(call body).reduced,output,.ofAtom Atom.atomType,payload true⟩,(allocation body).names.returned,env.rangeReturnToken⟩
private def wrapperLayout (body output : Value) := (wrapperResumption body output).layout (saved body).scope (saved body).scope
private def ready (body output : Value) :=
  prepareRangeCheck remote (wrapperResumption body output) (wrapperLayout body output) binding (reached body)

private def pending (state : State) (task : Task) : Conf := ⟨state,[.ordinary task],[]⟩
private def published (body result : Value) : Conf := ⟨(ready body result).2,[],[.raw (result,binding)]⟩

private theorem queues {before after : State} {work next : Task}
    (event : core work before [.pending next] after) : Step (pending before work) (pending after next) :=
  SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary event)

private theorem retains (names : List String) (keep : names.contains "operation" = true) (value : Value) :
    RawBindingScopeExit.Exits binding names.contains scopeSchedule value value binding := by
  have inNames : "operation" ∈ names := by simpa using keep
  have complete : RawBindingScopeExit.complete binding names.contains scopeSchedule := by
    simp [RawBindingScopeExit.complete,RawBindingScopeExit.names,binding,scopeSchedule,inNames]
  have stable (name : String) : RawBindingScopeExit.departing binding names.contains name = false := by
    by_cases same : name = "operation"
    · subst name; simp [RawBindingScopeExit.departing,RawBindingScopeExit.names,binding,inNames]
    · simp [RawBindingScopeExit.departing,RawBindingScopeExit.names,binding,same]
  exact .returnToParent complete ((RawBindingScopeExit.exposes_iff ..).mpr (by
    simp only [RawBindingScopeExit.expose,stable,Bool.false_eq_true,ite_false,Value.substitute_identity]))
    (.nil binding) (.cons ((RawBindingScopeExit.refreshes_iff ..).mpr rfl) .nil)

private theorem saved_keeps_operation (body : Value) : (saved body).scope.contains "operation" = true := by
  simp [saved,HERawRangeContinuation.chain,HERawRangeContinuation.enclosingNames,visible]

private theorem exits_inner (body value : Value) :
    (inner body).Exits (reached body).sharedScopes binding scopeSchedule value value binding := by
  change RawBindingScopeExit.Exits binding (saved body).scope.contains scopeSchedule value value binding
  exact retains _ (saved_keeps_operation body) value

private theorem exits_outer (body value : Value) :
    (outer body).Exits (reached body).sharedScopes binding scopeSchedule value value binding := by
  change RawBindingScopeExit.Exits binding (saved body).scope.contains scopeSchedule value value binding
  exact retains _ (saved_keeps_operation body) value

private theorem reaches_range {body result : Value}
    (exposed : (call body).input = .expression .active [.symbol "function",body])
    (prepared : prepareTypedWrapper (env.diagnostics.display ()) (payload true) env.rangeReturnToken
      start.names 0 visible (call body) = some (installation body))
    (terminal : Spec.Eval.Minimal.embeddedInstruction body.erase = false)
    (complete : (innerDemand body).complete body = .returned result) :
    Path (pending start (.invoke site (call body) .typed (.named true)))
      (pending (reached body) (.functionChild remote (demand body) (outer body) result binding)) := by
  have wrapper : WrapperInput (call body).input := by rw [exposed]; exact .function
  have clean : ¬IsErrorRel (call body).reduced.erase := by
    simp only [call,Value.erase,List.map_cons,List.map_nil]
    intro error
    cases error
    rename_i _ same
    cases (List.cons.inj (Atom.expression.inj same)).1
  have nonnative : ¬Spec.Eval.Minimal.HostCall env.dispatch (call body).input.erase := by
    rintro ⟨_,_,_,impossible⟩
    exact impossible
  have enter : Step (pending start (.invoke site (call body) .typed (.named true)))
      (pending (reached body) (.functionBody remote (innerDemand body) (inner body) binding (parents body))) :=
    queues (Instruction.invokeEmbedded (site := site) (call := call body) (receiver := .typed)
      (before := start) (targetSpace := .named true)
      clean nonnative (.wrapper wrapper) (enter_typed_embedded_iff.mpr ⟨visible,_,rfl,prepared,rfl⟩))
  have first : Step (pending (reached body) (.functionBody remote (innerDemand body) (inner body) binding (parents body)))
      (pending (reached body) (.functionChild remote (innerDemand body) (inner body) body binding (parents body))) :=
    queues (Instruction.bodyTerminal (body_depth_unbounded ..) terminal (exits_inner body body))
  have next : Step (pending (reached body) (.functionChild remote (innerDemand body) (inner body) body binding (parents body)))
      (pending (reached body) (.functionValue remote (demand body) (outer body) result binding)) :=
    queues (Instruction.frameDoneInside rfl rfl complete)
  have last : Step (pending (reached body) (.functionValue remote (demand body) (outer body) result binding))
      (pending (reached body) (.functionChild remote (demand body) (outer body) result binding)) :=
    queues (Instruction.functionValue (exits_outer body result))
  exact (((Relation.ReflTransGen.single enter).tail first).tail next).tail last

private theorem publishes_atom_range {body child output : Value}
    (decode : HERawRangeContinuation.reachedReadback (saved body) (reached body).sharedScopes 0 child =
      some (wrapperResumption body output,wrapperLayout body output))
    (checks : (wrapperResumption body output).args.shortcut = none)
    (fixed : (ready body output).1.readback.all (HERawRangeContinuation.ReturnAction.fixes? output binding) = true) :
    Path (pending (reached body) (.functionChild remote (demand body) (outer body) child binding))
      (published body output) := by
  let armed := ready body output
  have enter : Step (pending (reached body) (.functionChild remote (demand body) (outer body) child binding))
      (pending armed.2 (.rangeCheck remote (demand body) armed.1 binding)) :=
    queues (Instruction.rangeDone rfl rfl (resume_range_exact.mpr
      ⟨wrapperResumption body output,wrapperLayout body output,decode,rfl,prepare_checked_range checks⟩))
  have guard : Step (pending armed.2 (.rangeCheck remote (demand body) armed.1 binding))
      (pending armed.2 (armed.1.enter remote (demand body) binding)) :=
    queues (Instruction.rangeGuard (pending_range_unbounded ..))
  have pass : Step (pending armed.2 (armed.1.enter remote (demand body) binding))
      (pending armed.2 (.rangeReadback remote armed.1.readback output binding)) :=
    queues (Instruction.deliverAtomRange (Value.erase_ofAtom Atom.atomType))
  have readback : Path (pending armed.2 (.rangeReadback remote armed.1.readback output binding))
      (pending armed.2 (.returnValue remote output binding)) := fixed_range_readback_at_suffix [] [] fixed
  have leave : Step (pending armed.2 (.returnValue remote output binding)) (published body output) :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary
      (Instruction.returnValue (visible := visible) rfl (retains visible rfl output)))
  exact ((((Relation.ReflTransGen.single enter).tail guard).tail pass).trans readback).tail leave

private def held : Value := .expression .held [.symbol "Item",.symbol "x"]
private def explicitReturn : Value := .expression .active [.symbol "return",held]
private def missingReturn : Value := .expression .held [.symbol "stopped"]
private def diagnostic := HERawFunctionFrames.noReturn (saved missingReturn).savedAtom
private def unbound : Value := .var (allocation missingReturn).names.result

theorem typed_wrapper_delivers_the_inserted_held_value :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit machine)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending start (.invoke site (call explicitReturn) .typed (.named true)))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit (published explicitReturn held)) ∧
      observePath (publication (ScheduledAlternatives.machine Unit machine)) path = [.raw (held,binding)] ∧
      held.status = .held ∧ remote.typeContext = true ∧ remote.label = false := by
  have toRange := reaches_range (body := explicitReturn) (result := held) (by cbv) (by cbv) (by cbv) (by cbv)
  have final := publishes_atom_range (body := explicitReturn) (child := held) (output := held) (by cbv) (by cbv) (by cbv)
  obtain ⟨first,last,path,opens,closes,reports⟩ := ScheduledAlternatives.source_run_fires Unit (toRange.trans final)
  exact ⟨first,last,path,opens,closes,reports,rfl,rfl,rfl⟩

theorem no_return_names_the_chain_and_leaves_its_cyclic_result_unbound :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit machine)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending start (.invoke site (call missingReturn) .typed (.named true)))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit (published missingReturn unbound)) ∧
      observePath (publication (ScheduledAlternatives.machine Unit machine)) path = [.raw (unbound,binding)] ∧
      (allocation missingReturn).names.result = "result#1" ∧
      (allocation missingReturn).names.returned = "ret#2" ∧
      HERawRangeContinuation.resultSlot (allocation missingReturn).names.result
        (HERawFunctionFrames.noReturn (call missingReturn).input) ≠ unbound := by
  have toRange := reaches_range (body := missingReturn) (result := diagnostic) (by cbv) (by cbv) (by cbv) (by cbv)
  have final := publishes_atom_range (body := missingReturn) (child := diagnostic) (output := unbound) (by cbv) (by cbv) (by cbv)
  obtain ⟨first,last,path,opens,closes,reports⟩ := ScheduledAlternatives.source_run_fires Unit (toRange.trans final)
  exact ⟨first,last,path,opens,closes,reports,by cbv,by cbv,by cbv; intro impossible; cases impossible⟩

theorem range_entry_keeps_the_declared_variable_and_does_not_cast_stopped_results :
    let invocation := (call explicitReturn).reduced
    let resumed received : HERawRangeContinuation.Resumption := ⟨⟨invocation,received,.var "range",payload true⟩,
      (allocation explicitReturn).names.returned,env.rangeReturnToken⟩
    let layout received := (resumed received).layout (saved explicitReturn).scope (saved explicitReturn).scope
    let world := reached explicitReturn
    let issue received := prepareRange remote (demand explicitReturn) (resumed received) (layout received) binding world
    let armed := prepareRangeCheck remote (resumed held) (layout held) binding world
    issue held = (.rangeCheck remote (demand explicitReturn) armed.1 binding,armed.2) ∧
    armed.1.enter remote (demand explicitReturn) binding =
      .entry (remote.withSavedScope armed.1.scope)
        {demand explicitReturn with caller := invocation.erase, expected := .var "range"}
        held binding (.range remote armed.1.readback) .primitiveMetta ∧
    issue (.ofAtom Atom.notReducible) = (.rangeReadback remote (layout (.ofAtom Atom.notReducible)).shortcutWord invocation binding,world) ∧
    issue (.ofAtom Atom.empty) = (.rangeReadback remote (layout (.ofAtom Atom.empty)).shortcutWord (.ofAtom Atom.empty) binding,world) ∧
    issue diagnostic = (.rangeReadback remote (layout diagnostic).shortcutWord diagnostic binding,world) := by cbv

theorem the_generated_range_cannot_switch_to_the_current_space
    {offers : List (Offer Task Answer)} {after : State} :
    ¬ core (.functionChild site (demand explicitReturn) (outer explicitReturn) held binding)
      (reached explicitReturn) offers after := by
  intro fired
  obtain ⟨_,opened,_⟩ :=
    (reached_range_frame_step_iff (saved := saved explicitReturn) (address := 0) rfl rfl).mp fired
  obtain ⟨resumed,layout,decoded,space,_⟩ := resume_range_exact.mp opened
  have read : HERawRangeContinuation.reachedReadback (saved explicitReturn) (reached explicitReturn).sharedScopes 0 held =
      some (wrapperResumption explicitReturn held,wrapperLayout explicitReturn held) := by cbv
  rw [read] at decoded
  cases decoded
  exact (by decide : payload true ≠ payload false) space

#print axioms typed_wrapper_delivers_the_inserted_held_value
#print axioms no_return_names_the_chain_and_leaves_its_cyclic_result_unbound
#print axioms range_entry_keeps_the_declared_variable_and_does_not_cast_stopped_results
#print axioms the_generated_range_cannot_switch_to_the_current_space

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedWrapperControls
