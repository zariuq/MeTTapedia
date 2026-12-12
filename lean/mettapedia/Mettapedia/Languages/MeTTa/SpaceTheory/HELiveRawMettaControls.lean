module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEmbeddedMetta
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeSchedule

/-!
# Typed HE entry names a space without moving the current context

The two spaces disagree about the type of the same atom. A body enters
the named space for the cast, resumes its saved chain, and publishes the
cast value together with the current context read by the chain.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1600
set_option maxHeartbeats 1800000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (SelectedTypePolicy MetaTypeRel IsEmptyOrErrorRel IsErrorRel)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy WorldEnvironment scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open HERawInvocationSyntax (Identifies TypedMetta LocalMinimal)
open HERawTypedPreparation (Presents CastReads)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawFunctionFrames (Cursor Chain)
open ScheduledAlternatives (Source SourceStep)

protected def address (label : Bool) : GroundedValue := .custom "Space" (if label then "remote" else "home")
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (address)
protected def subject : Value := .symbol "item"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (subject)
protected def chosen : Atom := .symbol "RemoteType"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (chosen)
protected def localType : Atom := .symbol "HomeType"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (localType)
protected def spaceAt (label : Bool) : Space :=
  .ofList [.expression [.symbol ":",subject.erase,if label then chosen else localType]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (spaceAt)
protected def env : Environment Bool Unit where
  view _ := spaceAt
  services := {contextPayload := address, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (env)

protected def source : HEImportedPullApplicability.TypeSource TypeSubst where
  external := fun kind key => .grounded (.custom kind key)
  freshName := "subtype"
  comparisons := .structural (· == ·)
  probes := 2
  matcher := HEInferenceFamilies.Matcher.ofTotal [] (fun frame actual expected => if actual = expected then [frame] else []) TypeSubst.apply
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (source)

protected def snapshot (label : Bool) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨spaceAt label,[]⟩,fun _ => Space.empty⟩,1⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (snapshot)
protected def limits : HEPullRawCast.Limits := ⟨10,10⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (limits)
protected def views (label : Bool) : CastReads Unit := ⟨TypeSubst,source,limits,fun _ => (snapshot label).read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (views)
protected def depth := 10
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (depth)
protected def sig : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (sig)
protected def site : Site Bool Nat :=
  ⟨0,.head ⟨⟨[],[],.active,.symbol "outer",[],Atom.atomType⟩,sig⟩,false,[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (site)
protected def start : Session Unit Nat := { ambient := (), names := ⟨[],0⟩, parentScope := fun _ => some [] }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (start)
def demand : ReturnDemand := ⟨.symbol "outer",.symbol "outer",Atom.atomType,[],none⟩
protected def form : Value := .expression .active [.symbol "metta",subject,.ofAtom chosen,.grounded (address true)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (form)
protected def contextOp : Value := .expression .active [.symbol "context-space"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (contextOp)
protected def finishTemplate (item : Value) : Value :=
  .expression .active [.symbol "return",.expression .active [.symbol "Pair",item,.var "where"]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (finishTemplate)
protected def nextChain (item : Value) : Chain := ⟨"where",finishTemplate item,[],.active⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (nextChain)
protected def chain : Chain := ⟨"value",.expression .active [.symbol "chain",contextOp,.var "where",
  finishTemplate (.var "value")],[],.active⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (chain)
protected def cursor : Cursor := ⟨form,[],[chain],.functionResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (cursor)
protected def receiver : Receiver := .minimal demand cursor []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (receiver)
protected def saved : Destination Bool Nat := .resume site demand receiver
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (saved)
protected def childSite := (site.withTypeContext true).retaining []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (childSite)
protected def childDemand : ReturnDemand := ⟨subject.erase,subject,chosen,[form.erase,demand.caller],none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (childDemand)
protected def request := childDemand.request [] subject Bindings.empty
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (request)
protected def readBudget := 30
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (readBudget)
protected def readAt (label : Bool) := (run (snapshot label).read
  (HEPullRawCast.plan source limits request readBudget start.names)).answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (readAt)
protected def checked : Session Unit Nat := {start with names := (readAt true).2}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (checked)
private def wrong := Value.ofAtom (mkError subject.erase (.badType chosen localType))
protected def addressValue : Value := .grounded (address false)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (addressValue)
protected def continued : Cursor := ⟨contextOp,[],[nextChain subject],.functionResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (continued)
protected def answer : Value := .expression .active [.symbol "Pair",subject,addressValue]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (answer)
private def terminal : Value := .expression .active [.symbol "return",answer]
private def done : Cursor := ⟨terminal,[],[],.functionResult⟩

private theorem identifies_remote : Identifies address (address true) true := by
  refine ⟨rfl,?_⟩
  intro other names
  cases other with
  | false => exact ((by decide : address false ≠ address true) names).elim
  | true => rfl

private theorem empty_classes : Presents Bindings.empty [] := by
  refine ⟨List.nodup_nil,?_,fun _ => rfl⟩
  intro _ member
  cases member

private theorem named_read :
    HEPullRawCast.Read (snapshot true).read source limits request start.names checked.names [(subject,Bindings.empty)] := by
  apply (HEPullRawCast.read_exact ..).mpr
  refine ⟨readBudget,.selected (.matched chosen Bindings.empty []),?_,rfl⟩
  cbv

private theorem current_read :
    HEPullRawCast.Read (snapshot false).read source limits request start.names (readAt false).2 [(wrong,Bindings.empty)] := by
  apply (HEPullRawCast.read_exact ..).mpr
  refine ⟨readBudget,.exhausted [localType],?_,rfl⟩
  cbv

theorem the_current_space_cannot_offer_the_named_success (names : TypeReadSupply.Supply) :
    ¬HEPullRawCast.Read (snapshot false).read source limits request start.names names [(subject,Bindings.empty)] := by
  intro accepted
  have same := congrArg (Value.erase ∘ Prod.fst)
    (List.cons.inj (HEPullRawCast.read_unique accepted current_read).1).1
  change subject.erase = wrong.erase at same
  simp [subject,wrong,Value.erase,Value.erase_ofAtom,mkError,Atom.error] at same

protected abbrev State := Session Unit Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (State)
protected abbrev Task := Work Bool Nat
protected abbrev Conf := Source State HELiveRawMettaControls.Task Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (Conf)
protected abbrev instruction : ScheduledAlternatives.Instruction State HELiveRawMettaControls.Task Answer := Instruction env .ready views depth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (instruction)
protected abbrev Step := SourceStep instruction
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (Step)
protected abbrev Path := Relation.ReflTransGen Step

protected def pending (state : State) (task : HELiveRawMettaControls.Task) : Conf := ⟨state,[task],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (pending)
protected def published (state : State) (value : Value) : Conf := ⟨state,[],[.raw (value,[])]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (published)

private theorem move {before after : State} {task next : HELiveRawMettaControls.Task}
    (event : instruction task before [.pending next] after) : Step (pending before task) (pending after next) :=
  SourceStep.pop (waiting := []) (past := []) event

private theorem no_locals (term : Value) :
    RawBindingScopeExit.Exits [] (fun name => ([] : List String).contains name) ⟨[],[]⟩ term term [] := by
  apply (RawBindingScopeExit.exit_exact ..).mpr
  simp [RawBindingScopeExit.exit, RawBindingScopeExit.complete, RawBindingScopeExit.names,
    RawBindingScopeExit.retire, RawBindingScopeExit.expose, RawBindingScopeExit.departing, Value.substitute_identity]

private theorem casts_then_resumes :
    HELiveRawMettaControls.Path (pending start (.functionBody site demand cursor []))
      (pending checked (.functionValue site demand cursor subject [])) := by
  have entered : Step (pending start (.functionBody site demand cursor []))
      (pending start (.entry childSite childDemand subject [] saved .primitiveMetta)) := by
    have named : TypedMetta address form subject (Value.ofAtom chosen).erase true :=
      TypedMetta.named (expected := .ofAtom chosen) identifies_remote
    rw [Value.erase_ofAtom] at named
    exact move (Instruction.functionMetta named rfl)
  have casts : Step (pending start (.entry childSite childDemand subject [] saved .primitiveMetta))
      (pending checked (.castReturn childSite (subject,Bindings.empty) saved)) := by
    apply move
    exact Instruction.cast (visible := []) (word := [(subject,Bindings.empty)]) (reached := checked.names)
      (by cbv) rfl empty_classes named_read
  have resumes : Step (pending checked (.castReturn childSite (subject,Bindings.empty) saved))
      (pending checked (.functionValue site demand cursor subject [])) :=
    move (Instruction.finishCast (visible := []) (frame := []) (schedule := ⟨[],[]⟩)
      rfl empty_classes (no_locals subject))
  exact ((Relation.ReflTransGen.single entered).tail casts).tail resumes

theorem the_body_uses_the_named_type_and_the_current_context :
    HELiveRawMettaControls.Path (pending start (.functionBody site demand cursor [])) (published checked answer) := by
  have leaves : Step (pending checked (.functionValue site demand cursor subject []))
      (pending checked (.functionChild site demand cursor subject [])) :=
    move (Instruction.functionValue (schedule := ⟨[],[]⟩) (no_locals subject))
  have chainNext : Step (pending checked (.functionChild site demand cursor subject []))
      (pending checked (.functionBody site demand continued [])) :=
    move (Instruction.chainNext (chain := chain) (remaining := [])
      (activation := ⟨.pending continued.atom,demand,continued,[]⟩) rfl (by cbv))
  have reads : Step (pending checked (.functionBody site demand continued []))
      (pending checked (.functionValue site demand continued addressValue [])) :=
    move (Instruction.functionLocal LocalMinimal.contextSpace)
  have value : Step (pending checked (.functionValue site demand continued addressValue []))
      (pending checked (.functionChild site demand continued addressValue [])) :=
    move (Instruction.functionValue (schedule := ⟨[],[]⟩) (no_locals addressValue))
  have fills : Step (pending checked (.functionChild site demand continued addressValue []))
      (pending checked (.functionBody site demand done [])) :=
    move (Instruction.chainNext (chain := nextChain subject) (remaining := [])
      (activation := ⟨.pending done.atom,demand,done,[]⟩) rfl (by cbv))
  have completes : Step (pending checked (.functionBody site demand done []))
      (pending checked (.functionChild site demand done terminal [])) :=
    move (Instruction.bodyTerminal (schedule := ⟨[],[]⟩) (body_depth_unbounded ..) (by cbv) (no_locals terminal))
  have returns : Step (pending checked (.functionChild site demand done terminal []))
      (pending checked (.returned site demand answer [])) :=
    move (Instruction.frameDone rfl rfl rfl)
  have seesParent : Step (pending checked (.returned site demand answer []))
      (pending checked (.entry site demand answer [])) := by
    apply move
    have stepped := Instruction.projectReturn (env := env) (policy := .ready) (casts := views) (bounds := depth)
      (site := site) (demand := demand) (before := checked) (value := answer) (frame := [])
      (visible := []) rfl (no_locals answer)
    rw [show afterReturn site demand answer [] = [.pending (.entry site demand answer [])] by cbv] at stepped
    exact stepped
  have emits : Step (pending checked (.entry site demand answer [])) (published checked answer) := by
    have kind : MetaTypeRel answer.erase Atom.expressionType := by
      rw [show answer.erase = .expression [.symbol "Pair",subject.erase,addressValue.erase] by cbv]
      exact .expression _
    have fired : instruction (.entry site demand answer []) checked [.finished (.raw (answer,[]))] checked :=
      Instruction.deliver (.pass (by simp [answer,Value.erase,IsEmptyOrErrorRel,IsErrorRel,Atom.empty]) kind (.inl rfl))
    exact SourceStep.pop (waiting := []) (past := []) fired
  exact ((((((((casts_then_resumes.tail leaves).tail chainNext).tail reads).tail value).tail fills).tail completes).tail returns).tail
    seesParent).tail emits

theorem the_two_contexts_are_visible_in_the_transform_publication :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit instruction)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending start (.functionBody site demand cursor []))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit (published checked answer)) ∧
      observePath (publication (ScheduledAlternatives.machine Unit instruction)) path = [.raw (answer,[])] :=
  ScheduledAlternatives.source_run_fires Unit the_body_uses_the_named_type_and_the_current_context

/-- The distinction also holds during a typed child, not just after it
resumes its parent. Current-space primitives and typed calls consult
different addresses at the same site. -/
theorem the_child_keeps_two_distinct_addresses :
    Receiver.lookupContext childSite .typed .current = true ∧
      receiver.lookupContext childSite .current = false ∧
      instruction (.functionBody childSite demand continued []) checked
        [.pending (.functionValue childSite demand continued addressValue [])] checked :=
  ⟨rfl,rfl,Instruction.functionLocal LocalMinimal.contextSpace⟩

theorem even_an_empty_frame_cannot_drop_the_childs_type_space (after : State)
    (word : List (ScheduledAlternatives.Offer (HELiveRawReturns.Work Bool Nat) Spec.Eval.Completed.Result)) :
    ¬ HELiveRawReturns.Instruction env.toWorldEnvironment .ready views
      (.resumeParent childSite ⟨subject,[],false⟩) checked word after := by
  apply HELiveRawReturns.cannot_discard_typing_context
  intro collapsed
  change true = false at collapsed
  cases collapsed

protected def expressionOperand : Value := .expression .active [.symbol "f",subject]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (expressionOperand)
protected def expressionForm : Value :=
  .expression .active [.symbol "metta",expressionOperand,.ofAtom Atom.undefinedType,.grounded (address true)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (expressionForm)
protected def expressionTask :=
  mettaChild site demand receiver expressionForm expressionOperand Atom.undefinedType true []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (expressionTask)
protected def selection := written .active (.symbol "f") [subject] Atom.undefinedType
  [expressionOperand.erase,expressionForm.erase,demand.caller]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (selection)

theorem nested_expression_entry_saves_the_receiver_for_collection :
    Opens .ready env.dispatch start expressionTask
      ⟨expressionOperand.erase,[.select childSite selection []],.selected (some (.collectedEntry saved))⟩ start := by
  exact Opens.range (head := .symbol "f") (arguments := [subject]) (by cbv)

protected def heldForm : Value :=
  .expression .active [.symbol "metta",expressionOperand,.ofAtom Atom.atomType,.grounded (address true)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (heldForm)
protected def holding : Cursor := {cursor with atom := heldForm}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (holding)
protected def holdingReceiver : Receiver := .minimal demand holding []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (holdingReceiver)
protected def heldChild := mettaChild site demand holdingReceiver heldForm expressionOperand Atom.atomType true []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (heldChild)

/-- The same active expression that opened a region at the ordinary
demand reaches the saved receiver unchanged at Atom, without a query. -/
theorem an_explicit_atom_demand_keeps_the_application :
    HELiveRawMettaControls.Path (pending start (.functionBody site demand holding []))
      (pending start (.functionValue site demand holding expressionOperand [])) := by
  have named : TypedMetta address heldForm expressionOperand (Value.ofAtom Atom.atomType).erase true :=
    TypedMetta.named (expected := .ofAtom Atom.atomType) identifies_remote
  rw [Value.erase_ofAtom] at named
  have typed : Step (pending start (.functionBody site demand holding [])) (pending start heldChild) :=
    move (Instruction.functionMetta named rfl)
  have delivers : Step (pending start heldChild)
      (pending start (.functionValue site demand holding expressionOperand [])) :=
    move (Instruction.deliver (origin := .primitiveMetta) (HERawInvocationSyntax.metta_atom_demand ..))
  exact (Relation.ReflTransGen.single typed).tail delivers

theorem an_atom_demand_cannot_open_the_collection
    (region : ExpressionCollection.Region HELiveRawMettaControls.Task Atom Answer) (after : State) :
    ¬ Opens .ready env.dispatch start heldChild region after := by
  intro opened
  cases opened with
  | range gate =>
    change HERawInvocationSyntax.mettaEntryAction Policy.ready.reentry expressionOperand.status
      expressionOperand.erase Atom.atomType = .interpret at gate
    rw [HERawInvocationSyntax.metta_atom_demand] at gate
    cases gate

protected def invoked : HERawEquationEntry.Call := ⟨heldForm,Atom.symbolType,[],[],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (invoked)
protected def invokedDemand := ReturnDemand.ofCall invoked invoked.range
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (invokedDemand)
protected def invokedEntry := typedPrimitiveReplacement env site false start [] invoked
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (invokedEntry)
protected def invokedState := invokedEntry.evalc.state
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (invokedState)
protected def invokedSite := invokedEntry.evalc.site
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (invokedSite)
private def invokedCursor := invokedEntry.activation.cursor
private def invokedChild :=
  mettaChild invokedSite invokedDemand (.minimal invokedDemand invokedCursor []) invoked.input
    expressionOperand Atom.atomType true []
protected def invocationRange := prepareTypedRange (address false) env.rangeReturnToken start.names [] invoked
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (invocationRange)
protected def invocationArgs : HERawRangeContinuation.Args :=
  ⟨invoked.reduced,expressionOperand,.ofAtom Atom.symbolType,address false⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (invocationArgs)
protected def resumedInvocation : HERawRangeContinuation.Resumption :=
  ⟨invocationArgs,invocationRange.allocation.names.returned,env.rangeReturnToken⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (resumedInvocation)
protected def invocationLayout := resumedInvocation.layout invocationRange.saved.scope invocationRange.saved.scope
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (invocationLayout)
protected def pendingInvocation := prepareRangeCheck invokedSite resumedInvocation invocationLayout [] invokedState
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls (pendingInvocation)

/-- Materialized invocation uses the same typed entry and subsequently
returns to the invoking call's range, not to the child's demand. -/
theorem an_invoking_call_keeps_its_own_range :
    HELiveRawMettaControls.Path (pending start (.invoke site invoked))
      (pending pendingInvocation.2 (pendingInvocation.1.enter invokedSite invokedDemand [])) := by
  have input : invoked.input = heldForm := by cbv
  have metta : HERawStackDepth.mettaHead invoked.input = true := by rw [input]; rfl
  have named : TypedMetta address heldForm expressionOperand (Value.ofAtom Atom.atomType).erase true :=
    TypedMetta.named (expected := .ofAtom Atom.atomType) identifies_remote
  rw [Value.erase_ofAtom] at named
  have enters : Step (pending start (.invoke site invoked))
      (pending invokedState (.functionBody invokedSite invokedDemand invokedCursor [])) := by
    apply move
    refine Instruction.invokeEmbedded (site := site) (call := invoked) (receiver := .typed)
      (targetSpace := .current) (before := start) (entered := invokedEntry) ?_ ?_ (.metta metta) ?_
    · simp [Receiver.mayInvoke,invoked,heldForm,Value.erase,IsErrorRel]
    · rintro ⟨_,_,_,falsehood⟩
      exact falsehood
    · rw [enter_typed_primitive_exact _ _ _ _ _ (metta_opens_as_primitive metta)]
      rfl
  have installed : TypedMetta env.services.contextPayload invokedCursor.atom expressionOperand Atom.atomType true := by
    change TypedMetta address invoked.input expressionOperand Atom.atomType true
    rwa [input]
  have checks : Step (pending invokedState (.functionBody invokedSite invokedDemand invokedCursor []))
      (pending invokedState invokedChild) := move (Instruction.functionMetta installed (body_depth_unbounded ..))
  have delivers : Step (pending invokedState invokedChild)
      (pending invokedState (.functionValue invokedSite invokedDemand invokedCursor expressionOperand [])) :=
    move (Instruction.deliver (origin := .primitiveMetta) (HERawInvocationSyntax.metta_atom_demand ..))
  have exits : Step (pending invokedState (.functionValue invokedSite invokedDemand invokedCursor expressionOperand []))
      (pending invokedState (.functionChild invokedSite invokedDemand invokedCursor expressionOperand [])) := by
    apply move
    apply Instruction.functionValue (schedule := ⟨[],[]⟩)
    exact (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have decoded : HERawRangeContinuation.reachedReadback invocationRange.saved invokedState.sharedScopes 0 expressionOperand =
      some (resumedInvocation,invocationLayout) := by cbv
  have range : Step (pending invokedState (.functionChild invokedSite invokedDemand invokedCursor expressionOperand []))
      (pending pendingInvocation.2 (.rangeCheck invokedSite invokedDemand pendingInvocation.1 [])) :=
    move (Instruction.rangeDone rfl rfl (resume_range_exact.mpr
      ⟨resumedInvocation,invocationLayout,decoded,rfl,prepare_checked_range (by cbv)⟩))
  have guard : Step (pending pendingInvocation.2 (.rangeCheck invokedSite invokedDemand pendingInvocation.1 []))
      (pending pendingInvocation.2 (pendingInvocation.1.enter invokedSite invokedDemand [])) :=
    move (Instruction.rangeGuard (pending_range_unbounded ..))
  exact (((((Relation.ReflTransGen.single enters).tail checks).tail delivers).tail exits).tail range).tail guard

#print axioms the_current_space_cannot_offer_the_named_success
#print axioms the_body_uses_the_named_type_and_the_current_context
#print axioms the_two_contexts_are_visible_in_the_transform_publication
#print axioms the_child_keeps_two_distinct_addresses
#print axioms even_an_empty_frame_cannot_drop_the_childs_type_space
#print axioms nested_expression_entry_saves_the_receiver_for_collection
#print axioms an_explicit_atom_demand_keeps_the_application
#print axioms an_atom_demand_cannot_open_the_collection
#print axioms an_invoking_call_keeps_its_own_range

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMettaControls
