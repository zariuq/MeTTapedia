module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedEvaluation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawTypedEquation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSharedEvalFrames
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# Raw grounded outcomes at their reached receiver

A minimal eval calls a grounded operation with an actual read operand.
The operation changes the world and returns a variable with a binding
patch. That variable reads as a function, which executes on the existing
body stack and returns through the suspended outer chain. The caller's
cyclic class survives the native merge, the body, and publication.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1800
set_option maxHeartbeats 1800000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (SelectedTypePolicy IsErrorRel IsEmptyOrErrorRel CompletedNativeKeepRel)
open Spec.Eval.Completed (Policy WorldEnvironment scopedLookup)
open Spec.Eval.Entry (Value Rel)
open Spec.Type.Presentation (TypeSubst)
open Spec.Type.RuntimeRefinement (TypeBindingSatisfied applyTypeValuation)
open HERawTypedPreparation (Presents CastReads)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawEquationEntry (Call)
open HERawFunctionFrames (Chain Cursor)
open ScheduledAlternatives (Offer Source SourceStep)

protected def slot := "payload"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (slot)
protected def loop := "cycle"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (loop)
protected def code := "producer"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (code)
protected def key := "answer"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (key)
protected def scope : List String := [slot,loop]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (scope)
protected def stored : Atom := .symbol "stored"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (stored)
protected def cyclic : Atom := .expression [.symbol "Loop", .var loop]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (cyclic)
protected def bound : Value := .ofAtom stored
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (bound)
protected def looping : Value := .ofAtom cyclic
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (looping)
protected def result : Value := .symbol "accepted"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (result)
protected def body : Value := .expression .active [.symbol "return",result]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (body)
protected def function : Value := .expression .active [.symbol "function",body]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (function)
protected def operator : GroundedValue := .custom "host" "produce"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (operator)
protected def operand : Value := .expression .active [.grounded operator,.var slot]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (operand)
protected def input : Value := .expression .active [.grounded operator,bound]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (input)

protected def incoming := (Bindings.empty.assign slot stored).assign loop cyclic
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (incoming)
protected def merged := ((Bindings.empty.assign code function.erase).assign slot stored).assign loop cyclic
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (merged)
protected def retained : RawBindingScopeExit.Frame := [⟨[slot],slot,some bound⟩,⟨[loop],loop,some looping⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (retained)
protected def expanded : RawBindingScopeExit.Frame := ⟨[code],code,some function⟩ :: retained
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (expanded)
protected def patch : RawBindingScopeExit.Frame := [⟨[code],code,some function⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (patch)
protected def primitive : HERawGroundedInvocation.PrimitiveReply := .ok [(.var code,some patch)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (primitive)
protected def choice : HERawGroundedInvocation.Outcome := .occurrences [(.var code,expanded)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (choice)
protected def depth := 10
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (depth)

protected def baseEnvironment : Environment Unit Nat where
  view _ _ := .ofList []
  services := {
    contextPayload := fun _ => .int 0
    nativeCall := fun _ _ _ _ _ _ _ _ => False }
  dispatch := {
    executable := fun value => value = .grounded operator
    outcome := fun _ _ _ => False
    bindingMode := fun _ _ => .materialized
    valueProvenance := fun _ _ => .emitted }
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (baseEnvironment)

protected def execute (answer : HERawGroundedInvocation.PrimitiveReply) : HERawGroundedInvocation.ExecuteBindings Unit Nat :=
  fun _ world applied args outcome reached => applied = operator ∧ args = [bound] ∧ outcome = answer ∧ reached = world + 1
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (execute)

protected def environment (answer : HERawGroundedInvocation.PrimitiveReply) : Environment Unit Nat :=
  HERawGroundedInvocation.installExecution baseEnvironment (execute answer)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (environment)

protected def env := environment primitive
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (env)

protected def visible : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨.ofList [],[]⟩,fun _ => .ofList []⟩,1⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (visible)
protected def casts : CastReads Nat := ⟨TypeSubst,HEImportedPullControls.source,⟨8,10⟩,fun _ => visible.read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (casts)
protected def root : Value := .expression .active [.symbol "outer"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (root)
def demand : ReturnDemand := ⟨root.erase,root,Atom.atomType,[],none⟩
protected def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (signature)
protected def site : Site Unit Nat :=
  ⟨0,.head ⟨⟨[],scope,.active,.symbol "outer",[],Atom.undefinedType⟩,signature⟩,(),[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (site)
protected def template : Value := .expression .active [.symbol "return",.var key]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (template)
protected def chain : Chain := ⟨key,template,scope,.active⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (chain)
protected def outer : Cursor := ⟨.expression .active [.symbol "eval",operand],scope,[chain],.functionResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (outer)
protected def call := evalCall demand outer operand retained
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (call)
protected def waiting : Receiver := .minimal demand outer []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (waiting)
private def innerScope := evalInvocationScope call waiting
private def inner : Cursor := ⟨body,innerScope,[],.functionResult⟩
protected def innerDemand := ReturnDemand.ofCall call call.range
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (innerDemand)
private def next : Cursor := ⟨body,scope ++ scope,[],.functionResult⟩
protected def start : Session Nat Nat := { ambient := 0, names := ⟨[],0⟩, parentScope := fun _ => some scope }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (start)
protected def reached : Session Nat Nat := {start with ambient := 1}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (reached)
private def invocationFrame : Cursor :=
  ⟨(HERawFunctionFrames.WrapperFrame.function .active innerScope).savedAtom,innerScope,[],
    .callResult call.input start.sharedScopes.length⟩
private def parents : LocalParents := [(innerDemand,invocationFrame),(demand,outer)]
protected def nativeReached :=
  installEvalScopes (afterGrounded start reached.ambient choice) call waiting (nativeOffers site waiting call .materialized .emitted choice)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (nativeReached)

private theorem incoming_classes : Presents incoming retained := by
  have same : RawBindingReadout.ofRecord incoming = RawBindingScopeExit.graph retained := by cbv
  refine ⟨by decide +kernel,?_,fun name => congrArg (List.lookup name) same⟩
  intro group member
  simp only [retained,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl <;> exact ⟨by decide +kernel,by decide +kernel⟩

private theorem merged_classes : Presents merged expanded := by
  have same : RawBindingReadout.ofRecord merged = RawBindingScopeExit.graph expanded := by cbv
  refine ⟨by decide +kernel,?_,fun name => congrArg (List.lookup name) same⟩
  intro group member
  simp only [expanded,retained,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> exact ⟨by decide +kernel,by decide +kernel⟩

private theorem exact_input : call.input = input := by cbv

theorem a_native_patch_keeps_a_cyclic_occurrence :
    HERawGroundedInvocation.capture RawBindingReconciliation.structural input retained depth primitive = some choice ∧
      RawBindingReconciliation.looping expanded = true := by constructor <;> cbv

theorem the_reached_native_record_has_no_finite_model :
    Presents merged expanded ∧ ¬ ∃ valuation : String → Atom, TypeBindingSatisfied valuation merged := by
  refine ⟨merged_classes,?_⟩
  rintro ⟨valuation, assignments, _⟩
  have present : (loop,cyclic) ∈ merged.assignments := by
    cbv
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have impossible : valuation loop = .expression [.symbol "Loop",valuation loop] := by
    simpa [cyclic, applyTypeValuation] using assignments loop cyclic present
  have grows : sizeOf (valuation loop) < sizeOf (Atom.expression [.symbol "Loop",valuation loop]) := by
    simp only [Atom.expression.sizeOf_spec,List.cons.sizeOf_spec,List.nil.sizeOf_spec]
    omega
  exact (Nat.lt_irrefl _) (congrArg sizeOf impossible ▸ grows)

private theorem native_read : env.groundedAt start site.label call
    depth .materialized .emitted choice reached.ambient := by
  refine (HERawGroundedInvocation.reached_source_entry_exact baseEnvironment (execute primitive)
    start site.label call depth .materialized .emitted choice reached.ambient).mpr
      ⟨rfl,rfl,rfl,.active,operator,[bound],primitive,exact_input,rfl,⟨rfl,rfl,rfl,rfl⟩,?_⟩
  rw [exact_input]
  exact a_native_patch_keeps_a_cyclic_occurrence.1

theorem the_ordinary_source_does_not_use_the_completed_result_protocol
    (answer : HERawGroundedInvocation.Outcome) (after : Nat) :
    ¬ env.groundedAt start site.label call depth .materialized .completed answer after := by
  intro accepted
  have fixed := (HERawGroundedInvocation.reached_source_entry_exact baseEnvironment (execute primitive)
    start site.label call depth .materialized .completed answer after).mp accepted
  cases fixed.2.2.1

protected def lateReply : HERawGroundedInvocation.PrimitiveReply :=
  .ok [(result,some [RawBindingReconciliation.newlyAssigned slot bound])]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (lateReply)
protected def lateBase : Environment Unit Nat :=
  {baseEnvironment with classes := fun world _ => if world = 0 then
    {RawBindingReconciliation.structural with sameAtom := fun _ _ => none}
    else RawBindingReconciliation.structural}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (lateBase)
protected def lateEnv := HERawGroundedInvocation.installExecution lateBase (execute lateReply)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (lateEnv)

theorem a_patch_can_compare_in_the_world_reached_by_the_primitive :
    lateEnv.groundedAt start site.label call depth .materialized .emitted
        (.occurrences [(result,retained)]) reached.ambient ∧
      HERawGroundedInvocation.capture (lateEnv.bindingProfile start site.label) input retained depth lateReply = none := by
  constructor
  · refine (HERawGroundedInvocation.reached_source_entry_exact lateBase (execute lateReply)
      start site.label call depth .materialized .emitted (.occurrences [(result,retained)]) reached.ambient).mpr
      ⟨rfl,rfl,rfl,.active,operator,[bound],lateReply,exact_input,rfl,⟨rfl,rfl,rfl,rfl⟩,?_⟩
    rw [exact_input]
    cbv
  · cbv

private theorem reads_function :
    HERawGroundedInvocation.readValue .materialized expanded (.var code) = function := by cbv

theorem no_patch_preserves_a_marked_stored_child :
    let held : Value := .expression .held [.symbol "payload"]
    let frame : RawBindingScopeExit.Frame := [⟨[slot],slot,some held⟩]
    HERawGroundedInvocation.capture RawBindingReconciliation.structural input frame 0 (.ok [(result,none)]) =
      some (.occurrences [(result,frame)]) ∧
      HERawGroundedInvocation.readValue .materialized frame (.expression .held [.symbol "wrap",.var slot]) =
        .expression .active [.symbol "wrap",held] := by
  exact ⟨rfl,by cbv⟩

theorem a_nonempty_patch_preserves_both_annotated_payloads :
    let saved : Value := .expression .held [.symbol "saved"]
    let emitted : Value := .expression .held [.symbol "emitted"]
    let caller := [RawBindingReconciliation.newlyAssigned slot saved]
    let supplied := [RawBindingReconciliation.newlyAssigned code emitted]
    let value : Value := .expression .held [.symbol "pair",.var slot,.var code]
    HERawGroundedInvocation.capture RawBindingReconciliation.structural input caller depth (.ok [(value,some supplied)]) =
      some (.occurrences [(value,supplied ++ caller)]) ∧
    HERawGroundedInvocation.readValue .materialized (supplied ++ caller) value =
      .expression .active [.symbol "pair",saved,emitted] := by
  constructor <;> cbv

theorem an_unfinished_native_merge_is_not_a_completed_empty_result :
    HERawGroundedInvocation.capture RawBindingReconciliation.structural input retained 0 primitive = none := by cbv

theorem a_completed_incompatible_patch_makes_empty_not_refusal :
    let rejected := HERawGroundedInvocation.PrimitiveReply.ok
      [(result,some [RawBindingReconciliation.newlyAssigned slot (.symbol "different")])]
    HERawGroundedInvocation.capture RawBindingReconciliation.structural input retained depth rejected =
      some (.terminal (.ofAtom Atom.empty)) := by cbv

theorem equal_native_occurrences_keep_their_positions :
    let replies : List HERawGroundedInvocation.Emission := [(result,none),(result,some []),(.symbol "last",none)]
    HERawGroundedInvocation.capture RawBindingReconciliation.structural input retained 0 (.ok replies) =
      some (.occurrences [(result,retained),(result,retained),(.symbol "last",retained)]) := by cbv

protected abbrev State := Session Nat Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (State)
protected abbrev Task := Work Unit Nat
protected abbrev Configuration := Source State HELiveRawGroundedControls.Task Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (Configuration)
protected abbrev instruction : ScheduledAlternatives.Instruction State HELiveRawGroundedControls.Task Answer := Instruction env .ready (fun _ => casts) depth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (instruction)
protected abbrev Step := SourceStep instruction
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (Step)
protected abbrev Path := Relation.ReflTransGen Step

protected def pending (state : State) (work : HELiveRawGroundedControls.Task) : Configuration := ⟨state,[work],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (pending)
protected def finished (state : State) (result : Answer) : Configuration := ⟨state,[],[result]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (finished)

private theorem enqueue {before after : State} {work job : HELiveRawGroundedControls.Task}
    (ran : instruction work before [.pending job] after) : Step (pending before work) (pending after job) :=
  SourceStep.pop (waiting := []) (past := []) ran

private theorem publish {before after : State} {work : HELiveRawGroundedControls.Task} {result : Answer}
    (ran : instruction work before [.finished result] after) : Step (pending before work) (finished after result) :=
  SourceStep.pop (waiting := []) (past := []) ran

private def candidate : HELiveRawGroundedControls.Task := .functionBody site innerDemand inner retained parents

private theorem native_application_runs :
    HELiveRawGroundedControls.Path (pending start (.invoke site call waiting))
      (finished nativeReached (.raw (result,retained))) := by
  have prepared : PreparesEvalWord (env.diagnostics.display reached.ambient) start.sharedScopes.length site call waiting
      (nativeOffers site waiting call .materialized .emitted choice) [.pending candidate] := by
    exact .cons (PreparesEvalOffer.function (activation := ⟨.pending body,innerDemand,inner,parents⟩)
      (schedule := ⟨[code,slot,loop],[⟨code,[]⟩]⟩) (by cbv) (by cbv)
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))) .nil
  have invoked : Step (pending start (.invoke site call waiting)) (pending nativeReached candidate) :=
    enqueue (Instruction.grounded (env := env) (policy := Policy.ready) (casts := fun _ => casts) (bounds := depth)
      (site := site) (call := call) (receiver := waiting) (targetSpace := .current) (before := start)
      (entered := ⟨site,waiting,start,site.label⟩) True.intro rfl native_read prepared)
  have terminal : Step (pending nativeReached candidate)
      (pending nativeReached (.functionChild site innerDemand inner body retained parents)) :=
    enqueue (Instruction.bodyTerminal (schedule := ⟨scope,[]⟩) (body_depth_unbounded ..) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have rejoined : Step (pending nativeReached (.functionChild site innerDemand inner body retained parents))
      (pending nativeReached (.functionValue site innerDemand invocationFrame result retained [(demand,outer)])) :=
    enqueue (Instruction.frameDoneInside rfl rfl (ReturnDemand.complete_returns_without_reading_again _ _ _))
  have readsShared : Step (pending nativeReached (.functionValue site innerDemand invocationFrame result retained [(demand,outer)]))
      (pending nativeReached (.functionChild site innerDemand invocationFrame result retained [(demand,outer)])) :=
    enqueue (Instruction.functionValue (schedule := ⟨scope,[]⟩)
      (exit_through_reached_eval_scope (scope := innerScope) rfl (by cbv)
        ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))))
  have forwarded : Step (pending nativeReached (.functionChild site innerDemand invocationFrame result retained [(demand,outer)]))
      (pending nativeReached (.functionValue site demand outer result retained)) :=
    enqueue (Instruction.frameDoneInside rfl rfl rfl)
  have projected : Step (pending nativeReached (.functionValue site demand outer result retained))
      (pending nativeReached (.functionChild site demand outer result retained)) :=
    enqueue (Instruction.functionValue (schedule := ⟨scope,[]⟩) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have installed : Step (pending nativeReached (.functionChild site demand outer result retained))
      (pending nativeReached (.functionBody site demand next retained)) :=
    enqueue (Instruction.chainNext (chain := chain) (remaining := [])
      (activation := ⟨.pending next.atom,demand,next,[]⟩) rfl (by cbv))
  have stopped : Step (pending nativeReached (.functionBody site demand next retained))
      (pending nativeReached (.functionChild site demand next body retained)) :=
    enqueue (Instruction.bodyTerminal (schedule := ⟨scope,[]⟩) (body_depth_unbounded ..) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have returned : Step (pending nativeReached (.functionChild site demand next body retained))
      (pending nativeReached (.returned site demand result retained)) :=
    enqueue (Instruction.frameDone rfl rfl (ReturnDemand.complete_returns_without_reading_again _ _ _))
  have range : Step (pending nativeReached (.returned site demand result retained))
      (pending nativeReached (.entry site demand result retained)) := by
    have moved := Instruction.projectReturn (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := depth)
      (site := site) (demand := demand) (value := result) (frame := retained) (before := nativeReached)
      (visible := scope) (schedule := ⟨scope,[]⟩) (projected := result) (kept := retained) rfl
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
    have resumed : afterReturn site demand result retained = [.pending (.entry site demand result retained)] := by cbv
    rw [resumed] at moved
    exact enqueue moved
  have reports : Step (pending nativeReached (.entry site demand result retained)) (finished nativeReached (.raw (result,retained))) := by
    apply publish
    apply Instruction.deliver
    simp only [result, demand, Value.status, Value.erase]
    exact .pass (by simp [IsEmptyOrErrorRel,IsErrorRel,Atom.empty]) (.symbol "accepted") (.inl rfl)
  have read := (((Relation.ReflTransGen.single invoked).tail terminal).tail rejoined).tail readsShared
  have resumed := ((read.tail forwarded).tail projected).tail installed
  exact (((resumed.tail stopped).tail returned).tail range).tail reports

theorem nested_grounded_result_uses_the_actual_function_receiver :
    HELiveRawGroundedControls.Path (pending start (.functionBody site demand outer retained))
      (finished nativeReached (.raw (result,retained))) := by
  have openedEval : Step (pending start (.functionBody site demand outer retained))
      (pending start (.invoke site call waiting)) := enqueue (Instruction.functionInvoke .eval)
  exact (Relation.ReflTransGen.single openedEval).trans native_application_runs

theorem nested_grounded_result_publishes_on_transform :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit instruction)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending start (.functionBody site demand outer retained))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit (finished nativeReached (.raw (result,retained)))) ∧
      observePath (publication (ScheduledAlternatives.machine Unit instruction)) path = [.raw (result,retained)] :=
  ScheduledAlternatives.source_run_fires Unit nested_grounded_result_uses_the_actual_function_receiver

theorem nested_grounded_result_recovers_completed_source_evaluation :
    ExpressionCollection.CompletedCall instruction expression (Opens .ready env.dispatch)
      start (.functionBody site demand outer retained) [.raw (result,retained)] nativeReached := by
  have lifted := ExpressionCollection.lift_ordinary_run expression (Opens .ready env.dispatch)
    nested_grounded_result_uses_the_actual_function_receiver
  apply (completed_call_firings_iff Unit env .ready (fun _ => casts) depth start nativeReached _ [.raw (result,retained)]).mpr
  exact ScheduledAlternatives.source_run_fires Unit lifted

theorem the_complete_native_call_recovers_the_reached_continuation :
    ∃ offers, PreparesEvalWord (env.diagnostics.display reached.ambient) start.sharedScopes.length site call waiting
      (nativeOffers site waiting call .materialized .emitted choice) offers ∧
      ScheduledAlternatives.EvalAgenda (machineInstruction env .ready (fun _ => casts) depth)
        nativeReached ((offers.filterMap Offer.work?).map ExpressionCollection.Job.ordinary).reverse
        [.raw (result,retained)] nativeReached := by
  have lifted := ExpressionCollection.lift_ordinary_run expression (Opens .ready env.dispatch) native_application_runs
  have completed := (completed_call_firings_iff Unit env .ready (fun _ => casts) depth start nativeReached
    (.invoke site call waiting) [.raw (result,retained)]).mpr (ScheduledAlternatives.source_run_fires Unit lifted)
  obtain ⟨_,entry,after,_,operator,arguments,reply,outcome,offers,later,installed,_,_,produced,renewed,prepared,continuation,reports⟩ :=
    (completed_grounded_source_exact baseEnvironment (execute primitive) .ready (fun _ => casts) depth site call
      waiting .current start nativeReached [.raw (result,retained)] True.intro native_read.host).mp completed
  have sameEntry : (⟨site,waiting,start,site.label⟩ : EnteredEvalc Unit Nat Nat) = entry :=
    Option.some.inj installed
  subst entry
  obtain ⟨_,_,replyExact,worldExact⟩ := produced
  have afterExact : after = reached.ambient := worldExact
  rw [replyExact,afterExact,exact_input] at renewed
  have outcomeExact : outcome = choice := Option.some.inj (renewed.symm.trans a_native_patch_keeps_a_cyclic_occurrence.1)
  rw [afterExact,outcomeExact] at prepared continuation
  rw [preparing_eval_word_keeps_ready_answers prepared,native_offers_do_not_publish _ _ _ _ _ _ (by rfl),List.nil_append] at reports
  subst later
  exact ⟨offers,prepared,continuation⟩

theorem completed_function_syntax_remains_data {after : State} {word : List (Offer HELiveRawGroundedControls.Task Answer)}
    (ran : instruction (.produced site waiting innerDemand .completed function expanded) reached word after) :
    word = [.pending (.functionValue site demand outer function expanded)] ∧ after = reached := by
  cases ran
  exact ⟨rfl,rfl⟩

protected def declaredCall : Call := {call with range := .symbol "Unrelated"}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (declaredCall)
protected abbrev refusal := Instruction (environment .noReduce) (Parent := Nat) .ready (fun _ => casts) depth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (refusal)
protected def refusalEntry := enterTypedEvalc (environment .noReduce) site site.typeContext start scope declaredCall
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (refusalEntry)
private def refusalFrame := prepareTypedRange (.int 0) (environment .noReduce).rangeReturnToken start.names scope declaredCall
private def refusalCursor := refusalFrame.cursor declaredCall (.int 0) start.sharedScopes.length
private def refusalDemand := ReturnDemand.ofCall declaredCall declaredCall.range
protected def refusalReached : State := afterGrounded refusalEntry.state reached.ambient (.terminal (.ofAtom Atom.notReducible))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (refusalReached)
private def refusedValue := Value.ofAtom Atom.notReducible

/-- The reached primitive receives the materialized operand. Its refusal
restores the reduced invocation (not the materialized input), keeps the
world change, and never enters the unrelated result demand. -/
theorem typed_native_refusal_restores_the_reduced_call :
    Relation.ReflTransGen (SourceStep refusal) (pending start (.invoke site declaredCall))
      (finished refusalReached (.raw (operand,retained))) := by
  have read : (environment .noReduce).groundedAt refusalEntry.state refusalEntry.lookup declaredCall
      depth .materialized .emitted (.terminal (.ofAtom Atom.notReducible)) reached.ambient := by
    apply (HERawGroundedInvocation.reached_source_entry_exact baseEnvironment (execute .noReduce)
      refusalEntry.state refusalEntry.lookup declaredCall depth .materialized .emitted
      (.terminal (.ofAtom Atom.notReducible)) reached.ambient).mpr
    exact ⟨rfl,rfl,rfl,.active,operator,[bound],.noReduce,exact_input,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  have safe : ¬IsErrorRel declaredCall.reduced.erase := by
    simp [declaredCall,call,evalCall,operand,Value.erase,IsErrorRel]
  have issued : refusal (.invoke site declaredCall) start
      [.pending (.functionValue refusalEntry.site refusalDemand refusalCursor refusedValue retained)] refusalReached :=
    Instruction.groundedPlain (site := site) (call := declaredCall) (receiver := .typed) (targetSpace := .current)
      (before := start) (entered := refusalEntry) safe rfl read rfl
  have project : refusal (.functionValue refusalEntry.site refusalDemand refusalCursor refusedValue retained) refusalReached
      [.pending (.functionChild refusalEntry.site refusalDemand refusalCursor refusedValue retained)] refusalReached :=
    Instruction.functionValue (schedule := ⟨scope,[]⟩) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  let stop : HERawRangeContinuation.Resumption := ⟨⟨operand,refusedValue,.ofAtom declaredCall.range,.int 0⟩,
    refusalFrame.allocation.names.returned,(environment .noReduce).rangeReturnToken⟩
  let layout := stop.layout refusalFrame.saved.scope refusalFrame.saved.scope
  have decoded : HERawRangeContinuation.reachedReadback refusalFrame.saved refusalReached.sharedScopes
      start.sharedScopes.length refusedValue = some (stop,layout) := by dsimp only [stop,layout]; cbv
  have resumed : refusal (.functionChild refusalEntry.site refusalDemand refusalCursor refusedValue retained) refusalReached
      [.pending (.rangeReadback refusalEntry.site layout.shortcutWord operand retained)] refusalReached :=
    .rangeDone rfl rfl (resume_range_exact.mpr ⟨stop,layout,decoded,rfl,prepare_stopped_range (by dsimp only [stop]; cbv)⟩)
  have readback : Relation.ReflTransGen (SourceStep refusal)
      (pending refusalReached (.rangeReadback refusalEntry.site layout.shortcutWord operand retained))
      (pending refusalReached (.returnValue refusalEntry.site operand retained)) :=
    fixed_raw_range_readback_at_suffix [] [] (by dsimp only [layout,stop]; cbv)
  have exited : refusal (.returnValue refusalEntry.site operand retained) refusalReached
      [.finished (.raw (operand,retained))] refusalReached :=
    Instruction.returnValue (schedule := ⟨scope,[]⟩) rfl ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  exact ((((Relation.ReflTransGen.single (SourceStep.pop (waiting := []) (past := []) issued)).tail
    (SourceStep.pop (waiting := []) (past := []) project)).tail
    (SourceStep.pop (waiting := []) (past := []) resumed)).trans readback).tail (SourceStep.pop (waiting := []) (past := []) exited)

theorem runtime_fault_keeps_the_materialized_subject :
    HERawGroundedInvocation.capture RawBindingReconciliation.structural call.input retained depth (.runtimeError "native failure") =
      some (.terminal (.expression .active [.symbol "Error",input,.symbol "native failure"])) := by
  rw [exact_input]
  rfl

theorem a_grounded_fault_keeps_the_materialized_subject_mark :
    let written : Value := .expression .active [.grounded operator,.expression .held [.symbol "saved"]]
    let observed : Value := .expression .active [.symbol "Error",written,.symbol "native failure"]
    HERawGroundedInvocation.capture RawBindingReconciliation.structural written [] depth (.runtimeError "native failure") =
      some (.terminal observed) ∧
    Value.ofAtom (Atom.error written.erase (.symbol "native failure")) ≠ observed := by
  refine ⟨rfl,?_⟩
  intro altered
  cbv at altered
  cases altered

protected def readyType : Atom := .symbol "Ready"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (readyType)
protected def staleType : Atom := .symbol "Stale"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (staleType)
protected def changedCall : Call := {call with range := readyType}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (changedCall)
protected def completedReply : HERawGroundedInvocation.PrimitiveReply := .ok [(result,none)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (completedReply)
protected def effectfulEnv : Environment Unit Nat :=
  let base := environment completedReply
  {base with dispatch := {base.dispatch with valueProvenance := fun _ _ => .completed}}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (effectfulEnv)

protected def typesAt (world : Nat) : HEImportedSymbolTypes.Snapshot :=
  let declarations := Space.ofList [.expression [.symbol ":",result.erase,if world = 0 then staleType else readyType]]
  ⟨⟨⟨declarations,[]⟩,fun _ => .ofList []⟩,1⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (typesAt)

protected def changing : CastReads Nat := {casts with snapshot := fun world => (typesAt world).read, execution := none}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (changing)
protected def changedDemand := ReturnDemand.ofCall changedCall changedCall.range
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (changedDemand)
protected def castRequest := changedDemand.request scope result incoming
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (castRequest)
protected def effectReached : State := afterGrounded start reached.ambient (.occurrences [(result,retained)])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (effectReached)
protected def checkedWorld (world : Nat) (names : TypeReadSupply.Supply) :=
  (run (typesAt world).read (HEPullRawCast.plan changing.source changing.bounds castRequest 24 names)).answer.2
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (checkedWorld)
protected def checked : State := {effectReached with names := checkedWorld 1 effectReached.names}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (checked)
protected def failure : Value := .ofAtom (mkError result.erase (.badType readyType staleType))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (failure)

private theorem updated_read : HEPullRawCast.Read (typesAt 1).read changing.source changing.bounds
    castRequest effectReached.names checked.names [(result,incoming)] := by
  apply (HEPullRawCast.read_exact ..).mpr
  exact ⟨24,.selected (.matched readyType incoming []),by cbv,rfl⟩

private theorem original_read : HEPullRawCast.Read (typesAt 0).read changing.source changing.bounds
    castRequest start.names (checkedWorld 0 start.names) [(failure,incoming)] := by
  apply (HEPullRawCast.read_exact ..).mpr
  exact ⟨24,.exhausted [staleType],by cbv,rfl⟩

theorem the_result_cast_does_not_reuse_the_old_world (names : TypeReadSupply.Supply) :
    ¬ HEPullRawCast.Read (typesAt 1).read changing.source changing.bounds
      castRequest effectReached.names names [(failure,incoming)] := by
  intro stale
  have same := (HEPullRawCast.read_unique updated_read stale).1
  change [(result,incoming)] = [(failure,incoming)] at same
  have values := congrArg Prod.fst (List.singleton_inj.mp same)
  simp [result, HELiveRawGroundedControls.failure, mkError, Atom.error, Value.ofAtom] at values

protected abbrev withEffects := Instruction effectfulEnv (Parent := Nat) .ready (fun _ => changing) depth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls (withEffects)

/-- The source reads the return type after the grounded world change,
even for a producer-completed value that must not be reinterpreted. -/
theorem a_grounded_change_is_visible_to_its_completed_result_cast :
    Relation.ReflTransGen (SourceStep withEffects) (pending start (.invoke site changedCall))
      (finished checked (.raw (result,retained))) ∧
      HEPullRawCast.Read (typesAt 0).read changing.source changing.bounds
        castRequest start.names (checkedWorld 0 start.names) [(failure,incoming)] := by
  refine ⟨?_,original_read⟩
  have served : effectfulEnv.groundedAt start site.label changedCall
      depth .materialized .completed (.occurrences [(result,retained)]) reached.ambient := by
    refine ⟨rfl,operator,[stored],completedReply,?_,rfl,rfl,rfl,?_,?_⟩
    · have actual : changedCall.input = input := exact_input
      rw [actual]
      simp [input,bound,Value.erase,Value.erase_ofAtom]
    · exact ⟨.active,operator,[bound],exact_input,rfl,rfl,rfl,rfl⟩
    · cbv
  have safe : ¬IsErrorRel changedCall.reduced.erase := by simp [changedCall,call,evalCall,operand,Value.erase,IsErrorRel]
  have invoked : withEffects (.invoke site changedCall) start
      [.pending (.nativeOccurrence site .typed changedCall .materialized .completed (result,retained))] effectReached :=
    Instruction.groundedPlain (env := effectfulEnv) (policy := .ready) (casts := fun _ => changing) (bounds := depth)
      (site := site) (call := changedCall) (receiver := .typed) (targetSpace := .current) (before := start)
      (entered := ⟨site,.typed,start,site.typeContext⟩) safe rfl served rfl
  have value : withEffects (.nativeOccurrence site .typed changedCall .materialized .completed (result,retained)) effectReached
      [.pending (.produced site .typed changedDemand .completed result retained)] effectReached := by
    have raw := Instruction.nativeOccurrence (env := effectfulEnv) (policy := Policy.ready) (casts := fun _ => changing)
      (bounds := depth) (site := site) (receiver := .typed) (call := changedCall) (before := effectReached)
      (mode := .materialized) (provenance := .completed) (reply := (result,retained))
    change withEffects (.nativeOccurrence site .typed changedCall .materialized .completed (result,retained)) effectReached
      [.pending (.produced site .typed changedDemand .completed
        (HERawGroundedInvocation.readValue .materialized retained result) retained)] effectReached at raw
    rw [show HERawGroundedInvocation.readValue .materialized retained result = result by cbv] at raw
    exact raw
  have needsCast : ¬CompletedNativeKeepRel result.erase changedCall.range := by
    simp [CompletedNativeKeepRel, IsEmptyOrErrorRel, IsErrorRel, changedCall, readyType, result, Value.erase,
      Spec.Eval.metaTypeRel_iff, getMetaType, Atom.empty, Atom.undefinedType, Atom.atomType, Atom.symbolType, Atom.variableType]
  have read : withEffects (.produced site .typed changedDemand .completed result retained) effectReached
      [.pending (.castReturn site (result,incoming))] checked :=
    Instruction.completedCast (env := effectfulEnv) (policy := Policy.ready) (casts := fun _ => changing) (bounds := depth)
      (site := site) (before := effectReached) (record := incoming) (visible := scope) (word := [(result,incoming)])
      (reached := checked.names) needsCast rfl incoming_classes updated_read
  have exited : withEffects (.castReturn site (result,incoming)) checked [.finished (.raw (result,retained))] checked :=
    Instruction.finishCast (schedule := ⟨scope,[]⟩) rfl incoming_classes
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  exact (((Relation.ReflTransGen.single (SourceStep.pop (waiting := []) (past := []) invoked)).tail
    (SourceStep.pop (waiting := []) (past := []) value)).tail
    (SourceStep.pop (waiting := []) (past := []) read)).tail (SourceStep.pop (waiting := []) (past := []) exited)

#print axioms a_native_patch_keeps_a_cyclic_occurrence
#print axioms the_ordinary_source_does_not_use_the_completed_result_protocol
#print axioms a_patch_can_compare_in_the_world_reached_by_the_primitive
#print axioms the_reached_native_record_has_no_finite_model
#print axioms no_patch_preserves_a_marked_stored_child
#print axioms a_nonempty_patch_preserves_both_annotated_payloads
#print axioms an_unfinished_native_merge_is_not_a_completed_empty_result
#print axioms a_completed_incompatible_patch_makes_empty_not_refusal
#print axioms equal_native_occurrences_keep_their_positions
#print axioms nested_grounded_result_uses_the_actual_function_receiver
#print axioms nested_grounded_result_publishes_on_transform
#print axioms nested_grounded_result_recovers_completed_source_evaluation
#print axioms the_complete_native_call_recovers_the_reached_continuation
#print axioms completed_function_syntax_remains_data
#print axioms typed_native_refusal_restores_the_reduced_call
#print axioms runtime_fault_keeps_the_materialized_subject
#print axioms a_grounded_fault_keeps_the_materialized_subject_mark
#print axioms the_result_cast_does_not_reuse_the_old_world
#print axioms a_grounded_change_is_visible_to_its_completed_result_cast

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls
