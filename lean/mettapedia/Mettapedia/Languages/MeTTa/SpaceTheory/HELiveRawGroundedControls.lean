import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# Raw grounded outcomes at their reached receiver

A minimal eval calls a grounded operation with an actual read operand.
The operation changes the world and returns a variable with a binding
patch. That variable reads as a function, which executes on the existing
body stack and returns through the suspended outer chain. The caller's
cyclic class survives the native merge, the body, and publication.
-/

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

private def slot := "payload"
private def loop := "cycle"
private def code := "producer"
private def key := "answer"
private def scope : List String := [slot,loop]
private def stored : Atom := .symbol "stored"
private def cyclic : Atom := .expression [.symbol "Loop", .var loop]
private def bound : Value := .ofAtom stored
private def looping : Value := .ofAtom cyclic
private def result : Value := .symbol "accepted"
private def body : Value := .expression .active [.symbol "return",result]
private def function : Value := .expression .active [.symbol "function",body]
private def operator : GroundedValue := .custom "host" "produce"
private def operand : Value := .expression .active [.grounded operator,.var slot]
private def input : Value := .expression .active [.grounded operator,bound]

private def incoming := (Bindings.empty.assign slot stored).assign loop cyclic
private def patch := Bindings.empty.assign code function.erase
private def merged := (patch.assign slot stored).assign loop cyclic
private def retained : RawBindingScopeExit.Frame := [⟨[slot],slot,some bound⟩,⟨[loop],loop,some looping⟩]
private def expanded : RawBindingScopeExit.Frame := ⟨[code],code,some function⟩ :: retained
private def primitive : GroundedResult Value := .ok [(.var code,patch)]
private def choice : HERawGroundedInvocation.Outcome := .occurrences [(.var code,some merged)]
private def depth := 10

private def environment (answer : GroundedResult Value) : WorldEnvironment Unit Nat where
  view _ _ := .ofList []
  services := {
    contextPayload := fun _ => .int 0
    nativeCall := fun _ _ _ _ _ _ _ _ => False
    groundedCall := fun _ world value outcome reached =>
      value = input ∧ outcome = answer ∧ reached = world + 1 }
  dispatch := {
    executable := fun value => value = .grounded operator
    outcome := fun _ _ _ => False
    bindingMode := fun _ _ => .materialized
    valueProvenance := fun _ _ => .emitted }
  lookup := scopedLookup

private def env := environment primitive

private def visible : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨.ofList [],[]⟩,fun _ => .ofList []⟩,1⟩
private def casts : CastReads Nat := ⟨TypeSubst,HEImportedPullControls.source,⟨8,10⟩,fun _ => visible.read⟩
private def root : Value := .expression .active [.symbol "outer"]
private def demand : ReturnDemand := ⟨root.erase,root,Atom.atomType,[]⟩
private def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
private def site : Site Unit Nat :=
  ⟨0,.head ⟨⟨[],scope,.active,.symbol "outer",[],Atom.undefinedType⟩,signature⟩,(),[],[],none⟩
private def template : Value := .expression .active [.symbol "return",.var key]
private def chain : Chain := ⟨key,template,scope⟩
private def outer : Cursor := ⟨.expression .active [.symbol "eval",operand],scope,[chain],.functionResult⟩
private def call := evalCall demand outer operand retained
private def waiting : Receiver := .minimal demand outer []
private def innerScope := scope ++ waiting.localScope ++ atomVariables call.input.erase
private def inner : Cursor := ⟨body,innerScope,[],.functionResult⟩
private def innerDemand := ReturnDemand.ofCall call call.range
private def next : Cursor := ⟨body,scope ++ scope,[],.functionResult⟩
private def parents : FunctionParents := [(demand,outer)]
private def start : Session Nat Nat := ⟨0,⟨[],0⟩,fun _ => some scope,[]⟩
private def reached : Session Nat Nat := {start with ambient := 1}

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

private theorem merge_word : evalMatch depth (.merge patch incoming) = [merged] := by cbv
private theorem merge_covered : matchCovered depth (.merge patch incoming) = true := by cbv

theorem a_native_patch_keeps_a_cyclic_occurrence :
    HERawGroundedInvocation.capture input incoming depth primitive = some choice ∧ merged.hasLoop = true := by
  constructor
  · apply (HERawGroundedInvocation.completed_ok_exact ..).mpr
    have patchNonempty : patch ≠ Bindings.empty := by intro same; cases congrArg Bindings.assignments same
    have incomingNonempty : incoming ≠ Bindings.empty := by intro same; cases congrArg Bindings.assignments same
    simp [HERawGroundedInvocation.prepare, HERawGroundedInvocation.prepareOne, patchNonempty, incomingNonempty,
      Mettapedia.Machines.ReadOnlyQuery.flatTraverse, Mettapedia.Machines.ReadOnlyQuery.run_bind,
      Mettapedia.Machines.ReadOnlyQuery.run_map, Mettapedia.Machines.ReadOnlyQuery.run, MatchDepth.queryCovered,
      merge_word, merge_covered, HERawGroundedInvocation.completedWord, choice]
  · cbv

theorem the_reached_native_record_has_no_finite_model :
    ¬ ∃ valuation : String → Atom, TypeBindingSatisfied valuation merged := by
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

private theorem native_read : HERawGroundedInvocation.Enter env site.label start.ambient call
    depth .materialized .emitted choice reached.ambient := by
  refine ⟨rfl, operator,[stored],primitive,incoming,?_,rfl,rfl,rfl,?_,fun _ => incoming_classes,?_⟩
  · rw [exact_input]
    simp [input,bound,Value.erase,Value.erase_ofAtom]
  · exact ⟨exact_input,rfl,rfl⟩
  · rw [exact_input]
    exact a_native_patch_keeps_a_cyclic_occurrence.1

private theorem reads_function :
    HERawGroundedInvocation.readValue .materialized expanded (.var code) = function := by cbv

theorem no_patch_preserves_a_marked_stored_child :
    let held : Value := .expression .held [.symbol "payload"]
    let frame : RawBindingScopeExit.Frame := [⟨[slot],slot,some held⟩]
    HERawGroundedInvocation.Reached frame none frame ∧
      HERawGroundedInvocation.readValue .materialized frame (.expression .held [.symbol "wrap",.var slot]) =
        .expression .active [.symbol "wrap",held] := by
  exact ⟨.original,by cbv⟩

theorem an_unfinished_native_merge_is_not_a_completed_empty_result :
    HERawGroundedInvocation.capture input incoming 0 primitive = none := by cbv

theorem a_completed_incompatible_patch_makes_empty_not_refusal :
    let rejected := GroundedResult.ok [(result,Bindings.empty.assign slot (.symbol "different"))]
    HERawGroundedInvocation.capture input incoming depth rejected = some (.terminal (.ofAtom Atom.empty)) := by cbv

theorem equal_native_occurrences_keep_their_positions :
    let replies := [(result,Bindings.empty),(result,Bindings.empty),(.symbol "last",Bindings.empty)]
    HERawGroundedInvocation.capture input incoming 0 (.ok replies) =
      some (.occurrences [(result,none),(result,none),(.symbol "last",none)]) := by cbv

private abbrev State := Session Nat Nat
private abbrev Task := Work Unit Nat
private abbrev Configuration := Source State Task Answer
private abbrev instruction : ScheduledAlternatives.Instruction State Task Answer := Instruction env .ready (fun _ => casts) depth
private abbrev Step := SourceStep instruction
private abbrev Path := Relation.ReflTransGen Step

private def pending (state : State) (work : Task) : Configuration := ⟨state,[work],[]⟩
private def finished (state : State) (result : Answer) : Configuration := ⟨state,[],[result]⟩

private theorem enqueue {before after : State} {work job : Task}
    (ran : instruction work before [.pending job] after) : Step (pending before work) (pending after job) :=
  SourceStep.pop (waiting := []) (past := []) ran

private theorem publish {before after : State} {work : Task} {result : Answer}
    (ran : instruction work before [.finished result] after) : Step (pending before work) (finished after result) :=
  SourceStep.pop (waiting := []) (past := []) ran

private def candidate : Task := .nativeOccurrence site waiting call .materialized .emitted (.var code,some merged)
private def sent : Task := .produced site waiting innerDemand .emitted function expanded

theorem nested_grounded_result_uses_the_actual_function_receiver :
    Path (pending start (.functionBody site demand outer retained))
      (finished reached (.raw (result,retained))) := by
  have openedEval : Step (pending start (.functionBody site demand outer retained))
      (pending start (.invoke site call waiting)) := enqueue (Instruction.functionInvoke .eval)
  have invoked : Step (pending start (.invoke site call waiting)) (pending reached candidate) :=
    enqueue (Instruction.grounded (env := env) (policy := Policy.ready) (casts := fun _ => casts) (bounds := depth)
      (site := site) (receiver := waiting) (targetSpace := .current) (before := start) True.intro native_read)
  have delivered : Step (pending reached candidate) (pending reached sent) := by
    have raw := Instruction.nativeOccurrence (env := env) (policy := Policy.ready) (casts := fun _ => casts) (bounds := depth)
      (site := site) (receiver := waiting) (call := call) (before := reached) (mode := .materialized)
      (provenance := .emitted) (reply := (.var code,some merged)) (.merged merged_classes)
    change instruction candidate reached
      [.pending (.produced site waiting innerDemand .emitted (HERawGroundedInvocation.readValue .materialized expanded (.var code))
        expanded)] reached at raw
    rw [reads_function] at raw
    exact enqueue raw
  have started : Step (pending reached sent) (pending reached (.functionBody site innerDemand inner retained parents)) := by
    have opened := Instruction.emittedFunction (env := env) (policy := Policy.ready) (casts := fun _ => casts) (bounds := depth)
      (site := site) (receiver := waiting) (demand := innerDemand) (before := reached) (value := function) (frame := expanded)
      (visible := scope) (status := .active) (bodyStatus := .active) (children := [.symbol "return",result])
      (cursor := inner) (schedule := ⟨[code,slot,loop],[⟨code,[]⟩]⟩) (leaf := body) (kept := retained)
      rfl rfl (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
    exact enqueue opened
  have terminal : Step (pending reached (.functionBody site innerDemand inner retained parents))
      (pending reached (.functionChild site innerDemand inner body retained parents)) :=
    enqueue (Instruction.bodyTerminal (schedule := ⟨scope,[]⟩) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have rejoined : Step (pending reached (.functionChild site innerDemand inner body retained parents))
      (pending reached (.functionValue site demand outer result retained)) :=
    enqueue (Instruction.functionDoneInside rfl rfl (HERawFunctionFrames.complete_returns_without_reading_again _ _ _))
  have projected : Step (pending reached (.functionValue site demand outer result retained))
      (pending reached (.functionChild site demand outer result retained)) :=
    enqueue (Instruction.functionValue (schedule := ⟨scope,[]⟩) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have installed : Step (pending reached (.functionChild site demand outer result retained))
      (pending reached (.functionBody site demand next retained)) :=
    enqueue (Instruction.chainNext (chain := chain) (remaining := []) rfl (by cbv))
  have stopped : Step (pending reached (.functionBody site demand next retained))
      (pending reached (.functionChild site demand next body retained)) :=
    enqueue (Instruction.bodyTerminal (schedule := ⟨scope,[]⟩) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)))
  have returned : Step (pending reached (.functionChild site demand next body retained))
      (pending reached (.returned site demand result retained)) :=
    enqueue (Instruction.functionDone rfl rfl (HERawFunctionFrames.complete_returns_without_reading_again _ _ _))
  have range : Step (pending reached (.returned site demand result retained))
      (pending reached (.entry site demand result retained)) := by
    have moved := Instruction.projectReturn (env := env) (policy := .ready) (casts := fun _ => casts) (bounds := depth)
      (site := site) (demand := demand) (value := result) (frame := retained) (before := reached)
      (visible := scope) (schedule := ⟨scope,[]⟩) (projected := result) (kept := retained) rfl
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
    have resumed : afterReturn site demand result retained = [.pending (.entry site demand result retained)] := by cbv
    rw [resumed] at moved
    exact enqueue moved
  have reports : Step (pending reached (.entry site demand result retained)) (finished reached (.raw (result,retained))) := by
    apply publish
    apply Instruction.deliver
    simp only [result, demand, Value.status, Value.erase]
    exact .pass (by simp [IsEmptyOrErrorRel,IsErrorRel,Atom.empty]) (.symbol "accepted") (.inl rfl)
  exact (((((((((((Relation.ReflTransGen.single openedEval).tail invoked).tail delivered).tail started).tail terminal).tail rejoined).tail
    projected).tail installed).tail stopped).tail returned).tail range).tail reports

theorem nested_grounded_result_publishes_on_transform :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit instruction)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending start (.functionBody site demand outer retained))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit (finished reached (.raw (result,retained)))) ∧
      observePath (publication (ScheduledAlternatives.machine Unit instruction)) path = [.raw (result,retained)] :=
  ScheduledAlternatives.source_run_fires Unit nested_grounded_result_uses_the_actual_function_receiver

theorem completed_function_syntax_remains_data {after : State} {word : List (Offer Task Answer)}
    (ran : instruction (.produced site waiting innerDemand .completed function expanded) reached word after) :
    word = [.pending (.functionValue site demand outer function expanded)] ∧ after = reached := by
  cases ran
  exact ⟨rfl,rfl⟩

private def declaredCall : Call := {call with range := .symbol "Unrelated"}
private abbrev refusal := Instruction (environment .noReduce) (Parent := Nat) .ready (fun _ => casts) depth

/-- The reached primitive receives the materialized operand. Its refusal
restores the reduced invocation (not the materialized input), keeps the
world change, and never enters the unrelated result demand. -/
theorem typed_native_refusal_restores_the_reduced_call :
    Relation.ReflTransGen (SourceStep refusal) (pending start (.invoke site declaredCall))
      (finished reached (.raw (operand,retained))) := by
  have read : HERawGroundedInvocation.Enter (environment .noReduce) site.label start.ambient declaredCall
      depth .materialized .emitted (.terminal (.ofAtom Atom.notReducible)) reached.ambient := by
    refine ⟨rfl,operator,[stored],.noReduce,Bindings.empty,?_,rfl,rfl,rfl,?_,?_ ,rfl⟩
    · have actual : declaredCall.input = input := exact_input
      rw [actual]
      simp [input,bound,Value.erase,Value.erase_ofAtom]
    · exact ⟨exact_input,rfl,rfl⟩
    · rintro ⟨_,_,_,impossible,_,_⟩
      cases impossible
  have safe : ¬IsErrorRel declaredCall.reduced.erase := by
    simp [declaredCall,call,evalCall,operand,Value.erase,IsErrorRel]
  have refused := Instruction.grounded (env := environment .noReduce) (policy := Policy.ready) (casts := fun _ => casts)
    (site := site) (receiver := .typed) (targetSpace := .current) (before := start) safe read
  have restore : refusal (.invoke site declaredCall) start [.pending (.returnValue site operand retained)] reached := by
    change Instruction (environment .noReduce) Policy.ready (fun _ => casts) depth (.invoke site declaredCall) start
      [.pending (.returnValue site declaredCall.reduced declaredCall.frame)] {start with ambient := reached.ambient}
    simpa only [nativeOffers, terminalResult, Value.erase_ofAtom, if_true] using refused
  have exited : refusal (.returnValue site operand retained) reached [.finished (.raw (operand,retained))] reached :=
    Instruction.returnValue (schedule := ⟨scope,[]⟩) rfl ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  exact (Relation.ReflTransGen.single (SourceStep.pop (waiting := []) (past := []) restore)).tail
    (SourceStep.pop (waiting := []) (past := []) exited)

theorem runtime_fault_keeps_the_materialized_subject :
    HERawGroundedInvocation.capture call.input incoming depth (.runtimeError "native failure") =
      some (.terminal (.ofAtom (Atom.error input.erase (.symbol "native failure")))) := by
  rw [exact_input]
  rfl

private def readyType : Atom := .symbol "Ready"
private def staleType : Atom := .symbol "Stale"
private def changedCall : Call := {call with range := readyType}
private def completedReply : GroundedResult Value := .ok [(result,Bindings.empty)]
private def effectfulEnv : WorldEnvironment Unit Nat :=
  let base := environment completedReply
  {base with dispatch := {base.dispatch with valueProvenance := fun _ _ => .completed}}

private def typesAt (world : Nat) : HEImportedSymbolTypes.Snapshot :=
  let declarations := Space.ofList [.expression [.symbol ":",result.erase,if world = 0 then staleType else readyType]]
  ⟨⟨⟨declarations,[]⟩,fun _ => .ofList []⟩,1⟩

private def changing : CastReads Nat := {casts with snapshot := fun world => (typesAt world).read}
private def changedDemand := ReturnDemand.ofCall changedCall changedCall.range
private def castRequest := changedDemand.request scope result incoming
private def checkedWorld (world : Nat) :=
  (run (typesAt world).read (HEPullRawCast.plan changing.source changing.bounds castRequest 24 start.names)).answer.2
private def checked : State := {reached with names := checkedWorld 1}
private def failure : Value := .ofAtom (mkError result.erase (.badType readyType staleType))

private theorem updated_read : HEPullRawCast.Read (typesAt 1).read changing.source changing.bounds
    castRequest reached.names checked.names [(result,incoming)] := by
  apply (HEPullRawCast.read_exact ..).mpr
  exact ⟨24,.selected (.matched readyType incoming []),by cbv,rfl⟩

private theorem original_read : HEPullRawCast.Read (typesAt 0).read changing.source changing.bounds
    castRequest start.names (checkedWorld 0) [(failure,incoming)] := by
  apply (HEPullRawCast.read_exact ..).mpr
  exact ⟨24,.exhausted [staleType],by cbv,rfl⟩

theorem the_result_cast_does_not_reuse_the_old_world (names : TypeReadSupply.Supply) :
    ¬ HEPullRawCast.Read (typesAt 1).read changing.source changing.bounds
      castRequest reached.names names [(failure,incoming)] := by
  intro stale
  have same := (HEPullRawCast.read_unique updated_read stale).1
  change [(result,incoming)] = [(failure,incoming)] at same
  have values := congrArg Prod.fst (List.singleton_inj.mp same)
  simp [result, failure, mkError, Atom.error, Value.ofAtom] at values

private abbrev withEffects := Instruction effectfulEnv (Parent := Nat) .ready (fun _ => changing) depth

/-- The source reads the return type after the grounded world change,
even for a producer-completed value that must not be reinterpreted. -/
theorem a_grounded_change_is_visible_to_its_completed_result_cast :
    Relation.ReflTransGen (SourceStep withEffects) (pending start (.invoke site changedCall))
      (finished checked (.raw (result,retained))) ∧
      HEPullRawCast.Read (typesAt 0).read changing.source changing.bounds
        castRequest start.names (checkedWorld 0) [(failure,incoming)] := by
  refine ⟨?_,original_read⟩
  have served : HERawGroundedInvocation.Enter effectfulEnv site.label start.ambient changedCall
      depth .materialized .completed (.occurrences [(result,none)]) reached.ambient := by
    refine ⟨rfl,operator,[stored],completedReply,incoming,?_,rfl,rfl,rfl,?_,fun _ => incoming_classes,?_⟩
    · have actual : changedCall.input = input := exact_input
      rw [actual]
      simp [input,bound,Value.erase,Value.erase_ofAtom]
    · exact ⟨exact_input,rfl,rfl⟩
    · cbv
  have safe : ¬IsErrorRel changedCall.reduced.erase := by simp [changedCall,call,evalCall,operand,Value.erase,IsErrorRel]
  have invoked : withEffects (.invoke site changedCall) start
      [.pending (.nativeOccurrence site .typed changedCall .materialized .completed (result,none))] reached :=
    Instruction.grounded (site := site) (receiver := .typed) (targetSpace := .current) (before := start) safe served
  have value : withEffects (.nativeOccurrence site .typed changedCall .materialized .completed (result,none)) reached
      [.pending (.produced site .typed changedDemand .completed result retained)] reached := by
    have raw := Instruction.nativeOccurrence (env := effectfulEnv) (policy := Policy.ready) (casts := fun _ => changing)
      (bounds := depth) (site := site) (receiver := .typed) (call := changedCall) (before := reached)
      (mode := .materialized) (provenance := .completed) (reply := (result,none)) .original
    change withEffects (.nativeOccurrence site .typed changedCall .materialized .completed (result,none)) reached
      [.pending (.produced site .typed changedDemand .completed
        (HERawGroundedInvocation.readValue .materialized retained result) retained)] reached at raw
    rw [show HERawGroundedInvocation.readValue .materialized retained result = result by cbv] at raw
    exact raw
  have needsCast : ¬CompletedNativeKeepRel result.erase changedCall.range := by
    simp [CompletedNativeKeepRel, IsEmptyOrErrorRel, IsErrorRel, changedCall, readyType, result, Value.erase,
      Spec.Eval.metaTypeRel_iff, getMetaType, Atom.empty, Atom.undefinedType, Atom.atomType, Atom.symbolType, Atom.variableType]
  have read : withEffects (.produced site .typed changedDemand .completed result retained) reached
      [.pending (.castReturn site (result,incoming))] checked :=
    Instruction.completedCast (env := effectfulEnv) (policy := Policy.ready) (casts := fun _ => changing) (bounds := depth)
      (site := site) (before := reached) (record := incoming) (visible := scope) (word := [(result,incoming)])
      (reached := checked.names) needsCast rfl incoming_classes updated_read
  have exited : withEffects (.castReturn site (result,incoming)) checked [.finished (.raw (result,retained))] checked :=
    Instruction.finishCast (schedule := ⟨scope,[]⟩) rfl incoming_classes
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  exact (((Relation.ReflTransGen.single (SourceStep.pop (waiting := []) (past := []) invoked)).tail
    (SourceStep.pop (waiting := []) (past := []) value)).tail
    (SourceStep.pop (waiting := []) (past := []) read)).tail (SourceStep.pop (waiting := []) (past := []) exited)

#print axioms a_native_patch_keeps_a_cyclic_occurrence
#print axioms the_reached_native_record_has_no_finite_model
#print axioms no_patch_preserves_a_marked_stored_child
#print axioms an_unfinished_native_merge_is_not_a_completed_empty_result
#print axioms a_completed_incompatible_patch_makes_empty_not_refusal
#print axioms equal_native_occurrences_keep_their_positions
#print axioms nested_grounded_result_uses_the_actual_function_receiver
#print axioms nested_grounded_result_publishes_on_transform
#print axioms completed_function_syntax_remains_data
#print axioms typed_native_refusal_restores_the_reduced_call
#print axioms runtime_fault_keeps_the_materialized_subject
#print axioms the_result_cast_does_not_reuse_the_old_world
#print axioms a_grounded_change_is_visible_to_its_completed_result_cast

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedControls
