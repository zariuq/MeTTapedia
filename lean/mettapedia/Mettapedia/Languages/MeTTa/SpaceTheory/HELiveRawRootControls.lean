module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMixedReturns
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedSource
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEmbedded
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawSharedEvalFrames
-- cbv reduces diagnostic string formatting (String/Repr)
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.ToString.Extra

/-!
# Authored HE inputs with no enclosing frame

These runs begin at the source entry with empty bindings. They do not
assume that a chain or a function body has already been installed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (SelectedTypePolicy)
open Spec.Eval.Entry (Value Status)
open Spec.Eval.Completed (scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open HERawTypedPreparation (CastReads)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawFunctionFrames (Cursor WrapperFrame Chain)
open HERawEquationEntry (Call)
open ScheduledAlternatives (Offer Source SourceStep)

protected def env : Environment Unit Nat where
  view _ _ := Space.empty
  services := { contextPayload := fun _ => .custom "Space" "home"
                nativeCall := fun _ _ _ _ _ _ _ _ => False }
  dispatch := { executable := fun _ => False
                outcome := fun _ _ _ => False }
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (env)

protected def typeSource : HEImportedPullApplicability.TypeSource TypeSubst where
  external := fun kind key => .grounded (.custom kind key)
  freshName := "subtype"
  comparisons := .structural (· == ·)
  probes := 2
  matcher := HEInferenceFamilies.Matcher.ofTotal [] (fun frame actual expected => if actual = expected then [frame] else []) TypeSubst.apply
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (typeSource)

protected def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨Space.empty,[]⟩,fun _ => Space.empty⟩,1⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (snapshot)
protected def views : Unit → CastReads Nat := fun _ => ⟨TypeSubst,typeSource,⟨10,10⟩,fun _ => snapshot.read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (views)
protected def depth := 10
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (depth)
protected def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (signature)
protected def site : Site Unit Nat :=
  ⟨0,.head ⟨⟨[],[],.active,.symbol "authored",[],Atom.atomType⟩,signature⟩,(),[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (site)

protected abbrev State := Session Nat Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (State)
protected abbrev Task := Work Unit Nat
protected abbrev Jobs := ExpressionCollection.Job HELiveRawRootControls.Task Atom Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (Jobs)
protected abbrev Conf := Source State Jobs Answer
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (Conf)
protected def initial : State := {ambient := 0, names := ⟨[],0⟩, parentScope := fun _ => none}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (initial)
protected def pending (state : State) (task : HELiveRawRootControls.Task) : Conf := ⟨state,[.ordinary task],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (pending)
protected abbrev machine (theory : Environment Unit Nat) :=
  machineInstruction (Parent := Nat) theory .ready views depth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (machine)
protected abbrev Step (theory : Environment Unit Nat) := SourceStep (machine theory)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (Step)
protected abbrev Path (theory : Environment Unit Nat) := Relation.ReflTransGen (Step theory)

private theorem queued {theory : Environment Unit Nat} {before reached : State} {work next : HELiveRawRootControls.Task}
    (event : Instruction theory .ready views depth work before [.pending next] reached) :
    Step theory (pending before work) (pending reached next) :=
  SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary event)

private theorem publishes {theory : Environment Unit Nat} {before reached : State} {work : HELiveRawRootControls.Task} {answer : Answer}
    (event : Instruction theory .ready views depth work before [.finished answer] reached) :
    Step theory (pending before work) ⟨reached,[],[answer]⟩ :=
  SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary event)

private def unchanged : RawBindingScopeExit.Schedule := ⟨[],[]⟩

private theorem empty_frame_exit (visible : String → Bool) (value : Value) :
    RawBindingScopeExit.Exits [] visible unchanged value value [] := by
  have complete : RawBindingScopeExit.complete [] visible unchanged := by
    simp [RawBindingScopeExit.complete,RawBindingScopeExit.names,unchanged]
  refine .returnToParent complete ?_ (.nil []) .nil
  exact (RawBindingScopeExit.exposes_iff ..).mpr (by
    simp [RawBindingScopeExit.expose,RawBindingScopeExit.departing,RawBindingScopeExit.names,Value.substitute_identity])

protected def functionInput (status : Status) (body : Value) : Value :=
  .expression status [.symbol "function",body]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (functionInput)

private theorem run_direct_function (status bodyStatus : Status) (children : List Value) (result : Value)
    (primitive : HERawFunctionFrames.opening (.expression bodyStatus children) = .primitive)
    (leaf : Spec.Eval.Minimal.embeddedInstruction (Value.expression bodyStatus children).erase = false)
    (finishes : (ReturnDemand.atRoot (functionInput status (.expression bodyStatus children))).complete
      (.expression bodyStatus children) = .returned result) :
    HELiveRawRootControls.Path env (pending initial (.start site (functionInput status (.expression bodyStatus children))))
      ⟨initial,[],[.raw (result,[])]⟩ := by
  let body := Value.expression bodyStatus children
  let input := functionInput status body
  let demand := ReturnDemand.atRoot input
  let outer : Cursor := ⟨(WrapperFrame.function status []).savedAtom,[],[],.root⟩
  let inner : Cursor := ⟨body,[],[],.functionResult status⟩
  let parents : LocalParents := [(demand,outer)]
  let active : BodyActivation := ⟨.pending body,demand,inner,parents⟩
  have installs : HERawFunctionFrames.Installs .throughFunctions [] input []
      ⟨.pending body,[.function status []]⟩ :=
    .descendFunction (status := status) (body := body) rfl rfl (.pending primitive)
  have parsed : installRoot (env.diagnostics.display initial.ambient) input = some active := by
    unfold installRoot
    rw [installs.exact]
    rfl
  have launch : Step env (pending initial (.start site input))
      (pending initial (.functionBody site demand inner [] parents)) :=
    queued (Instruction.start parsed)
  have returned : Step env (pending initial (.functionBody site demand inner [] parents))
      (pending initial (.functionChild site demand inner body [] parents)) :=
    queued (Instruction.bodyTerminal (schedule := unchanged) (body_depth_unbounded ..) leaf (empty_frame_exit [].contains body))
  have leavesFunction : Step env (pending initial (.functionChild site demand inner body [] parents))
      (pending initial (.functionValue site demand outer result [])) :=
    queued (Instruction.frameDoneInside rfl rfl finishes)
  have atPublication : Step env (pending initial (.functionValue site demand outer result []))
      (pending initial (.functionChild site demand outer result [])) :=
    queued ((root_value_step_iff rfl).mpr ⟨rfl,rfl⟩)
  have emits : Step env (pending initial (.functionChild site demand outer result [])) ⟨initial,[],[.raw (result,[])]⟩ :=
    publishes (Instruction.operandDone rfl rfl)
  exact ((((Relation.ReflTransGen.single launch).tail returned).tail leavesFunction).tail atPublication).tail emits

protected def held : Value := .expression .held [.symbol "kept",.expression .held [.symbol "inside"]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (held)
protected def good := functionInput .active (.expression .held [.symbol "return",held])
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (good)
protected def terminal : Value := .expression .held [.symbol "no-explicit-return"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (terminal)
protected def missing := functionInput .active terminal
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (missing)
protected def diagnostic := HERawFunctionFrames.noReturn terminal

theorem direct_function_keeps_the_marked_return :
    HELiveRawRootControls.Path env (pending initial (.start site good)) ⟨initial,[],[.raw (held,[])]⟩ :=
  run_direct_function .active .held [.symbol "return",held] held rfl (by cbv) rfl

theorem parentless_error_names_the_terminal_not_the_input :
    HELiveRawRootControls.Path env (pending initial (.start site missing)) ⟨initial,[],[.raw (HELiveRawRootControls.diagnostic,[])]⟩ ∧
    HELiveRawRootControls.diagnostic ≠ HERawFunctionFrames.noReturn missing := by
  refine ⟨run_direct_function .active .held [.symbol "no-explicit-return"] HELiveRawRootControls.diagnostic rfl (by cbv) (by cbv),?_⟩
  intro same
  have marked := (Value.expression.inj same).2
  have subject := (List.cons.inj (List.cons.inj marked).2).1
  change terminal = missing at subject
  have impossible := (Value.expression.inj subject).1
  cases impossible

protected def bindChild : Value := .expression .held [.symbol "left",.var "shared"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (bindChild)
protected def template : Value := .expression .held [.symbol "pair",.var "result",.var "shared"]
protected def binding : Chain := ⟨"result",HELiveRawRootControls.template,["shared"],.held⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (binding)
protected def chainInput : Value := .expression .held [.symbol "chain",bindChild,.var "result",HELiveRawRootControls.template]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (chainInput)
protected def chainDemand := ReturnDemand.atRoot chainInput
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (chainDemand)
protected def chainBody : Cursor := ⟨bindChild,[],[binding],.root⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (chainBody)
protected def filled := HERawFunctionFrames.fill "result" bindChild HELiveRawRootControls.template
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (filled)
private def templateRoot : Cursor := ⟨filled,[],[],.root⟩

private theorem chain_path :
    HELiveRawRootControls.Path env (pending initial (.start site chainInput)) ⟨initial,[],[.raw (filled,[])]⟩ := by
  have openRoot : installRoot (env.diagnostics.display initial.ambient) chainInput =
      some ⟨.pending bindChild,chainDemand,chainBody,[]⟩ := by cbv
  have launch : Step env (pending initial (.start site chainInput))
      (pending initial (.functionBody site chainDemand chainBody [])) :=
    queued (Instruction.start openRoot)
  have operand : Step env (pending initial (.functionBody site chainDemand chainBody []))
      (pending initial (.functionChild site chainDemand chainBody bindChild [])) :=
    queued (Instruction.bodyTerminal (schedule := unchanged) (body_depth_unbounded ..) (by cbv) (empty_frame_exit ["shared"].contains bindChild))
  have rebuilt : Step env (pending initial (.functionChild site chainDemand chainBody bindChild []))
      (pending initial (.functionBody site chainDemand templateRoot [])) :=
    queued (Instruction.chainNext (chain := binding) (remaining := [])
      (activation := ⟨.pending filled,chainDemand,templateRoot,[]⟩) rfl (by cbv))
  have completes : Step env (pending initial (.functionBody site chainDemand templateRoot []))
      (pending initial (.functionChild site chainDemand templateRoot filled [])) :=
    queued (Instruction.bodyTerminal (schedule := unchanged) (body_depth_unbounded ..) (by cbv) ⟨rfl,rfl⟩)
  have emits : Step env (pending initial (.functionChild site chainDemand templateRoot filled []))
      ⟨initial,[],[.raw (filled,[])]⟩ :=
    publishes (Instruction.operandDone rfl rfl)
  exact ((((Relation.ReflTransGen.single launch).tail operand).tail rebuilt).tail completes).tail emits

theorem direct_chain_reopens_only_the_filled_ancestor :
    HELiveRawRootControls.Path env (pending initial (.start site chainInput)) ⟨initial,[],[.raw (filled,[])]⟩ ∧
    filled = .expression .active [.symbol "pair",bindChild,.var "shared"] := by
  exact ⟨chain_path,by cbv⟩

theorem a_chain_cannot_inherit_into_a_parentless_root :
    ¬ ∃ next shared, reinstallChain (env.diagnostics.display initial.ambient) initial.sharedScopes
        chainBody binding [] bindChild chainDemand [] = some (next,shared) ∧ next.cursor.scope = ["shared"] := by
  rintro ⟨next,shared,started,wrong⟩
  obtain ⟨outside,visible,scope,_⟩ := chain_reinstallation_inherits_at_the_nearest_frame started
  have onlyOutside : outside = [] := Option.some.inj visible.symm
  subst outside
  have empty : next.cursor.scope = [] := scope.trans (by cbv)
  cases empty.symm.trans wrong

theorem authored_chain_fires_and_recovers_its_source_evaluation :
    ExpressionCollection.CompletedCall (Instruction env .ready views depth) expression (Opens .ready env.dispatch)
      initial (.start site chainInput) [.raw (filled,[])] initial := by
  apply (completed_call_firings_iff Unit env .ready views depth initial initial _ [.raw (filled,[])]).mpr
  exact ScheduledAlternatives.source_run_fires Unit chain_path

protected def malformed : Value := .expression .held [.symbol "function",.symbol "not-a-body"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (malformed)
protected def malformedFault := HERawFunctionFrames.WrapperKind.function.diagnostic malformed "(function not-a-body)"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls (malformedFault)
private def malformedRoot : Cursor := ⟨malformed,[],[],.root⟩
private def malformedDemand := ReturnDemand.atRoot malformed

theorem malformed_root_is_the_installers_finished_diagnostic :
    HELiveRawRootControls.Path env (pending initial (.start site malformed)) ⟨initial,[],[.raw (malformedFault,[])]⟩ := by
  have opened : Step env (pending initial (.start site malformed))
      (pending initial (.functionValue site malformedDemand malformedRoot malformedFault [])) :=
    queued (Instruction.start (activation := ⟨.finished malformed malformedFault,malformedDemand,malformedRoot,[]⟩) (by cbv))
  have finished : Step env (pending initial (.functionValue site malformedDemand malformedRoot malformedFault []))
      (pending initial (.functionChild site malformedDemand malformedRoot malformedFault [])) :=
    queued ((root_value_step_iff rfl).mpr ⟨rfl,rfl⟩)
  have emits : Step env (pending initial (.functionChild site malformedDemand malformedRoot malformedFault []))
      ⟨initial,[],[.raw (malformedFault,[])]⟩ :=
    publishes (Instruction.operandDone rfl rfl)
  exact ((Relation.ReflTransGen.single opened).tail finished).tail emits

theorem a_finished_root_keeps_bindings_until_public_readout :
    let frame : RawBindingScopeExit.Frame := [⟨["saved"],"saved",some held⟩]
    let value := Value.var "saved"
    let cursor : Cursor := ⟨value,[],[],.root⟩
    let demand := ReturnDemand.atRoot value
    HELiveRawRootControls.Path env (pending initial (.functionValue site demand cursor value frame))
      ⟨initial,[],[.raw (value,frame)]⟩ ∧
      (HELiveRawPublicReports.presentRaw ["saved"] (value,frame)).1 = held.withStatus .active := by
  dsimp only
  exact ⟨(Relation.ReflTransGen.single (queued ((root_value_step_iff rfl).mpr ⟨rfl,rfl⟩))).tail
    (publishes (Instruction.operandDone rfl rfl)),by cbv⟩

#print axioms direct_function_keeps_the_marked_return
#print axioms parentless_error_names_the_terminal_not_the_input
#print axioms direct_chain_reopens_only_the_filled_ancestor
#print axioms a_chain_cannot_inherit_into_a_parentless_root
#print axioms authored_chain_fires_and_recovers_its_source_evaluation
#print axioms malformed_root_is_the_installers_finished_diagnostic
#print axioms a_finished_root_keeps_bindings_until_public_readout

namespace NativeWord

protected def hook : GroundedValue := .custom "Native" "ordered-root"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (hook)
protected def firstValue : Value := .expression .held [.symbol "first"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (firstValue)
protected def secondValue : Value := .expression .held [.symbol "second"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (secondValue)
protected def lastValue : Value := .expression .held [.symbol "later"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (lastValue)
protected def body : Value := .expression .held [.symbol "return",lastValue]
protected def stored := functionInput .held NativeWord.body
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (stored)
private def renewed := functionInput .active NativeWord.body
protected def patch : RawBindingScopeExit.Frame := [⟨["f"],"f",some stored⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (patch)
protected def input : Value := .expression .active [.grounded hook]
protected def evalInput : Value := .expression .active [.symbol "eval",NativeWord.input]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (evalInput)
protected def root : Cursor := ⟨evalInput,[],[],.root⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (root)
protected def demand := ReturnDemand.atRoot evalInput
protected def receiver : Receiver := .minimal NativeWord.demand root []
protected def call := evalCall NativeWord.demand root NativeWord.input []
protected def reply : HERawGroundedInvocation.PrimitiveReply :=
  .ok [(firstValue,none),(.var "f",some patch),(secondValue,none),(secondValue,none),(.var "f",some patch)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (reply)
protected def outcome : HERawGroundedInvocation.Outcome :=
  .occurrences [(firstValue,[]),(.var "f",patch),(secondValue,[]),(secondValue,[]),(.var "f",patch)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (outcome)
protected def nativeBase : Environment Unit Nat :=
  {env with dispatch := {env.dispatch with executable := fun head => head = .grounded hook}}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (nativeBase)
protected def execute : HERawGroundedInvocation.ExecuteBindings Unit Nat := fun _ world operator operands result next =>
  operator = hook ∧ operands = [] ∧ result = reply ∧ next = world + 1
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (execute)
protected def theory := HERawGroundedInvocation.installExecution nativeBase execute
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (theory)
protected def reached : State :=
  installEvalScopes (afterGrounded initial 1 outcome) NativeWord.call NativeWord.receiver (nativeOffers site NativeWord.receiver NativeWord.call .materialized .emitted outcome)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (reached)
protected def immediate : List Answer := [.raw (firstValue,[]),.raw (secondValue,[]),.raw (secondValue,[])]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (immediate)
protected def reports := immediate ++ [.raw (lastValue,[]),.raw (lastValue,[])]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (reports)
protected def nativeTask : HELiveRawRootControls.Task := .nativeOccurrence site NativeWord.receiver NativeWord.call .materialized .emitted (.var "f",patch)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (nativeTask)
private def callDemand := ReturnDemand.ofCall NativeWord.call NativeWord.call.range
private def openedBody : Cursor := ⟨NativeWord.body,[],[],.functionResult .active⟩
protected def invocationFrame : Cursor :=
  ⟨(WrapperFrame.function .active []).savedAtom,[],[],.callResult NativeWord.call.input initial.sharedScopes.length⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.NativeWord (invocationFrame)
private def retainedRoot : LocalParents := [(NativeWord.demand,root)]
private def returnsHere : LocalParents := (callDemand,invocationFrame) :: retainedRoot
private def bodyTask : HELiveRawRootControls.Task := .functionBody site callDemand openedBody [] returnsHere
private def afterOffers (waiting : List Jobs) (past : List Answer) (work : HELiveRawRootControls.Task) : Conf :=
  ⟨reached,waiting ++ [.ordinary work],past⟩

private theorem queuedAfterOffers {work next : HELiveRawRootControls.Task} (waiting : List Jobs) (past : List Answer)
    (event : Instruction theory .ready views depth work reached [.pending next] reached) :
    Step theory (afterOffers waiting past work) (afterOffers waiting past next) :=
  SourceStep.pop (waiting := waiting) (past := past) (ExpressionCollection.Instruction.ordinary event)

private theorem reads_native_word :
    theory.groundedAt initial () NativeWord.call depth .materialized .emitted outcome reached.ambient :=
  (HERawGroundedInvocation.reached_source_entry_exact nativeBase execute initial () NativeWord.call depth .materialized
    .emitted outcome reached.ambient).mpr
    ⟨rfl,rfl,rfl,.active,hook,[],reply,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,by cbv⟩

private theorem reaches_the_finished_prefix_before_running_a_function :
    HELiveRawRootControls.Path theory (pending initial (.start site evalInput)) (afterOffers [.ordinary bodyTask] immediate bodyTask) := by
  have launch : Step theory (pending initial (.start site evalInput))
      (pending initial (.functionBody site NativeWord.demand root [])) :=
    queued (Instruction.start (activation := ⟨.pending evalInput,NativeWord.demand,root,[]⟩) (by cbv))
  have invokes : Step theory (pending initial (.functionBody site NativeWord.demand root []))
      (pending initial (.invoke site NativeWord.call NativeWord.receiver)) :=
    queued (Instruction.functionInvoke .eval)
  have prepared :
      PreparesEvalWord (theory.diagnostics.display reached.ambient) initial.sharedScopes.length site NativeWord.call NativeWord.receiver
        (nativeOffers site NativeWord.receiver NativeWord.call .materialized .emitted outcome)
        [.finished (.raw (firstValue,[])),.pending bodyTask,.finished (.raw (secondValue,[])),
          .finished (.raw (secondValue,[])),.pending bodyTask] := by
    have exactOffers : nativeOffers site NativeWord.receiver NativeWord.call .materialized .emitted outcome =
        [.finished (.raw (firstValue,[])),.pending nativeTask,.finished (.raw (secondValue,[])),
          .finished (.raw (secondValue,[])),.pending nativeTask] := by cbv
    rw [exactOffers]
    have child : PreparesEvalOffer (theory.diagnostics.display reached.ambient)
        initial.sharedScopes.length site NativeWord.call NativeWord.receiver (.pending nativeTask) (.pending bodyTask) :=
      PreparesEvalOffer.function (value := renewed) (activation := ⟨.pending NativeWord.body,callDemand,openedBody,returnsHere⟩)
        (schedule := ⟨["f"],[⟨"f",[]⟩]⟩) (by cbv) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
    exact .cons (.plain rfl) (.cons child (.cons (.plain rfl) (.cons (.plain rfl) (.cons child .nil))))
  have observed : Instruction theory .ready views depth (.invoke site NativeWord.call NativeWord.receiver) initial
      [.finished (.raw (firstValue,[])),.pending bodyTask,.finished (.raw (secondValue,[])),
        .finished (.raw (secondValue,[])),.pending bodyTask] reached :=
    Instruction.grounded (env := theory) (policy := .ready) (casts := views) (bounds := depth)
      (site := site) (receiver := NativeWord.receiver) (targetSpace := .current) (call := NativeWord.call) (before := initial)
      (entered := ⟨site,NativeWord.receiver,initial,()⟩) True.intro rfl reads_native_word prepared
  have offers : Step theory (pending initial (.invoke site NativeWord.call NativeWord.receiver))
      (afterOffers [.ordinary bodyTask] immediate bodyTask) :=
    SourceStep.pop (waiting := []) (past := []) (ExpressionCollection.Instruction.ordinary observed)
  exact ((Relation.ReflTransGen.single launch).tail invokes).tail offers

private theorem finishes_one_pending_function (waiting : List Jobs) (past : List Answer) :
    HELiveRawRootControls.Path theory (afterOffers waiting past bodyTask) ⟨reached,waiting,past ++ [.raw (lastValue,[])]⟩ := by
  have runsBody : Step theory (afterOffers waiting past bodyTask)
      (afterOffers waiting past (.functionChild site callDemand openedBody NativeWord.body [] returnsHere)) :=
    queuedAfterOffers waiting past (Instruction.bodyTerminal (schedule := unchanged) (body_depth_unbounded ..) (by cbv) (empty_frame_exit [].contains NativeWord.body))
  have returns : Step theory (afterOffers waiting past (.functionChild site callDemand openedBody NativeWord.body [] returnsHere))
      (afterOffers waiting past (.functionValue site callDemand invocationFrame lastValue [] retainedRoot)) :=
    queuedAfterOffers waiting past (Instruction.frameDoneInside rfl rfl
      (ReturnDemand.complete_returns_without_reading_again callDemand .held lastValue))
  have readShared : Step theory (afterOffers waiting past (.functionValue site callDemand invocationFrame lastValue [] retainedRoot))
      (afterOffers waiting past (.functionChild site callDemand invocationFrame lastValue [] retainedRoot)) :=
    queuedAfterOffers waiting past (Instruction.functionValue (schedule := unchanged)
      (exit_through_reached_eval_scope rfl (by cbv) (empty_frame_exit [].contains lastValue)))
  have forward : Step theory (afterOffers waiting past (.functionChild site callDemand invocationFrame lastValue [] retainedRoot))
      (afterOffers waiting past (.functionValue site NativeWord.demand root lastValue [])) :=
    queuedAfterOffers waiting past (Instruction.frameDoneInside rfl rfl rfl)
  have rootReady : Step theory (afterOffers waiting past (.functionValue site NativeWord.demand root lastValue []))
      (afterOffers waiting past (.functionChild site NativeWord.demand root lastValue [])) :=
    queuedAfterOffers waiting past ((root_value_step_iff rfl).mpr ⟨rfl,rfl⟩)
  have emits : Step theory (afterOffers waiting past (.functionChild site NativeWord.demand root lastValue []))
      ⟨reached,waiting,past ++ [.raw (lastValue,[])]⟩ :=
    SourceStep.pop (waiting := waiting) (past := past)
      (ExpressionCollection.Instruction.ordinary (Instruction.operandDone rfl rfl))
  exact (((((Relation.ReflTransGen.single runsBody).tail returns).tail readShared).tail forward).tail rootReady).tail emits

theorem native_root_keeps_order_duplicates_and_the_reached_world :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit (machine theory))) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending initial (.start site evalInput))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit ⟨reached,[],reports⟩) ∧
      observePath (publication (ScheduledAlternatives.machine Unit (machine theory))) path =
        [.raw (firstValue,[]),.raw (secondValue,[]),.raw (secondValue,[]),.raw (lastValue,[]),.raw (lastValue,[])] := by
  have earlier := reaches_the_finished_prefix_before_running_a_function.trans
    (finishes_one_pending_function [.ordinary bodyTask] immediate)
  have last : HELiveRawRootControls.Path theory (afterOffers [] (immediate ++ [.raw (lastValue,[])]) bodyTask) ⟨reached,[],reports⟩ := by
    simpa only [reports,List.append_assoc,List.singleton_append] using
      finishes_one_pending_function [] (immediate ++ [Answer.raw (lastValue,[])])
  exact ScheduledAlternatives.source_run_fires Unit (earlier.trans last)

theorem the_two_pending_functions_use_one_invocation_frame :
    reached.sharedScopes.length = initial.sharedScopes.length + 1 ∧
      invocationFrame.returnScope reached.sharedScopes = some [] := by
  constructor <;> cbv

theorem leaving_the_function_as_a_raw_pending_reply_is_not_preparation :
    ¬ PreparesEvalOffer (theory.diagnostics.display reached.ambient) initial.sharedScopes.length site NativeWord.call NativeWord.receiver
      (.pending nativeTask) (.pending nativeTask) := by
  intro delayed
  have absent := prepared_eval_offer_has_no_late_function delayed
  have ready : offeredFunction (.pending nativeTask) = some (renewed,patch) := by cbv
  rw [ready] at absent
  cases absent

theorem routing_finished_root_results_through_the_lifo_stack_changes_the_word :
    immediate ≠ immediate.reverse := by
  intro same
  have different : firstValue = secondValue :=
    (Prod.mk.inj (Answer.raw.inj (List.cons.inj same).1)).1
  have heads := (List.cons.inj (Value.expression.inj different).2).1
  exact (by decide : ("first" : String) ≠ "second") (Value.symbol.inj heads)

#print axioms native_root_keeps_order_duplicates_and_the_reached_world
#print axioms the_two_pending_functions_use_one_invocation_frame
#print axioms leaving_the_function_as_a_raw_pending_reply_is_not_preparation
#print axioms routing_finished_root_results_through_the_lifo_stack_changes_the_word

end NativeWord

namespace Embedded

protected def body : Value := .expression .held [.symbol "no-explicit-return"]
protected def wrapper := functionInput .held Embedded.body
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.Embedded (wrapper)
protected def evaluates : Value := .expression .held [.symbol "eval",wrapper]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.Embedded (evaluates)
protected def template : Value := .expression .held [.symbol "retained",.var "result"]
protected def chain : Chain := ⟨"result",Embedded.template,[],.held⟩
protected def input : Value := .expression .held [.symbol "chain",evaluates,.var "result",Embedded.template]
def demand := ReturnDemand.atRoot Embedded.input
protected def evalCursor : Cursor := ⟨evaluates,[],[Embedded.chain],.root⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.Embedded (evalCursor)
protected def saved : Cursor :=
  ⟨(WrapperFrame.function .held []).savedAtom,[],[Embedded.chain],.root⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.Embedded (saved)
protected def caller : Value := (WrapperFrame.chain Embedded.chain).savedAtom
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.Embedded (caller)
private def innerDemand : ReturnDemand := {demand with savedParent := some (.fixed caller)}
private def inner : Cursor := ⟨Embedded.body,[],[],.functionResult .held⟩
private def parents : LocalParents := [(demand,saved)]
protected def call := evalCall demand evalCursor wrapper []
protected def receiver : Receiver := .minimal demand evalCursor []
protected def diagnostic := HERawFunctionFrames.noReturn caller
private def resumed := HERawFunctionFrames.fill Embedded.chain.binder Embedded.diagnostic Embedded.template
private def resultCursor : Cursor := ⟨resumed,[],[],.root⟩

private theorem noHost (input : Value) : ¬Spec.Eval.Minimal.HostCall env.dispatch input.erase := by
  rintro ⟨_,_,_,impossible⟩
  exact impossible

private theorem nested_wrapper_reaches_the_waiting_chain :
    HELiveRawRootControls.Path env (pending initial (.start site Embedded.input))
      (pending initial (.functionChild site demand saved Embedded.diagnostic [])) := by
  have opens : Step env (pending initial (.start site Embedded.input))
      (pending initial (.functionBody site demand evalCursor [])) :=
    queued (.start (activation := ⟨.pending evaluates,demand,evalCursor,[]⟩) (by cbv))
  have invokes : Step env (pending initial (.functionBody site demand evalCursor []))
      (pending initial (.invoke site Embedded.call Embedded.receiver)) :=
    queued (.functionInvoke .eval)
  have parsed : HERawFunctionFrames.WrapperInput Embedded.call.input := by
    have exposes : Embedded.call.input = wrapper := by cbv
    rw [exposes]
    exact .function
  have installs : Step env (pending initial (.invoke site Embedded.call Embedded.receiver))
      (pending initial (.functionBody site innerDemand inner [] parents)) := by
    have ready : reinstallEmbedded (env.diagnostics.display initial.ambient) initial.sharedScopes
        evalCursor Embedded.call.input demand [] = some ⟨.pending Embedded.body,innerDemand,inner,parents⟩ := by cbv
    exact queued (Instruction.invokeEmbedded (receiver := Embedded.receiver) (call := Embedded.call) trivial (noHost Embedded.call.input) (.wrapper parsed)
      (enter_minimal_embedded_iff.mpr ⟨_,ready,rfl⟩))
  have runsBody : Step env (pending initial (.functionBody site innerDemand inner [] parents))
      (pending initial (.functionChild site innerDemand inner Embedded.body [] parents)) :=
    queued (Instruction.bodyTerminal (schedule := unchanged) (body_depth_unbounded ..) (by cbv) (empty_frame_exit [].contains Embedded.body))
  have reportsError : Step env (pending initial (.functionChild site innerDemand inner Embedded.body [] parents))
      (pending initial (.functionValue site demand saved Embedded.diagnostic [])) :=
    queued (Instruction.frameDoneInside rfl rfl (by cbv))
  have meetsChain : Step env (pending initial (.functionValue site demand saved Embedded.diagnostic []))
      (pending initial (.functionChild site demand saved Embedded.diagnostic [])) :=
    queued (Instruction.functionValue (schedule := unchanged) (empty_frame_exit [].contains Embedded.diagnostic))
  exact (((((Relation.ReflTransGen.single opens).tail invokes).tail installs).tail runsBody).tail reportsError).tail meetsChain

private theorem nested_wrapper_uses_the_waiting_chain :
    HELiveRawRootControls.Path env (pending initial (.start site Embedded.input)) ⟨initial,[],[.raw (resumed,[])]⟩ := by
  have continues : Step env (pending initial (.functionChild site demand saved Embedded.diagnostic []))
      (pending initial (.functionBody site demand resultCursor [])) :=
    queued (Instruction.chainNext (chain := Embedded.chain) (remaining := [])
      (activation := ⟨.pending resumed,demand,resultCursor,[]⟩) rfl (by cbv))
  have ready : Step env (pending initial (.functionBody site demand resultCursor []))
      (pending initial (.functionChild site demand resultCursor resumed [])) :=
    queued (Instruction.bodyTerminal (schedule := unchanged) (body_depth_unbounded ..) (by cbv) ⟨rfl,rfl⟩)
  have finishes : Step env (pending initial (.functionChild site demand resultCursor resumed []))
      ⟨initial,[],[.raw (resumed,[])]⟩ :=
    publishes (Instruction.operandDone rfl rfl)
  exact ((nested_wrapper_reaches_the_waiting_chain.tail continues).tail ready).tail finishes

theorem direct_wrapper_entry_reaches_the_actual_chain_diagnostic_before_publication :
    ∃ (first last : Fired (ScheduledAlternatives.machine Unit (machine env))) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit (pending initial (.start site Embedded.input))) ∧
      Represents last (ScheduledAlternatives.quiescent Unit
        (pending initial (.functionChild site demand saved Embedded.diagnostic []))) ∧
      observePath (publication (ScheduledAlternatives.machine Unit (machine env))) path = [] :=
  ScheduledAlternatives.source_run_fires Unit nested_wrapper_reaches_the_waiting_chain

theorem a_self_referential_diagnostic_leaves_the_chain_template_unsubstituted :
    RawBindingReadout.resolve [(Embedded.chain.binder,.assigned Embedded.diagnostic)] ⟨[],Embedded.chain.binder⟩ = .cycle ∧
    HELiveRawRootControls.Path env (pending initial (.start site Embedded.input)) ⟨initial,[],[.raw (Embedded.template,[])]⟩ := by
  refine ⟨by cbv,?_⟩
  have filled : resumed = Embedded.template := by cbv
  exact filled ▸ nested_wrapper_uses_the_waiting_chain

theorem inserting_a_caller_for_eval_changes_no_return :
    Embedded.diagnostic ≠ HERawFunctionFrames.noReturn evaluates ∧ Embedded.diagnostic ≠ HERawFunctionFrames.noReturn wrapper := by
  have distinct {other : Value} (lost : caller ≠ other) : Embedded.diagnostic ≠ HERawFunctionFrames.noReturn other := by
    intro same
    exact lost (List.cons.inj (List.cons.inj (Value.expression.inj same).2).2).1
  refine ⟨distinct ?_,distinct ?_⟩
  · intro same
    exact (by decide : ("chain" : String) ≠ "eval") (Value.symbol.inj (List.cons.inj (Value.expression.inj same).2).1)
  · intro same
    exact (by decide : ("chain" : String) ≠ "function") (Value.symbol.inj (List.cons.inj (Value.expression.inj same).2).1)

protected def malformedInput : Value := .expression .active [.symbol "eval",malformed]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls.Embedded (malformedInput)
private def malformedEvalCursor : Cursor := ⟨malformedInput,[],[],.root⟩
private def evalDemand := ReturnDemand.atRoot malformedInput
private def malformedCall := evalCall evalDemand malformedEvalCursor malformed []
private def malformedReceiver : Receiver := .minimal evalDemand malformedEvalCursor []

theorem malformed_wrapper_reached_by_eval_is_already_finished_at_a_root :
    HELiveRawRootControls.Path env (pending initial (.start site malformedInput)) ⟨initial,[],[.raw (malformedFault,[])]⟩ := by
  have opened : Step env (pending initial (.start site malformedInput))
      (pending initial (.functionBody site evalDemand malformedEvalCursor [])) :=
    queued (.start (activation := ⟨.pending malformedInput,evalDemand,malformedEvalCursor,[]⟩) (by cbv))
  have invokes : Step env (pending initial (.functionBody site evalDemand malformedEvalCursor []))
      (pending initial (.invoke site malformedCall malformedReceiver)) :=
    queued (.functionInvoke .eval)
  have parsed : HERawFunctionFrames.WrapperInput malformedCall.input := by
    rw [show malformedCall.input = malformed by cbv]
    exact .function
  have ready : reinstallEmbedded (env.diagnostics.display initial.ambient) initial.sharedScopes
      malformedEvalCursor malformedCall.input evalDemand [] =
        some ⟨.finished malformed malformedFault,evalDemand,malformedRoot,[]⟩ := by cbv
  have emission : Step env (pending initial (.invoke site malformedCall malformedReceiver))
      ⟨initial,[],[.raw (malformedFault,[])]⟩ :=
    publishes (Instruction.invokeEmbedded (receiver := malformedReceiver) (call := malformedCall)
      trivial (noHost malformedCall.input) (.wrapper parsed)
      (enter_minimal_embedded_iff.mpr ⟨_,ready,rfl⟩))
  exact ((Relation.ReflTransGen.single opened).tail invokes).tail emission

#print axioms direct_wrapper_entry_reaches_the_actual_chain_diagnostic_before_publication
#print axioms a_self_referential_diagnostic_leaves_the_chain_template_unsubstituted
#print axioms inserting_a_caller_for_eval_changes_no_return
#print axioms malformed_wrapper_reached_by_eval_is_already_finished_at_a_root

end Embedded

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRootControls
