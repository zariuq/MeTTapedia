module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultEvaluation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEmbeddedMetta
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeSchedule
-- cbv reduces diagnostic string formatting (String/Repr/Int.Repr)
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
# Malformed HE primitives through their actual receivers

An unavailable kind read does not decide a primitive. Once the reached
view excludes the handle's kind, the same invocation returns its error
through its caller without using a type, match, or equation query.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 2500000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (SelectedTypePolicy IsErrorRel)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open HELiveRawBodies
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawInvocationSyntax (Identifies TypedMetta)
open HERawPrimitiveFaults (Access PayloadKind inspect inspect_exact)
open HERawTypedPreparation (CastReads)
open HERawFunctionFrames (Cursor)
open ScheduledAlternatives (Offer EvalAgenda EvalWork)

protected def address (_ : Unit) : GroundedValue := .custom "Space" "attached"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (address)

protected def representation : Bool → PayloadKind → GroundedValue → Option Bool
  | true, .space, .int _ => some false
  | true, .nativeFunction, .int _ => some false
  | _, _, _ => none
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (representation)

protected def diagnostics : Access Bool address where
  kind := representation
  excludesSpace := by
    intro world token known label
    cases world <;> cases token <;> simp_all [representation, address]
  display := fun _ input => some input.erase.toString
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (diagnostics)

protected def env : Environment Unit Bool where
  view := fun _ _ => Space.empty
  services := {contextPayload := address, nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False, outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural
  diagnostics := diagnostics
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (env)

protected def source : HEImportedPullApplicability.TypeSource TypeSubst where
  external := fun kind detail => .grounded (.custom kind detail)
  freshName := "guard"
  comparisons := .structural (· == ·)
  probes := 0
  matcher := HEInferenceFamilies.Matcher.ofTotal [] (fun before actual wanted => if actual = wanted then [before] else []) TypeSubst.apply

protected def snapshot : HEImportedSymbolTypes.Snapshot := ⟨⟨⟨Space.empty,[]⟩,fun _ => Space.empty⟩,0⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (snapshot)
protected def casts : Unit → CastReads Bool := fun _ => ⟨TypeSubst,HELiveRawFaultControls.source,⟨0,0⟩,fun _ => snapshot.read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (casts)
protected def scope : List String := ["receipt"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (scope)
protected def frame : RawBindingScopeExit.Frame := [⟨scope,"receipt",some (.symbol "kept")⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (frame)
protected def sig : SelectedTypePolicy := ⟨.expression [.symbol "->",Atom.atomType],[],Atom.atomType,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (sig)
protected def site : Site Unit Nat := ⟨0,.head ⟨⟨[],scope,.active,.symbol "outer",[],Atom.atomType⟩,sig⟩,(),[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (site)
protected def before : Session Bool Nat := {ambient := false, names := ⟨[],0⟩, parentScope := fun _ => some scope}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (before)
protected def reached : Session Bool Nat := {before with ambient := true}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (reached)

protected abbrev base := Instruction (Parent := Nat) env .ready casts 0
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (base)
protected abbrev physical := machineInstruction (Parent := Nat) env .ready casts 0
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (physical)
protected def error (subject : Value) (text : String) : Value := .expression .active [.symbol "Error",subject,.symbol text]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (error)

protected def wrongMetta : Value :=
  .expression .held [.symbol "metta",.symbol "unvisited",.symbol "Atom",.grounded (.int 19)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (wrongMetta)
protected def kindFault : Value := error wrongMetta "expected: (metta atom type space), found: (metta unvisited Atom 19)"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (kindFault)
protected def call : Call := ⟨wrongMetta,Atom.atomType,[],scope,frame⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (call)
def demand : ReturnDemand := ReturnDemand.ofCall call call.range
protected def entered (state : Session Bool Nat) := typedPrimitiveReplacement env site () state scope call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (entered)
protected def embeddedCursor (state : Session Bool Nat) := (entered state).activation.cursor
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (embeddedCursor)
protected def body (state : Session Bool Nat) : Work Unit Nat :=
  .functionBody (entered state).evalc.site demand (embeddedCursor state) frame
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (body)

private theorem same_input : call.input = wrongMetta := by cbv
private theorem clean : Receiver.mayInvoke call.reduced .typed := by
  simp [Receiver.mayInvoke,call,wrongMetta,Value.erase,IsErrorRel]
private theorem no_host (subject : Atom) : ¬ Spec.Eval.Minimal.HostCall env.dispatch subject := by
  rintro ⟨_,_,_,impossible⟩
  exact impossible

theorem same_payload_is_open_then_known_wrong :
    inspect env.diagnostics before.ambient call.input = none ∧
      inspect env.diagnostics reached.ambient call.input = some kindFault := by cbv

private theorem enters (state : Session Bool Nat) (visible : site.visible state = some scope) :
    enterEmbedded env site .typed .current state call = some (entered state) := by
  rw [enter_typed_primitive_exact _ _ _ _ _ rfl,visible]
  rfl

private theorem starts (state : Session Bool Nat) (visible : site.visible state = some scope) :
    base (.invoke site call) state [.pending (body state)] (entered state).evalc.state :=
  .invokeEmbedded clean (no_host _) (.metta rfl) (enters state visible)

private theorem unknown_payload_has_no_body_instruction {offers after} :
    ¬base (body before) (entered before).evalc.state offers after := by
  intro fired
  change base (.functionBody (entered before).evalc.site demand (embeddedCursor before) frame)
    (entered before).evalc.state offers after at fired
  have readsMaterialized : (embeddedCursor before).atom = wrongMetta := same_input
  cases fired with
  | bodyTerminal _ plain _ => simp [readsMaterialized,wrongMetta,Value.erase,Spec.Eval.Minimal.embeddedInstruction] at plain
  | functionInvoke valid =>
    generalize shape : (embeddedCursor before).atom = input at valid
    cases valid <;> simp [readsMaterialized,wrongMetta] at shape
  | functionMetta selected _ =>
    rw [readsMaterialized] at selected
    cases selected with
    | named identified =>
      have impossible := identified.names
      change GroundedValue.custom "Space" "attached" = GroundedValue.int 19 at impossible
      cases impossible
  | functionOverflow exceeds => cases exceeds
  | functionLocal localStep =>
    generalize shape : (embeddedCursor before).atom = input at localStep
    cases localStep <;> simp [readsMaterialized,wrongMetta] at shape
  | functionUnify unified =>
    generalize shape : (embeddedCursor before).atom = input at unified
    cases unified <;> simp [readsMaterialized,wrongMetta] at shape
  | functionRestore restores =>
    obtain ⟨_,_,shape⟩ := restores
    simp [readsMaterialized,wrongMetta] at shape
  | functionFault fault _ =>
    have output := (inspect_exact ..).mpr fault
    change inspect env.diagnostics before.ambient call.input = _ at output
    rw [same_payload_is_open_then_known_wrong.1] at output
    cases output
  | functionNativePrimitive native _ _ =>
    have shape := native.input_eq
    simp [readsMaterialized,wrongMetta,HERawNativePrimitive.Invocation.atom] at shape

theorem unknown_payload_has_no_completed_word {reports after} :
    ¬ExpressionCollection.CompletedCall base expression (Opens .ready env.dispatch)
      before (.invoke site call) reports after := by
  intro completed
  obtain ⟨installed,later,read,agenda,_⟩ :=
    (completed_invoked_embedded_iff (.metta rfl : EmbeddedStackInput call.input) clean (no_host _)).mp completed
  rw [enters before rfl] at read
  cases Option.some.inj read
  have drained : EvalWork physical (entered before).evalc.state (.ordinary (body before)) later after :=
    EvalAgenda.singleton_iff.mp agenda
  cases drained with
  | fire begun _ =>
    cases begun with
    | ordinary fired => exact unknown_payload_has_no_body_instruction fired
    | enter opened =>
      cases opened with
      | bodyCapture shape =>
        change call.input = _ at shape
        simp [same_input,wrongMetta] at shape

theorem waiting_for_the_handle_does_not_skip_stack_installation :
    base (.invoke site call) before [.pending (body before)] (entered before).evalc.state ∧
    ∀ offers after, ¬ base (body before) (entered before).evalc.state offers after :=
  ⟨starts before rfl,fun _ _ => unknown_payload_has_no_body_instruction⟩

private theorem fault_read : HERawPrimitiveFaults.Reads env.diagnostics reached.ambient call.input kindFault :=
  (inspect_exact ..).mp same_payload_is_open_then_known_wrong.2

private theorem continues {first last : Session Bool Nat} {work next : Work Unit Nat} {reports : List Answer}
    (step : base work first [.pending next] last) (after : EvalWork physical last (.ordinary next) reports last) :
    EvalWork physical first (.ordinary work) reports last :=
  .fire (ExpressionCollection.Instruction.ordinary step) (EvalAgenda.singleton_iff.mpr after)

theorem known_wrong_payload_returns_through_the_parent :
    ExpressionCollection.CompletedCall base expression (Opens .ready env.dispatch)
      reached (.invoke site call) [.raw (kindFault,frame)] (entered reached).evalc.state := by
  let state := (entered reached).evalc.state
  let caller := (entered reached).evalc.site
  let cursor := embeddedCursor reached
  let installed := prepareTypedRange (address ()) env.rangeReturnToken reached.names scope call
  let resumed : HERawRangeContinuation.Resumption :=
    ⟨⟨call.reduced,kindFault,.ofAtom call.range,address ()⟩,installed.allocation.names.returned,env.rangeReturnToken⟩
  let layout := resumed.layout installed.saved.scope installed.saved.scope
  have detects : base (body reached) state [.pending (.functionValue caller demand cursor kindFault frame)] state :=
    .functionFault fault_read rfl
  have returns : base (.functionValue caller demand cursor kindFault frame) state
      [.pending (.functionChild caller demand cursor kindFault frame)] state :=
    .functionValue (schedule := ⟨scope,[]⟩) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have read : HERawRangeContinuation.reachedReadback installed.saved state.sharedScopes 0 kindFault = some (resumed,layout) := by
    dsimp only [installed,resumed,layout,state]
    cbv
  have range : base (.functionChild caller demand cursor kindFault frame) state
      [.pending (.rangeReadback caller layout.shortcutWord kindFault frame)] state :=
    .rangeDone rfl rfl (resume_range_exact.mpr ⟨resumed,layout,read,rfl,prepare_stopped_range (by cbv)⟩)
  have publishes : base (.returnValue caller kindFault frame) state [.finished (.raw (kindFault,frame))] state :=
    .returnValue (visible := scope) (schedule := ⟨scope,[]⟩) rfl ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have replays : EvalWork physical state (.ordinary (.rangeReadback caller layout.shortcutWord kindFault frame))
      [.raw (kindFault,frame)] state :=
    fixed_range_readback_then (by cbv) (.fire (ExpressionCollection.Instruction.ordinary publishes) (.empty _))
  exact .direct (starts reached rfl) (EvalAgenda.singleton_iff.mpr
    (continues detects (continues returns (continues range replays))))

theorem malformed_kind_is_a_reached_transform_report :
    let machine := ScheduledAlternatives.machine Unit physical
    ∃ (first last : Fired machine) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit ⟨reached, [.ordinary (.invoke site call)], []⟩) ∧
      Represents last (ScheduledAlternatives.quiescent Unit ⟨(entered reached).evalc.state, [], observePath (publication machine) path⟩) ∧
      HELiveRawPublicReports.word .ready [] (observePath (publication machine) path) = [(kindFault,[])] :=
  (HELiveRawPublicReports.completed_public_word_iff Unit env .ready casts 0
    reached (entered reached).evalc.state (.invoke site call) [] [(kindFault,[])]).mp
    ⟨_,known_wrong_payload_returns_through_the_parent,by cbv⟩

protected def badCons : Value :=
  .expression .held [.symbol "cons-atom",.expression .held [.symbol "held"],.symbol "tail"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (badCons)
protected def consFault : Value := error badCons
  "expected: (cons-atom <head> (: <tail> Expression)), found: (cons-atom (held) tail)"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (consFault)
protected def child : Cursor := ⟨badCons,scope,[],.operandResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls (child)

theorem malformed_tail_returns_its_unread_subject_to_the_receiver :
    base (.functionBody site demand child frame) before
      [.pending (.functionValue site demand child consFault frame)] before ∧
    ∀ offered after, base (.functionBody site demand child frame) before offered after →
      offered.filterMap Offer.answer? = [] := by
  have read : HERawPrimitiveFaults.Reads env.diagnostics before.ambient child.atom consFault :=
    (inspect_exact ..).mp (by cbv)
  have admitted : bodyDepthGuard env.maxStackDepth (before.parentSourceDepth site.parent) child [] = .enter := rfl
  refine ⟨.functionFault read admitted,?_⟩
  intro offered after fired
  obtain ⟨_,rfl⟩ := (body_diagnostic_step_iff read admitted).mp fired
  rfl

theorem empty_expression_is_a_cons_tail_but_not_a_decons_input :
    let emptyList : Value := .expression .held []
    let decons := Value.expression .active [.symbol "decons-atom",emptyList]
    inspect env.diagnostics false decons =
      some (error decons "expected: (decons-atom (: <expr> Expression)), found: (decons-atom ())") ∧
    inspect env.diagnostics false (.expression .active [.symbol "cons-atom",.symbol "head",emptyList]) = none := by cbv

theorem the_other_malformed_dispatch_heads_keep_their_input :
    let badEval := Value.expression .held [.symbol "eval"]
    let badEvalc := Value.expression .active [.symbol "evalc",.symbol "x",.symbol "not-a-handle"]
    let badContext := Value.expression .active [.symbol "context-space",.symbol "x"]
    let badNative := Value.expression .active [.symbol "call-native",.symbol "f",.grounded (.int 0),.expression .held []]
    inspect env.diagnostics false badEval = some (error badEval "expected: (eval <atom>), found: (eval)") ∧
    inspect env.diagnostics false badEvalc = some (error badEvalc
      "expected: (evalc <atom> <space>), found: (evalc x not-a-handle)") ∧
    inspect env.diagnostics false badContext = some (error badContext
      "expected: (context-space), found: (context-space x)") ∧
    inspect env.diagnostics true badNative = some (error badNative
      "expected: (call-native func args), found: (call-native f 0 ())") := by cbv

theorem an_attached_space_has_no_malformed_report :
    let input : Value := .expression .held [.symbol "metta",.symbol "x",.symbol "Atom",.grounded (address ())]
    TypedMetta address input (.symbol "x") Atom.atomType () ∧ inspect env.diagnostics true input = none := by
  have attached : Identifies address (address ()) () := ⟨rfl,fun context _ => by cases context; rfl⟩
  have demandIsAtom : (Value.symbol "Atom").erase = Atom.atomType := by simp only [Value.erase,Atom.atomType]
  have valid := TypedMetta.named (status := .held) (operand := .symbol "x") (expected := .symbol "Atom") attached
  rw [demandIsAtom] at valid
  exact ⟨valid, HERawPrimitiveFaults.valid_metta_has_no_diagnostic _ _ valid⟩

theorem missing_renderer_does_not_invent_diagnostic_text :
    let noDisplay : Access Bool address := {diagnostics with display := fun _ _ => none}
    inspect noDisplay true wrongMetta = none ∧ inspect diagnostics true wrongMetta = some kindFault := by cbv

namespace WrapperInstallation

open HERawFunctionFrames (WrapperKind WrapperFrame Installation plan)

protected def leaf : Value := .expression .held [.symbol "eval",.var "shared"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation (leaf)
protected def innerTemplate : Value := .expression .held [.symbol "inner",.var "shared"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation (innerTemplate)
protected def outerTemplate : Value := .expression .held [.symbol "outer",.var "shared",.var "onlyTemplate"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation (outerTemplate)
protected def inner : Value := .expression .held [.symbol "chain",leaf,.var "innerResult",innerTemplate]
protected def wrapped : Value := .expression .active [.symbol "function",WrapperInstallation.inner]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation (wrapped)
protected def outer : Value := .expression .held [.symbol "chain",wrapped,.var "outerResult",outerTemplate]

protected def outerFrame : WrapperFrame := .chain ⟨"outerResult",outerTemplate,["visible","shared","shared"],.held⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation (outerFrame)
protected def functionFrame : WrapperFrame := .function .active ["visible","shared","shared"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation (functionFrame)
protected def innerFrame : WrapperFrame := .chain ⟨"innerResult",innerTemplate,["visible","shared","shared","shared"],.held⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation (innerFrame)

theorem mixed_wrappers_install_the_actual_three_parents :
    plan .throughFunctions ["visible"] WrapperInstallation.outer [] = ⟨.pending leaf,[innerFrame,functionFrame,outerFrame]⟩ ∧
    outerFrame.savedAtom = .expression .held [.symbol "chain",.symbol "%Nested%",.var "outerResult",outerTemplate] := by
  constructor <;> cbv

protected def malformedFunction : Value := .expression .held [.symbol "function",.symbol "not-a-body"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation (malformedFunction)
protected def malformedChain : Value :=
  .expression .held [.symbol "chain",.symbol "never",.symbol "notBinder",.symbol "keptTemplate"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation (malformedChain)

theorem malformed_child_keeps_outer_chain_without_allocating_its_own :
    let input : Value := .expression .held [.symbol "chain",malformedFunction,.var "r",.var "r"]
    plan .throughFunctions ["visible"] input [] =
      ⟨.rejected .function malformedFunction,[.chain ⟨"r",.var "r",["visible"],.held⟩]⟩ := by cbv

protected def functionError : Value := error malformedFunction
  "expected: (function (: <body> Expression)), found: (function not-a-body)"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation (functionError)
private def chainError : Value := error malformedChain
  "expected: (chain <nested> (: <var> Variable) <templ>), found: (chain never notBinder keptTemplate)"
protected def badBodyWrapper : Value := .expression .held [.symbol "function",malformedChain]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation (badBodyWrapper)
private def rejectedCursor : Cursor := ⟨malformedChain,scope,[],.functionResult .held⟩
protected def noReturn : Value := .expression .active [.symbol "Error",call.input,.symbol "NoReturn"]

private theorem follow_offer {first next : Work Unit Nat} {reports : List Answer}
    {start entered finished : Session Bool Nat}
    (offered : base first start [.pending next] entered)
    (done : EvalWork physical entered (.ordinary next) reports finished) :
    EvalWork physical start (.ordinary first) reports finished :=
  .fire (ExpressionCollection.Instruction.ordinary offered) (EvalAgenda.singleton_iff.mpr done)

private theorem returns_error (value : Value)
    (projects : RawBindingScopeExit.Exits frame scope.contains ⟨scope,[]⟩ value value frame)
    (failed : IsErrorRel value.erase) :
    EvalWork physical reached (.ordinary (.returned site demand value frame)) [.raw (value,frame)] reached := by
  have notSentinel : value.erase ≠ Atom.notReducible := by
    intro same
    obtain ⟨_,shape⟩ := failed
    rw [same] at shape
    cases shape
  have step := Instruction.projectReturn (env := env) (policy := .ready) (casts := casts) (bounds := 0)
    (site := site) (demand := demand) (before := reached) rfl projects
  have issued : base (.returned site demand value frame) reached [.pending (.entry site demand value frame)] reached := by
    simpa only [afterReturn,ite_eq_right notSentinel] using step
  have sent : base (.entry site demand value frame) reached [.finished (.raw (value,frame))] reached :=
    .deliver (.stopped (Or.inr failed))
  exact follow_offer issued (.fire (ExpressionCollection.Instruction.ordinary sent) (.empty _))

theorem malformed_function_returns_its_error_without_running_a_body :
    ExpressionCollection.CompletedCall base expression (Opens .ready env.dispatch)
      reached (.produced site .typed demand .emitted malformedFunction frame) [.raw (functionError,frame)] reached := by
  have opened : base (.produced site .typed demand .emitted malformedFunction frame) reached
      [.pending (.returned site demand functionError frame)] reached := by
    refine Instruction.rejectedFunction (visible := scope) (shown := "(function not-a-body)")
      (schedule := ⟨scope,[]⟩) ?_ rfl ?_ ?_
    · rfl
    · cbv
    · exact (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  apply ExpressionCollection.completed_call_iff.mpr
  exact follow_offer opened (returns_error functionError ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
    (by simp [functionError,error,Value.erase,IsErrorRel]))

theorem malformed_child_returns_to_the_installed_function :
    ExpressionCollection.CompletedCall base expression (Opens .ready env.dispatch)
      reached (.produced site .typed demand .emitted badBodyWrapper frame) [.raw (WrapperInstallation.noReturn,frame)] reached := by
  have opened : base (.produced site .typed demand .emitted badBodyWrapper frame) reached
      [.pending (.functionValue site demand rejectedCursor chainError frame)] reached := by
    refine Instruction.emittedFunction (visible := scope) (status := .held) (bodyStatus := .held)
      (children := [.symbol "chain",.symbol "never",.symbol "notBinder",.symbol "keptTemplate"])
      (activation := ⟨.finished malformedChain chainError,demand,rejectedCursor,[]⟩)
      (schedule := ⟨scope,[]⟩) rfl rfl (by cbv) ?_
    exact (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have childExits : base (.functionValue site demand rejectedCursor chainError frame) reached
      [.pending (.functionChild site demand rejectedCursor chainError frame)] reached :=
    .functionValue (schedule := ⟨scope,[]⟩) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have terminal : base (.functionChild site demand rejectedCursor chainError frame) reached
      [.pending (.returned site demand WrapperInstallation.noReturn frame)] reached :=
    .frameDone rfl rfl (by cbv)
  apply ExpressionCollection.completed_call_iff.mpr
  exact follow_offer opened (follow_offer childExits (follow_offer terminal (returns_error WrapperInstallation.noReturn
    ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)) (by cbv; exact ⟨_,rfl⟩))))

theorem malformed_wrapper_and_malformed_child_do_not_have_the_same_report : functionError ≠ WrapperInstallation.noReturn := by
  intro same
  have erased := congrArg Value.erase same
  simp [functionError,WrapperInstallation.noReturn,error,malformedFunction,same_input,wrongMetta,Value.erase] at erased

private def captureChild : Cursor := ⟨malformedFunction,scope,[],.operandResult (some .capture)⟩
protected def captureCursor : Cursor :=
  ⟨.expression .active [.symbol "collapse-bind",malformedFunction],scope,[],.operandResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation (captureCursor)
protected def savedFailure := RawBindingSnapshots.capture reached.snapshots [(functionError,frame)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation (savedFailure)
protected def afterCapture : Session Bool Nat := {reached with snapshots := savedFailure.2}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation (afterCapture)

theorem capture_keeps_the_installer_diagnostic_in_its_packet :
    ExpressionCollection.CompletedCall base expression (Opens .ready env.dispatch)
      reached (.functionBody site demand captureCursor frame) [.raw (savedFailure.1,frame)] afterCapture := by
  let child := Work.openCaptureOperand site demand scope malformedFunction frame
  have diagnoses : base child reached [.pending (.functionValue site demand captureChild functionError frame)] reached :=
    .openCaptureOperand (activation := ⟨.finished malformedFunction functionError,demand,captureChild,[]⟩) (by cbv)
  have exits : base (.functionValue site demand captureChild functionError frame) reached
      [.pending (.functionChild site demand captureChild functionError frame)] reached :=
    .functionValue (schedule := ⟨scope,[]⟩) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have returns : base (.functionChild site demand captureChild functionError frame) reached
      [.finished (.raw (functionError,frame))] reached := .operandDone rfl rfl
  let capture := Work.captureBindings site demand (.minimal demand captureCursor []) frame
  let completion := ExpressionCollection.Completion.batch capture (observeCapture .active frame)
  have opensOperand : physical (.ordinary child) reached
      [.pending (.ordinary (.functionValue site demand captureChild functionError frame))] reached :=
    ExpressionCollection.Instruction.ordinary diagnoses
  have prepared : ExpressionCollection.ChildStep physical completion ⟨reached,[.ordinary child],[]⟩
      ⟨reached,[.ordinary (.functionValue site demand captureChild functionError frame)],[]⟩ :=
    ExpressionCollection.ChildStep.pop (completion := completion) (inside := []) (received := [])
      (work := ExpressionCollection.Job.ordinary child) opensOperand
  have exitsOperand : physical (.ordinary (.functionValue site demand captureChild functionError frame)) reached
      [.pending (.ordinary (.functionChild site demand captureChild functionError frame))] reached :=
    ExpressionCollection.Instruction.ordinary exits
  have projected : ExpressionCollection.ChildStep physical completion
      ⟨reached,[.ordinary (.functionValue site demand captureChild functionError frame)],[]⟩
      ⟨reached,[.ordinary (.functionChild site demand captureChild functionError frame)],[]⟩ :=
    ExpressionCollection.ChildStep.pop (completion := completion) (inside := []) (received := [])
      (work := ExpressionCollection.Job.ordinary (.functionValue site demand captureChild functionError frame)) exitsOperand
  have returnsOperand : physical (.ordinary (.functionChild site demand captureChild functionError frame)) reached
      [.finished (.raw (functionError,frame))] reached :=
    ExpressionCollection.Instruction.ordinary returns
  have received : ExpressionCollection.ChildStep physical completion
      ⟨reached,[.ordinary (.functionChild site demand captureChild functionError frame)],[]⟩
      ⟨reached,[],[.raw (functionError,frame)]⟩ :=
    ExpressionCollection.ChildStep.pop (completion := completion) (inside := []) (received := [])
      (work := ExpressionCollection.Job.ordinary (.functionChild site demand captureChild functionError frame)) returnsOperand
  have childFinishes := ((Relation.ReflTransGen.single prepared).tail projected).tail received
  have packs : base (capture [.raw (functionError,frame)]) reached
      [.pending (.functionValue site demand captureCursor savedFailure.1 frame)] afterCapture :=
    .captureBindings (snapshot_rows_from_raw [(functionError,frame)])
  have packetExits : base (.functionValue site demand captureCursor savedFailure.1 frame) afterCapture
      [.pending (.functionChild site demand captureCursor savedFailure.1 frame)] afterCapture :=
    .functionValue (schedule := ⟨scope,[]⟩) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have packetReturns : base (.functionChild site demand captureCursor savedFailure.1 frame) afterCapture
      [.finished (.raw (savedFailure.1,frame))] afterCapture := .operandDone rfl rfl
  have publishes : EvalWork physical reached (.ordinary (capture [.raw (functionError,frame)]))
      [.raw (savedFailure.1,frame)] afterCapture :=
    follow_offer packs (follow_offer packetExits (.fire (ExpressionCollection.Instruction.ordinary packetReturns) (.empty _)))
  exact .delimited (Opens.bodyCapture rfl) childFinishes (.batch publishes)

namespace NestedReturn

protected def terminal : Value := .expression .held [.symbol "no-explicit-return"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn (terminal)
protected def nested : Value := .expression .active [.symbol "function",terminal]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn (nested)
protected def template : Value := .expression .active [.symbol "return",.var "answer"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn (template)
protected def outerBody : Value := .expression .held [.symbol "chain",nested,.var "answer",template]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn (outerBody)
protected def emitted : Value := .expression .active [.symbol "function",outerBody]
protected def retainedChain : HERawFunctionFrames.Chain := ⟨"answer",template,scope,.held⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn (retainedChain)
protected def actualParent := (WrapperFrame.chain retainedChain).savedAtom
protected def nestedDemand : ReturnDemand := {demand with savedParent := some (.fixed NestedReturn.actualParent)}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn (nestedDemand)
private def nestedCursor : Cursor := ⟨terminal,scope,[],.functionResult⟩
protected def waiting : Cursor := ⟨(WrapperFrame.function .active scope).savedAtom,scope,[retainedChain],.functionResult⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn (waiting)
private def saved : LocalParents := [(demand,waiting)]
protected def diagnosis : Value := .expression .active [.symbol "Error",NestedReturn.actualParent,.symbol "NoReturn"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn (diagnosis)
protected def answer : Value := .var "answer"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn (answer)
private def resumed : Cursor := ⟨template,scope ++ scope,[],.functionResult⟩
private def activation : BodyActivation := ⟨.pending terminal,nestedDemand,nestedCursor,saved⟩

theorem the_actual_saved_parent_is_the_held_chain_with_its_hole :
    NestedReturn.actualParent = .expression .held [.symbol "chain",.symbol "%Nested%",.var "answer",template] ∧
    nestedDemand.complete terminal = .returned diagnosis := by constructor <;> cbv

theorem the_parent_diagnostic_makes_the_singleton_binding_cyclic :
    HERawFunctionFrames.fill "answer" diagnosis template = template ∧
      HERawFunctionFrames.fill "answer" WrapperInstallation.noReturn template = .expression .active [.symbol "return",WrapperInstallation.noReturn] := by
  constructor <;> cbv

private theorem returns_the_unbound_answer :
    EvalWork physical reached (.ordinary (.returned site demand answer frame)) [.raw (answer,frame)] reached := by
  have projected := Instruction.projectReturn (env := env) (policy := .ready) (casts := casts) (bounds := 0)
    (site := site) (demand := demand) (before := reached) (visible := scope) (value := answer) (frame := frame)
    (schedule := ⟨scope,[]⟩) (projected := answer) (kept := frame) rfl
    ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have queued : afterReturn site demand answer frame = [.pending (.entry site demand answer frame)] := by cbv
  rw [queued] at projected
  have published : base (.entry site demand answer frame) reached [.finished (.raw (answer,frame))] reached :=
    .deliver (origin := .callReturn) (Spec.Eval.Entry.atom_demand ..)
  exact follow_offer projected (.fire (ExpressionCollection.Instruction.ordinary published) (.empty _))

theorem nested_function_preserves_the_cyclic_binder_on_return :
    ExpressionCollection.CompletedCall base expression (Opens .ready env.dispatch) reached
      (.produced site .typed demand .emitted NestedReturn.emitted frame) [.raw (answer,frame)] reached := by
  have opens : base (.produced site .typed demand .emitted NestedReturn.emitted frame) reached
      [.pending (.functionBody site nestedDemand nestedCursor frame saved)] reached := by
    refine Instruction.emittedFunction (visible := scope) (status := .active) (bodyStatus := .held)
      (children := [.symbol "chain",nested,.var "answer",template]) (activation := activation)
      (schedule := ⟨scope,[]⟩) rfl rfl (by cbv) ?_
    exact (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have child : base (.functionBody site nestedDemand nestedCursor frame saved) reached
      [.pending (.functionChild site nestedDemand nestedCursor terminal frame saved)] reached :=
    .bodyTerminal (schedule := ⟨scope,[]⟩) (body_depth_unbounded ..) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have finishes : base (.functionChild site nestedDemand nestedCursor terminal frame saved) reached
      [.pending (.functionValue site demand waiting diagnosis frame)] reached :=
    .frameDoneInside rfl rfl (by cbv)
  have receives : base (.functionValue site demand waiting diagnosis frame) reached
      [.pending (.functionChild site demand waiting diagnosis frame)] reached :=
    .functionValue (schedule := ⟨scope,[]⟩) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have resumes : base (.functionChild site demand waiting diagnosis frame) reached
      [.pending (.functionBody site demand resumed frame)] reached :=
    .chainNext (chain := retainedChain) (remaining := [])
      (activation := ⟨.pending template,demand,resumed,[]⟩) rfl (by cbv)
  have body : base (.functionBody site demand resumed frame) reached
      [.pending (.functionChild site demand resumed template frame)] reached :=
    .bodyTerminal (schedule := ⟨scope,[]⟩) (body_depth_unbounded ..) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have exits : base (.functionChild site demand resumed template frame) reached
      [.pending (.returned site demand answer frame)] reached :=
    .frameDone rfl rfl (by cbv)
  apply ExpressionCollection.completed_call_iff.mpr
  exact follow_offer opens (follow_offer child (follow_offer finishes (follow_offer receives
    (follow_offer resumes (follow_offer body (follow_offer exits returns_the_unbound_answer))))))

theorem mixed_function_preserves_the_unbound_answer_in_transform :
    let machine := ScheduledAlternatives.machine Unit physical
    ∃ (first last : Fired machine) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit
        ⟨reached,[.ordinary (.produced site .typed demand .emitted NestedReturn.emitted frame)],[]⟩) ∧
      Represents last (ScheduledAlternatives.quiescent Unit ⟨reached,[],observePath (publication machine) path⟩) ∧
      HELiveRawPublicReports.word .ready [] (observePath (publication machine) path) = [(answer,[])] :=
  (HELiveRawPublicReports.completed_public_word_iff Unit env .ready casts 0 reached reached
    (.produced site .typed demand .emitted NestedReturn.emitted frame) [] [(answer,[])]).mp
      ⟨_,nested_function_preserves_the_cyclic_binder_on_return,by cbv⟩

theorem replacing_the_nearest_parent_with_the_invocation_changes_the_answer : diagnosis ≠ WrapperInstallation.noReturn := by
  intro same
  have different := congrArg Value.erase same
  simp [diagnosis,WrapperInstallation.noReturn,NestedReturn.actualParent,retainedChain,WrapperFrame.savedAtom,
    HERawFunctionFrames.Chain.savedAtom,same_input,wrongMetta,Value.erase] at different

namespace Reinstalled

protected def seed : Value := .symbol "seed"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn.Reinstalled (seed)
protected def restartTemplate : Value := .expression .held [.symbol "function",.expression .held [.symbol "item",.var "x"]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn.Reinstalled (restartTemplate)
protected def firstChain : HERawFunctionFrames.Chain := ⟨"x",restartTemplate,scope,.active⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn.Reinstalled (firstChain)
protected def first : Value := .expression .active [.symbol "chain",seed,.var "x",restartTemplate]
protected def sourceBody : Value := .expression .held [.symbol "chain",Reinstalled.first,.var "answer",template]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn.Reinstalled (sourceBody)
protected def source : Value := .expression .held [.symbol "function",sourceBody]
protected def start : Cursor := ⟨seed,scope,[firstChain,retainedChain],.functionResult .held⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn.Reinstalled (start)
protected def selected : Value := .expression .active [.symbol "item",seed]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn.Reinstalled (selected)
protected def fresh : Cursor := ⟨selected,scope ++ scope,[],.functionResult .active⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn.Reinstalled (fresh)
protected def wait : Cursor := {waiting with finish := .functionResult .held}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn.Reinstalled (wait)
protected def callers : LocalParents := [(demand,wait)]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn.Reinstalled (callers)
private def lastCursor : Cursor := {resumed with finish := .functionResult .held}
protected def launch : BodyActivation := ⟨.pending selected,nestedDemand,fresh,callers⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.NestedReturn.Reinstalled (launch)

theorem the_filled_template_opens_a_marked_function_over_the_surviving_chain :
    reinstallChain (env.diagnostics.display reached.ambient) reached.sharedScopes
        start firstChain [retainedChain] seed demand [] = some (launch,reached.sharedScopes) ∧
      launch.demand.savedParent = some (.fixed NestedReturn.actualParent) ∧
      fresh.scope = scope ++ scope ∧ wait.scope = scope := by
  exact ⟨by cbv,rfl,rfl,rfl⟩

theorem chain_template_reinstallation_finishes_through_its_original_chain :
    ExpressionCollection.CompletedCall base expression (Opens .ready env.dispatch) reached
      (.produced site .typed demand .emitted Reinstalled.source frame) [.raw (answer,frame)] reached := by
  have enters : base (.produced site .typed demand .emitted Reinstalled.source frame) reached
      [.pending (.functionBody site demand start frame)] reached := by
    refine Instruction.emittedFunction (visible := scope) (status := .held) (bodyStatus := .held)
      (children := [.symbol "chain",Reinstalled.first,.var "answer",template]) (activation := ⟨.pending seed,demand,start,[]⟩)
      (schedule := ⟨scope,[]⟩) rfl rfl (by cbv) ?_
    exact (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have producesSeed : base (.functionBody site demand start frame) reached
      [.pending (.functionChild site demand start seed frame)] reached :=
    .bodyTerminal (schedule := ⟨scope,[]⟩) (body_depth_unbounded ..) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have opensTemplate : base (.functionChild site demand start seed frame) reached
      [.pending (.functionBody site nestedDemand fresh frame callers)] reached :=
    .chainNext (chain := firstChain) (remaining := [retainedChain]) (activation := launch) rfl
      the_filled_template_opens_a_marked_function_over_the_surviving_chain.1
  have leavesBody : base (.functionBody site nestedDemand fresh frame callers) reached
      [.pending (.functionChild site nestedDemand fresh selected frame callers)] reached :=
    .bodyTerminal (schedule := ⟨scope,[]⟩) (body_depth_unbounded ..) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have exitsFunction : base (.functionChild site nestedDemand fresh selected frame callers) reached
      [.pending (.functionValue site demand wait diagnosis frame)] reached :=
    .frameDoneInside rfl rfl (by cbv)
  have receives : base (.functionValue site demand wait diagnosis frame) reached
      [.pending (.functionChild site demand wait diagnosis frame)] reached :=
    .functionValue (schedule := ⟨scope,[]⟩) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have fillsOuter : base (.functionChild site demand wait diagnosis frame) reached
      [.pending (.functionBody site demand lastCursor frame)] reached :=
    .chainNext (chain := retainedChain) (remaining := [])
      (activation := ⟨.pending template,demand,lastCursor,[]⟩) rfl (by cbv)
  have returnsOuter : base (.functionBody site demand lastCursor frame) reached
      [.pending (.functionChild site demand lastCursor template frame)] reached :=
    .bodyTerminal (schedule := ⟨scope,[]⟩) (body_depth_unbounded ..) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have exitsOuter : base (.functionChild site demand lastCursor template frame) reached
      [.pending (.returned site demand answer frame)] reached := .frameDone rfl rfl (by cbv)
  apply ExpressionCollection.completed_call_iff.mpr
  exact follow_offer enters (follow_offer producesSeed (follow_offer opensTemplate (follow_offer leavesBody
    (follow_offer exitsFunction (follow_offer receives (follow_offer fillsOuter (follow_offer returnsOuter
      (follow_offer exitsOuter returns_the_unbound_answer))))))))

end Reinstalled

end NestedReturn

namespace EmbeddedAgain

protected def result : Value := .symbol "done"
protected def delivered : Value := .expression .active [.symbol "return",EmbeddedAgain.result]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.EmbeddedAgain (delivered)
protected def childBody : Value := .expression .held [.symbol "return",delivered]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.EmbeddedAgain (childBody)
private def operand : Value := .expression .active [.symbol "function",childBody]
protected def constructorBody : Value := .expression .active [.symbol "cons-atom",.symbol "function",.expression .held [childBody]]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls.WrapperInstallation.EmbeddedAgain (constructorBody)
protected def emitted : Value := .expression .held [.symbol "function",constructorBody]
private def cursor : Cursor := ⟨constructorBody,scope,[],.functionResult .held⟩
protected def actualParent := (WrapperFrame.function .held scope).savedAtom
private def childDemand : ReturnDemand := {demand with savedParent := some (.fixed EmbeddedAgain.actualParent)}
protected def inner : Cursor := ⟨childBody,scope,[],.functionResult .active⟩
protected def outer : Cursor := ⟨(WrapperFrame.function .active scope).savedAtom,scope,[],.functionResult .held⟩
private def parents : LocalParents := [(demand,EmbeddedAgain.outer)]

theorem a_function_runs_the_new_wrapper_constructed_by_its_child :
    ExpressionCollection.CompletedCall base expression (Opens .ready env.dispatch) reached
      (.produced site .typed demand .emitted EmbeddedAgain.emitted frame) [.raw (EmbeddedAgain.result,frame)] reached := by
  have starts : base (.produced site .typed demand .emitted EmbeddedAgain.emitted frame) reached
      [.pending (.functionBody site demand cursor frame)] reached := by
    refine Instruction.emittedFunction (visible := scope) (status := .held) (bodyStatus := .active)
      (children := [.symbol "cons-atom",.symbol "function",.expression .held [childBody]])
      (activation := ⟨.pending constructorBody,demand,cursor,[]⟩) (schedule := ⟨scope,[]⟩) rfl rfl (by cbv) ?_
    exact (RawBindingScopeExit.exit_exact ..).mpr (by cbv)
  have builds : base (.functionBody site demand cursor frame) reached
      [.pending (.functionValue site demand cursor operand frame)] reached :=
    .functionLocal HERawInvocationSyntax.LocalMinimal.cons
  have receives : base (.functionValue site demand cursor operand frame) reached
      [.pending (.functionChild site demand cursor operand frame)] reached :=
    .functionValue (schedule := ⟨scope,[]⟩) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have entersAgain : base (.functionChild site demand cursor operand frame) reached
      [.pending (.functionBody site childDemand EmbeddedAgain.inner frame parents)] reached :=
    .functionAgain (activation := ⟨.pending childBody,childDemand,EmbeddedAgain.inner,parents⟩) rfl rfl (by cbv) (by cbv)
  have childFinishes : base (.functionBody site childDemand EmbeddedAgain.inner frame parents) reached
      [.pending (.functionChild site childDemand EmbeddedAgain.inner childBody frame parents)] reached :=
    .bodyTerminal (schedule := ⟨scope,[]⟩) (body_depth_unbounded ..) (by cbv) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have childReturns : base (.functionChild site childDemand EmbeddedAgain.inner childBody frame parents) reached
      [.pending (.functionValue site demand EmbeddedAgain.outer delivered frame)] reached :=
    .frameDoneInside rfl rfl (by cbv)
  have parentReceives : base (.functionValue site demand EmbeddedAgain.outer delivered frame) reached
      [.pending (.functionChild site demand EmbeddedAgain.outer delivered frame)] reached :=
    .functionValue (schedule := ⟨scope,[]⟩) ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
  have parentReturns : base (.functionChild site demand EmbeddedAgain.outer delivered frame) reached
      [.pending (.returned site demand EmbeddedAgain.result frame)] reached := .frameDone rfl rfl (by cbv)
  have reachesCaller : base (.returned site demand EmbeddedAgain.result frame) reached [.pending (.entry site demand EmbeddedAgain.result frame)] reached := by
    have step := Instruction.projectReturn (env := env) (policy := .ready) (casts := casts) (bounds := 0)
      (site := site) (demand := demand) (before := reached) (visible := scope) (value := EmbeddedAgain.result) (frame := frame)
      (schedule := ⟨scope,[]⟩) (projected := EmbeddedAgain.result) (kept := frame) rfl
      ((RawBindingScopeExit.exit_exact ..).mpr (by cbv))
    have queued : afterReturn site demand EmbeddedAgain.result frame = [.pending (.entry site demand EmbeddedAgain.result frame)] := by cbv
    rw [queued] at step
    exact step
  have reports : base (.entry site demand EmbeddedAgain.result frame) reached [.finished (.raw (EmbeddedAgain.result,frame))] reached :=
    .deliver (origin := .callReturn) (Spec.Eval.Entry.atom_demand ..)
  apply ExpressionCollection.completed_call_iff.mpr
  exact follow_offer starts <| follow_offer builds <| follow_offer receives <| follow_offer entersAgain <|
    follow_offer childFinishes <| follow_offer childReturns <| follow_offer parentReceives <| follow_offer parentReturns <|
    follow_offer reachesCaller <| .fire (ExpressionCollection.Instruction.ordinary reports) (.empty _)

theorem a_reinstalled_embedded_wrapper_has_the_same_public_transform_result :
    let machine := ScheduledAlternatives.machine Unit physical
    ∃ (first last : Fired machine) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Unit
        ⟨reached,[.ordinary (.produced site .typed demand .emitted EmbeddedAgain.emitted frame)],[]⟩) ∧
      Represents last (ScheduledAlternatives.quiescent Unit ⟨reached,[],observePath (publication machine) path⟩) ∧
      HELiveRawPublicReports.word .ready [] (observePath (publication machine) path) = [(EmbeddedAgain.result,[])] :=
  (HELiveRawPublicReports.completed_public_word_iff Unit env .ready casts 0 reached reached
    (.produced site .typed demand .emitted EmbeddedAgain.emitted frame) [] [(EmbeddedAgain.result,[])]).mp
      ⟨_,a_function_runs_the_new_wrapper_constructed_by_its_child,by cbv⟩

theorem an_unavailable_capture_parent_is_not_replaced_by_the_invocation :
    let savedCapture := Value.expression .held [.symbol "collapse-bind",.expression .active [],.symbol "saved-bindings"]
    let sections : HERawFunctionFrames.Sections := .function [] .active scope (.outside [])
    activateSections scope .operandResult demand [] (.pending childBody) sections = none ∧
      ∃ activation, activateSections scope (.operandResult (some (.fixed savedCapture))) demand [] (.pending childBody) sections =
        some activation ∧ activation.demand.savedParent = some (.fixed savedCapture) := by
  refine ⟨rfl,?_⟩
  let capture := Value.expression .held [.symbol "collapse-bind",.expression .active [],.symbol "saved-bindings"]
  let saved := (WrapperFrame.function .active scope).savedAtom
  let outer := (⟨saved,scope,[],.operandResult (some (.fixed capture))⟩ : Cursor)
  exact ⟨⟨.pending childBody,{demand with savedParent := some (.fixed capture)},EmbeddedAgain.inner,[(demand,outer)]⟩,rfl,rfl⟩

end EmbeddedAgain

end WrapperInstallation

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawFaultControls
