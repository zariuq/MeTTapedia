import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturns
import Mettapedia.Languages.MeTTa.SpaceTheory.HERawCallContinuation
import Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames
import Mettapedia.Languages.MeTTa.SpaceTheory.HERawGroundedInvocation
import Mettapedia.Languages.MeTTa.SpaceTheory.HERawInvocationSyntax
import Mettapedia.Languages.MeTTa.SpaceTheory.HERawUnify
import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawApplicability
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection

/-!
# Retained raw calls and their expression boundary

The ordinary instructions and cast returns are taken from `HELiveRawReturns`.
An interpreted application opens the shared expression delimiter. Its
ordered type search schedules the selected head, or a tuple and the
reached diagnostics. Heads and operands join the same saved continuation
after delivery, a cast, or another interpreted expression. A typed final
return with retained classes can enter equation dispatch without a
finite-frame conversion. Unmatched calls return without entering their
range. A matched result returns through its scope,
then uses the reached entry judgment. A function first executes its own
body frames. A type cast retains its entire offered word until each
occurrence returns. An unsupported instruction is still pending.

The same expression delimiter receives both raw and certified outcomes.
It excludes Empty, keeps all errors only when there is no success, and
marks an unchanged successful expression without changing its bindings.
-/

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval (NonGroundedCallRel IsErrorRel NativeBindingMode NativeValueProvenance CompletedNativeKeepRel)
open Spec.Eval.Minimal (embeddedInstruction)
open Spec.Eval.Entry (Value Rel Status ReentryPolicy Action)
open Spec.Eval.Completed (Frame Policy WorldEnvironment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open ScheduledAlternatives (Offer)
open HERawTypedPreparation (Returned CastReads Presents ReturnTo Job)
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call finalCall)
open HERawCallContinuation (Return Tail Next)
open HERawInvocationSyntax (Target MinimalEval TypedMetta LocalMinimal refusesQuery mettaEntryAction)

variable {Context Parent World : Type}

inductive Answer where
  | ordinary (result : Spec.Eval.Completed.Result)
  | raw (result : HERawEquationEntry.Result)

def Answer.value : Answer → Value
  | .ordinary (value, _) | .raw (value, _) => value

def Answer.replaceValue (answer : Answer) (value : Value) : Answer :=
  match answer with
  | .ordinary (_, frame) => .ordinary (value,frame)
  | .raw (_, frame) => .raw (value,frame)

/-- Do not silently drop a result in a different binding representation. -/
def snapshotRows : List Answer → Option (List RawBindingSnapshots.Result)
  | [] => some []
  | .raw row :: remaining => (snapshotRows remaining).map (row :: ·)
  | .ordinary _ :: _ => none

theorem snapshot_rows_from_raw (word : List RawBindingSnapshots.Result) :
    snapshotRows (word.map Answer.raw) = some word := by
  induction word with
  | nil => rfl
  | cons first remaining exactTail => simp [snapshotRows,exactTail]

def mark (original : Atom) (answer : Answer) : Answer :=
  let value := answer.value
  if !isErrorAtom value.erase && (value.erase == original) then
    answer.replaceValue (value.withStatus .held)
  else answer

theorem mark_preserves_atom (original : Atom) (answer : Answer) : (mark original answer).value.erase = answer.value.erase := by
  have replaced (value : Value) : (answer.replaceValue value).value = value := by
    cases answer with
    | ordinary result => cases result; rfl
    | raw result => cases result; rfl
  dsimp only [mark]
  split
  · rw [replaced, Value.erase_withStatus]
  · rfl

def expression : ExpressionCollection.Policy Atom Answer where
  keep := fun reply => !isEmptyAtom reply.value.erase
  isError := fun reply => isErrorAtom reply.value.erase
  mark := mark

structure ReturnDemand where
  caller : Atom
  reduced : Value
  expected : Atom
  live : List Atom

def ReturnDemand.ofCall (call : Call) (expected : Atom) : ReturnDemand := ⟨call.input.erase,call.reduced,expected,call.live⟩

def ReturnDemand.request (demand : ReturnDemand) (scope : List String) (value : Value) (bindings : Bindings) : HEPullRawCast.Request :=
  ⟨scope,demand.caller :: demand.live,value,demand.expected,bindings⟩

/-- A running function has one local chain stack. This separate list
remembers which function receives a completed nested producer. -/
abbrev FunctionParents := List (ReturnDemand × HERawFunctionFrames.Cursor)

inductive Receiver where
  | typed
  | minimal (demand : ReturnDemand) (cursor : HERawFunctionFrames.Cursor) (parents : FunctionParents)

def Receiver.parents : Receiver → FunctionParents
  | .typed => []
  | .minimal demand cursor parents => (demand,cursor) :: parents

def Receiver.localScope : Receiver → List String
  | .typed => []
  | .minimal _ cursor _ => cursor.scope

/-- A typed metta-call tests its reduced syntax before evalc reads
bindings. Minimal eval and evalc do not perform that precheck. -/
def Receiver.mayInvoke (reduced : Value) : Receiver → Prop
  | .typed => ¬IsErrorRel reduced.erase
  | .minimal .. => True

/-- Typed invocation carries the space from its type demand. An explicit
minimal eval asks the current space unless it supplies its own address. -/
def Receiver.lookupContext (site : Site Context Parent) (receiver : Receiver)
    (target : Target Context) : Context :=
  target.read (match receiver with
    | .typed => site.typeContext
    | .minimal .. => site.label)

inductive EntryOrigin where
  | callReturn
  | primitiveMetta

def EntryOrigin.Allows (origin : EntryOrigin) (policy : ReentryPolicy) (status : Status)
    (atom expected : Atom) (action : Action) : Prop :=
  match origin with
  | .callReturn => Rel policy status atom expected action
  | .primitiveMetta => mettaEntryAction policy status atom expected = action

/-- A typed entry may be at a publication boundary, or be an operand of
an already-running minimal instruction. Only the former publishes here. -/
inductive Destination (Context Parent : Type) where
  | report
  | resume (site : Site Context Parent) (demand : ReturnDemand) (receiver : Receiver)

inductive Work (Context Parent : Type) where
  | live (work : HELiveRawReturns.Work Context Parent)
  | invoke (site : Site Context Parent) (call : Call) (receiver : Receiver := .typed)
      (targetSpace : Target Context := .current)
  | equationResult (site : Site Context Parent) (demand : ReturnDemand) (body : HERawEquationEntry.Match)
      (receiver : Receiver := .typed)
  | returned (site : Site Context Parent) (demand : ReturnDemand) (value : Value) (classes : RawBindingScopeExit.Frame)
  | entry (site : Site Context Parent) (demand : ReturnDemand) (value : Value) (classes : RawBindingScopeExit.Frame)
      (destination : Destination Context Parent := .report) (origin : EntryOrigin := .callReturn)
  | castReturn (site : Site Context Parent) (raw : HEPullRawCast.Result)
      (destination : Destination Context Parent := .report)
  | collectedEntry (destination : Destination Context Parent) (answer : Answer)
  | captureBindings (site : Site Context Parent) (demand : ReturnDemand) (receiver : Receiver)
      (caller : RawBindingScopeExit.Frame) (answers : List Answer)
  | functionBody (site : Site Context Parent) (demand : ReturnDemand) (cursor : HERawFunctionFrames.Cursor)
      (classes : RawBindingScopeExit.Frame) (parents : FunctionParents := [])
  | functionChild (site : Site Context Parent) (demand : ReturnDemand) (cursor : HERawFunctionFrames.Cursor)
      (value : Value) (classes : RawBindingScopeExit.Frame) (parents : FunctionParents := [])
  | functionValue (site : Site Context Parent) (demand : ReturnDemand) (cursor : HERawFunctionFrames.Cursor)
      (value : Value) (classes : RawBindingScopeExit.Frame) (parents : FunctionParents := [])
  | select (site : Site Context Parent) (written : HERawTypedPreparation.Site) (classes : RawBindingScopeExit.Frame)
  | offer (site : Site Context Parent) (written : HERawTypedPreparation.Site) (caller : RawBindingScopeExit.Frame)
      (candidate : HEPullRawApplicability.Offer)
  | evaluate (site : Site Context Parent) (target : Return) (classes : RawBindingScopeExit.Frame)
  | castArgument (site : Site Context Parent) (target : Return) (raw : HEPullRawCast.Result)
  | collectedArgument (site : Site Context Parent) (target : Return) (result : Answer)
  | rejoin (site : Site Context Parent) (target : Return) (value : Value) (classes : RawBindingScopeExit.Frame)
  | exposeTail (site : Site Context Parent) (tail : Tail) (classes : RawBindingScopeExit.Frame)
  | returnValue (site : Site Context Parent) (value : Value) (classes : RawBindingScopeExit.Frame)
  | nativeOccurrence (site : Site Context Parent) (receiver : Receiver) (call : Call)
      (mode : NativeBindingMode) (provenance : NativeValueProvenance) (reply : HERawGroundedInvocation.NativeOccurrence)
  | unifyOccurrence (site : Site Context Parent) (receiver : Receiver) (demand : ReturnDemand)
      (caller : RawBindingScopeExit.Frame) (reply : HERawUnify.Reply)
  | produced (site : Site Context Parent) (receiver : Receiver) (demand : ReturnDemand)
      (provenance : NativeValueProvenance) (value : Value) (classes : RawBindingScopeExit.Frame)

def mapLive : Offer (HELiveRawReturns.Work Context Parent) Spec.Eval.Completed.Result → Offer (Work Context Parent) Answer
  | .pending work => .pending (.live work)
  | .finished result => .finished (.ordinary result)

def opened (site : Site Context Parent) (call : Call) (receiver : Receiver) :
    HERawEquationEntry.Dispatch → List (Offer (Work Context Parent) Answer)
  | .unchanged (value,classes) => [.pending (match receiver with
    | .typed => .returnValue site value classes
    | .minimal demand cursor parents => .functionValue site demand cursor (.ofAtom Atom.notReducible) classes parents)]
  | .bodies expected work =>
    work.map (fun body => .pending (.equationResult site (ReturnDemand.ofCall call expected) body receiver))

def castReturns (site : Site Context Parent) (word : List HEPullRawCast.Result)
    (destination : Destination Context Parent := .report) : List (Offer (Work Context Parent) Answer) :=
  word.map (fun raw => .pending (.castReturn site raw destination))

def afterReturn (site : Site Context Parent) (demand : ReturnDemand) (value : Value)
    (kept : RawBindingScopeExit.Frame) : List (Offer (Work Context Parent) Answer) :=
  if value.erase = Atom.notReducible then [.finished (.raw (demand.reduced,kept))]
  else [.pending (.entry site demand value kept)]

def evalCall (demand : ReturnDemand) (cursor : HERawFunctionFrames.Cursor) (operand : Value)
    (frame : RawBindingScopeExit.Frame) : Call :=
  ⟨operand,Atom.undefinedType,demand.caller :: cursor.atom.erase :: demand.live,cursor.scope,frame⟩

def receiveProduced (site : Site Context Parent) (demand : ReturnDemand) (value : Value)
    (frame : RawBindingScopeExit.Frame) : Receiver → Work Context Parent
  | .typed => .returned site demand value frame
  | .minimal demand cursor parents => .functionValue site demand cursor value frame parents

def Destination.deliver (value : Value) (frame : RawBindingScopeExit.Frame) :
    Destination Context Parent → List (Offer (Work Context Parent) Answer)
  | .report => [.finished (.raw (value,frame))]
  | .resume site demand receiver => [.pending (receiveProduced site demand value frame receiver)]

def Destination.collector : Destination Context Parent → Option (Answer → Work Context Parent)
  | .report => none
  | destination@(.resume ..) => some (.collectedEntry destination)

/-- The child checks its own demand in the addressed space. Its receiver
still carries the original site and scope for the subsequent work. -/
def mettaChild (site : Site Context Parent) (demand : ReturnDemand) (receiver : Receiver) (input operand : Value)
    (expected : Atom) (context : Context) (frame : RawBindingScopeExit.Frame) : Work Context Parent :=
  .entry ((site.withTypeContext context).retaining receiver.localScope)
    ⟨operand.erase,operand,expected,input.erase :: demand.caller :: demand.live⟩ operand frame
    (.resume site demand receiver) .primitiveMetta

def terminalResult (site : Site Context Parent) (call : Call) (value : Value) :
    Receiver → Work Context Parent
  | .typed =>
    .returnValue site (if value.erase = Atom.notReducible then call.reduced else value) call.frame
  | .minimal demand cursor parents => .functionValue site demand cursor value call.frame parents

def nativeOffers (site : Site Context Parent) (receiver : Receiver) (call : Call) (mode : NativeBindingMode)
    (provenance : NativeValueProvenance) : HERawGroundedInvocation.Outcome → List (Offer (Work Context Parent) Answer)
  | .terminal value => [.pending (terminalResult site call value receiver)]
  | .occurrences word => word.map fun reply => .pending (.nativeOccurrence site receiver call mode provenance reply)

def unifyOffers (site : Site Context Parent) (receiver : Receiver) (demand : ReturnDemand)
    (caller : RawBindingScopeExit.Frame) (word : List HERawUnify.Reply) : List (Offer (Work Context Parent) Answer) :=
  word.map fun reply => .pending (.unifyOccurrence site receiver demand caller reply)

def functionHead (value : Value) : Prop := ∃ tail, value.erase = .expression (.symbol "function" :: tail)

def applicability (written : HERawTypedPreparation.Site) (outer : List String) (record : Bindings) :
    HEPullRawApplicability.Request :=
  ⟨outer ++ written.scope,written.live,written.operator,written.arguments,written.expected,record⟩

def activationOffers (site : Site Context Parent) (written : HERawTypedPreparation.Site)
    (caller : RawBindingScopeExit.Frame) (word : List HEPullRawApplicability.Offer) :
    List (Offer (Work Context Parent) Answer) :=
  word.map fun candidate => .pending (.offer site written caller candidate)

def afterArgument (site : Site Context Parent) (visible : List String) (frame : RawBindingScopeExit.Frame) :
    Next → Work Context Parent
  | .stopped (value,bindings) => .returnValue site value bindings
  | .arguments tail => .exposeTail site tail frame
  | .invoke call => .invoke site {call with scope := visible ++ call.scope}

def written (status : Status) (head : Value) (operands : List Value) (expected : Atom) (live : List Atom) :
    HERawTypedPreparation.Site := ⟨live,[],status,head,operands,expected⟩

inductive Opens (policy : Policy) (dispatch : Spec.Eval.GroundedDispatch) :
    ExpressionCollection.Opening (Session World Parent) (Work Context Parent) Atom Answer where
  | range {site demand before frame status head arguments destination origin} :
      origin.Allows policy.reentry status (Value.expression status (head :: arguments)).erase demand.expected .interpret →
      Opens policy dispatch before (.entry site demand (.expression status (head :: arguments)) frame destination origin)
        ⟨(Value.expression status (head :: arguments)).erase,
          [.select site (written status head arguments demand.expected (demand.caller :: demand.live)) frame],
          .selected destination.collector⟩ before
  | argument {site target before frame status head arguments} :
      target.demand.1 = .expression status (head :: arguments) →
      Rel policy.reentry status (Value.expression status (head :: arguments)).erase target.demand.2 .interpret →
      Opens policy dispatch before (.evaluate site target frame)
        ⟨(Value.expression status (head :: arguments)).erase,[.select (site.retaining target.scope)
          (written status head arguments target.demand.2 target.live) frame],
          .selected (some (.collectedArgument site target))⟩ before
  | bodyCapture {site demand cursor frame parents status operand installed before} :
      cursor.atom = .expression status [.symbol "collapse-bind",operand] →
      HERawFunctionFrames.install cursor.scope operand [] = some installed →
      Opens policy dispatch before (.functionBody site demand cursor frame parents)
        ⟨operand.erase,[.functionBody site demand installed.asOperand frame],
          .batch (.captureBindings site demand (.minimal demand cursor parents) frame)⟩ before
  | invokedCapture {site receiver targetSpace call before status operand visible installed} :
      receiver.mayInvoke call.reduced → ¬Spec.Eval.Minimal.HostCall dispatch call.input.erase →
      call.input = .expression status [.symbol "collapse-bind",operand] →
      site.visible before = some visible →
      HERawFunctionFrames.install (visible ++ receiver.localScope ++ call.scope) operand [] = some installed →
      Opens policy dispatch before (.invoke site call receiver targetSpace)
        ⟨operand.erase,[.functionBody site (ReturnDemand.ofCall call call.range) installed.asOperand call.frame],
          .batch (.captureBindings site (ReturnDemand.ofCall call call.range) receiver call.frame)⟩ before

inductive Instruction [DecidableEq Parent] (env : WorldEnvironment Context World) (policy : Policy)
    (casts : Context → CastReads World) (bounds : Nat) :
    ScheduledAlternatives.Instruction (Session World Parent) (Work Context Parent) Answer where
  | live {work before word after} : HELiveRawReturns.Instruction env policy casts work before word after →
      Instruction env policy casts bounds (.live work) before (word.map mapLive) after
  | resume {site after before call} :
      site.continuation = [] → after.frame ≠ [] → finalCall site.target after = some call →
      Instruction env policy casts bounds (.live (.resumeParent site after)) before [.pending (.invoke site call)] before
  | stop {site after before} : site.continuation = [] → after.frame ≠ [] → site.target.DependentStop after.value →
      Instruction env policy casts bounds (.live (.resumeParent site after)) before [.finished (.raw (after.value,after.frame))] before
  | typedError {site call before targetSpace} :
      IsErrorRel call.reduced.erase →
      Instruction env policy casts bounds (.invoke site call .typed targetSpace) before
        [.pending (.returnValue site call.reduced call.frame)] before
  | query {site receiver targetSpace call before reached decision} :
      receiver.mayInvoke call.reduced → NonGroundedCallRel env.dispatch call.input.erase →
      refusesQuery call.input.erase = false →
      HERawEquationEntry.Enter call (env.view before.ambient (receiver.lookupContext site targetSpace)) before.names bounds decision reached →
      Instruction env policy casts bounds (.invoke site call receiver targetSpace) before
        (opened site call receiver decision) {before with names := reached}
  | variableRefusal {site receiver targetSpace call before} :
      receiver.mayInvoke call.reduced → NonGroundedCallRel env.dispatch call.input.erase →
      refusesQuery call.input.erase = true →
      Instruction env policy casts bounds (.invoke site call receiver targetSpace) before
        [.pending (terminalResult site call (.ofAtom Atom.notReducible) receiver)] before
  | equationResult {site demand work before merged receiver} :
      Presents work.record merged →
      Instruction env policy casts bounds (.equationResult site demand work receiver) before
        [.pending (.produced site receiver demand .emitted (.ofAtom work.result) merged)] before
  | bodyTerminal {site demand cursor frame before schedule value kept parents} :
      embeddedInstruction cursor.atom.erase = false →
      RawBindingScopeExit.Exits frame cursor.scope.contains schedule cursor.atom value kept →
      Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before
        [.pending (.functionChild site demand cursor value kept parents)] before
  | chainNext {site demand cursor frame before chain remaining value installed parents} :
      cursor.chains = chain :: remaining →
      HERawFunctionFrames.resumeChain cursor.outside chain remaining value cursor.finish = some installed →
      Instruction env policy casts bounds (.functionChild site demand cursor value frame parents) before
        [.pending (.functionBody site demand installed frame parents)] before
  | functionDone {site demand cursor frame before value result} :
      cursor.finish = .functionResult →
      cursor.chains = [] → HERawFunctionFrames.complete demand.caller value = .returned result →
      Instruction env policy casts bounds (.functionChild site demand cursor value frame) before
        [.pending (.returned site demand result frame)] before
  | functionDoneInside {site demand cursor frame before value result outer saved parents} :
      cursor.finish = .functionResult →
      cursor.chains = [] → HERawFunctionFrames.complete demand.caller value = .returned result →
      Instruction env policy casts bounds (.functionChild site demand cursor value frame ((outer,saved) :: parents)) before
        [.pending (.functionValue site outer saved result frame parents)] before
  | functionAgain {site demand cursor frame before value operand installed parents} :
      cursor.finish = .functionResult →
      cursor.chains = [] → HERawFunctionFrames.complete demand.caller value = .runAgain operand →
      HERawFunctionFrames.install cursor.outside operand [] = some installed →
      Instruction env policy casts bounds (.functionChild site demand cursor value frame parents) before
        [.pending (.functionBody site demand installed frame parents)] before
  | operandDone {site demand cursor frame before value} :
      cursor.finish = .operandResult → cursor.chains = [] →
      Instruction env policy casts bounds (.functionChild site demand cursor value frame) before
        [.finished (.raw (value,frame))] before
  | functionInvoke {site demand cursor frame operand targetSpace before parents} :
      MinimalEval env.services.contextPayload cursor.atom operand targetSpace →
      Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before
        [.pending (.invoke site (evalCall demand cursor operand frame) (.minimal demand cursor parents) targetSpace)] before
  | functionMetta {site demand cursor frame operand expected context before parents} :
      TypedMetta env.services.contextPayload cursor.atom operand expected context →
      Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before
        [.pending (mettaChild site demand (.minimal demand cursor parents) cursor.atom operand expected context frame)] before
  | invokeMetta {site receiver targetSpace call before operand expected context} :
      receiver.mayInvoke call.reduced →
      ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase →
      TypedMetta env.services.contextPayload call.input operand expected context →
      Instruction env policy casts bounds (.invoke site call receiver targetSpace) before
        [.pending (mettaChild site (ReturnDemand.ofCall call call.range) receiver call.input operand expected context call.frame)] before
  | functionLocal {site demand cursor frame result before parents} :
      LocalMinimal (env.services.contextPayload site.label) cursor.atom result →
      Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before
        [.pending (.functionValue site demand cursor result frame parents)] before
  | embeddedLocal {site receiver targetSpace call before result} :
      receiver.mayInvoke call.reduced →
      ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase →
      LocalMinimal (env.services.contextPayload site.label) call.input result →
      Instruction env policy casts bounds (.invoke site call receiver targetSpace) before
        [.pending (receiveProduced site (ReturnDemand.ofCall call call.range) result call.frame receiver)] before
  | functionUnify {site demand cursor frame before parents word} :
      HERawUnify.Reads env.dispatch bounds frame cursor.atom word →
      Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before
        (unifyOffers site (.minimal demand cursor parents) demand frame word) before
  | invokeUnify {site receiver targetSpace call before word} :
      receiver.mayInvoke call.reduced →
      ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase →
      HERawUnify.Reads env.dispatch bounds call.frame call.input word →
      Instruction env policy casts bounds (.invoke site call receiver targetSpace) before
        (unifyOffers site receiver (ReturnDemand.ofCall call call.range) call.frame word) before
  | unifyOccurrence {site receiver demand caller reply before value frame} :
      HERawUnify.Returns caller reply value frame →
      Instruction env policy casts bounds (.unifyOccurrence site receiver demand caller reply) before
        [.pending (receiveProduced site demand value frame receiver)] before
  | functionValue {site demand cursor value frame before schedule projected kept parents} :
      RawBindingScopeExit.Exits frame cursor.scope.contains schedule value projected kept →
      Instruction env policy casts bounds (.functionValue site demand cursor value frame parents) before
        [.pending (.functionChild site demand cursor projected kept parents)] before
  | grounded {site receiver targetSpace call before after mode provenance outcome} :
      receiver.mayInvoke call.reduced →
      HERawGroundedInvocation.Enter env (receiver.lookupContext site targetSpace) before.ambient call bounds mode provenance outcome after →
      Instruction env policy casts bounds (.invoke site call receiver targetSpace) before
        (nativeOffers site receiver call mode provenance outcome) {before with ambient := after}
  | nativeOccurrence {site receiver call before mode provenance reply frame} :
      HERawGroundedInvocation.Reached call.frame reply.2 frame →
      Instruction env policy casts bounds (.nativeOccurrence site receiver call mode provenance reply) before
        [.pending (.produced site receiver (ReturnDemand.ofCall call call.range) provenance
          (HERawGroundedInvocation.readValue mode frame reply.1) frame)] before
  | emittedValue {site receiver demand before value frame} :
      ¬functionHead value →
      Instruction env policy casts bounds (.produced site receiver demand .emitted value frame) before
        [.pending (receiveProduced site demand value frame receiver)] before
  | emittedFunction {site receiver demand before value frame visible status bodyStatus children cursor schedule leaf kept} :
      value = .expression status [.symbol "function",.expression bodyStatus children] →
      site.visible before = some visible →
      HERawFunctionFrames.install (visible ++ receiver.localScope ++ atomVariables demand.caller)
        (.expression bodyStatus children) [] = some cursor →
      RawBindingScopeExit.Exits frame (visible ++ receiver.localScope ++ atomVariables demand.caller).contains schedule
        cursor.atom leaf kept →
      Instruction env policy casts bounds (.produced site receiver demand .emitted value frame) before
        [.pending (.functionBody site demand {cursor with atom := leaf} kept receiver.parents)] before
  | completedMinimal {site demand cursor producer before value frame parents} :
      Instruction env policy casts bounds
        (.produced site (.minimal demand cursor parents) producer .completed value frame) before
        [.pending (.functionValue site demand cursor value frame parents)] before
  | completedKeep {site demand before value frame} :
      CompletedNativeKeepRel value.erase demand.expected →
      Instruction env policy casts bounds (.produced site .typed demand .completed value frame) before
        [.pending (.returnValue site value frame)] before
  | completedCast {site demand before value frame visible record reached word} :
      ¬CompletedNativeKeepRel value.erase demand.expected → site.visible before = some visible → Presents record frame →
      HEPullRawCast.Read ((casts site.typeContext).snapshot before.ambient) (casts site.typeContext).source (casts site.typeContext).bounds
        (demand.request visible value record) before.names reached word →
      Instruction env policy casts bounds (.produced site .typed demand .completed value frame) before
        (castReturns site word) {before with names := reached}
  | projectReturn {site demand value frame before visible schedule projected kept} :
      site.visible before = some visible →
      RawBindingScopeExit.Exits frame visible.contains schedule value projected kept →
      Instruction env policy casts bounds (.returned site demand value frame) before (afterReturn site demand projected kept) before
  | deliver {site demand value frame before destination origin} :
      origin.Allows policy.reentry value.status value.erase demand.expected .deliver →
      Instruction env policy casts bounds (.entry site demand value frame destination origin) before
        (destination.deliver value frame) before
  | cast {site demand value frame before visible record reached word destination origin} :
      origin.Allows policy.reentry value.status value.erase demand.expected .cast →
      site.visible before = some visible → Presents record frame →
      HEPullRawCast.Read ((casts site.typeContext).snapshot before.ambient) (casts site.typeContext).source (casts site.typeContext).bounds
        (demand.request visible value record) before.names reached word →
      Instruction env policy casts bounds (.entry site demand value frame destination origin) before
        (castReturns site word destination) {before with names := reached}
  | finishCast {site raw before visible frame schedule value kept destination} :
      site.visible before = some visible → Presents raw.2 frame →
      RawBindingScopeExit.Exits frame visible.contains schedule raw.1 value kept →
      Instruction env policy casts bounds (.castReturn site raw destination) before (destination.deliver value kept) before
  | collectedEntry {destination value frame before} :
      Instruction env policy casts bounds (.collectedEntry destination (.raw (value,frame))) before
        (destination.deliver value frame) before
  | captureBindings {site demand receiver caller answers rows before} :
      snapshotRows answers = some rows →
      Instruction env policy casts bounds (.captureBindings site demand receiver caller answers) before
        [.pending (receiveProduced site demand (RawBindingSnapshots.capture before.snapshots rows).1 caller receiver)]
        {before with snapshots := (RawBindingSnapshots.capture before.snapshots rows).2}
  | select {site written before frame visible record word reached} :
      site.visible before = some visible → Presents record frame →
      HEPullRawApplicability.Reads ((casts site.typeContext).snapshot before.ambient) (casts site.typeContext).source
        (casts site.typeContext).bounds
        (applicability written visible record) before.names word reached →
      Instruction env policy casts bounds (.select site written frame) before
        (activationOffers site written frame word) {before with names := reached}
  | functionOffer {site written caller signature record frame before} :
      Presents record frame →
      Instruction env policy casts bounds (.offer site written caller (.invoke signature record)) before
        [.pending (.evaluate site (.typed (.head ⟨written,signature⟩)) frame)] before
  | tupleOffer {site written frame before} :
      Instruction env policy casts bounds (.offer site written frame .tuple) before
        [.pending (.evaluate site (.initialTuple written) frame)] before
  | diagnosticOffer {site written caller error record frame before} :
      Presents record frame →
      Instruction env policy casts bounds (.offer site written caller (.diagnostic error record)) before
        [.pending (.returnValue site (.ofAtom error) frame)] before
  | keepArgument {site target before frame} :
      Rel policy.reentry target.demand.1.status target.demand.1.erase target.demand.2 .deliver →
      Instruction env policy casts bounds (.evaluate site target frame) before
        [.pending (.rejoin site target target.demand.1 frame)] before
  | castArgument {site target before frame visible record reached word} :
      Rel policy.reentry target.demand.1.status target.demand.1.erase target.demand.2 .cast →
      site.visible before = some visible → Presents record frame →
      HEPullRawCast.Read ((casts site.typeContext).snapshot before.ambient) (casts site.typeContext).source (casts site.typeContext).bounds
        (target.cast visible record) before.names reached word →
      Instruction env policy casts bounds (.evaluate site target frame) before
        (word.map fun raw => .pending (.castArgument site target raw)) {before with names := reached}
  | castArrived {site target before raw frame} :
      Presents raw.2 frame →
      Instruction env policy casts bounds (.castArgument site target raw) before
        [.pending (.rejoin site target raw.1 frame)] before
  | childrenArrived {site target before value frame} :
      Instruction env policy casts bounds (.collectedArgument site target (.raw (value,frame))) before
        [.pending (.rejoin site target value frame)] before
  | rejoin {site target before frame value visible schedule out kept} :
      site.visible before = some visible →
      RawBindingScopeExit.Exits frame (visible ++ target.scope).contains schedule value out kept →
      Instruction env policy casts bounds (.rejoin site target value frame) before
        [.pending (afterArgument site visible kept (target.proceed out kept))] before
  | openTail {site tail before frame visible schedule exposed kept target} :
      site.visible before = some visible →
      RawBindingScopeExit.Exits frame (visible ++ tail.scope).contains schedule tail.packet exposed kept →
      tail.openNext exposed = some target →
      Instruction env policy casts bounds (.exposeTail site tail frame) before
        [.pending (.evaluate site target kept)] before
  | returnValue {site before frame value visible schedule out kept} :
      site.visible before = some visible →
      RawBindingScopeExit.Exits frame visible.contains schedule value out kept →
      Instruction env policy casts bounds (.returnValue site value frame) before [.finished (.raw (out,kept))] before

variable [DecidableEq Parent]

theorem selected_function_schedules_only_its_head {env : WorldEnvironment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {written : HERawTypedPreparation.Site}
    {before : Session World Parent} {caller frame : RawBindingScopeExit.Frame} {visible : List String}
    {incoming selected : Bindings} {signature : Spec.Eval.SelectedTypePolicy} {word : List HEPullRawApplicability.Offer}
    {reached : TypeReadSupply.Supply}
    (live : site.visible before = some visible) (represents : Presents incoming caller)
    (read : HEPullRawApplicability.Reads ((casts site.typeContext).snapshot before.ambient) (casts site.typeContext).source
      (casts site.typeContext).bounds
      (applicability written visible incoming) before.names word reached)
    (found : Spec.Eval.Completed.CallOffer.invoke signature selected ∈ word) (retained : Presents selected frame) :
    Instruction env policy casts bounds (.select site written caller) before
      [.pending (.offer site written caller (.invoke signature selected))] {before with names := reached} ∧
    Instruction env policy casts bounds (.offer site written caller (.invoke signature selected))
      {before with names := reached} [.pending (.evaluate site (.typed (.head ⟨written,signature⟩)) frame)]
      {before with names := reached} := by
  rw [HEPullApplicability.Search.commits read found] at read
  exact ⟨.select live represents read, .functionOffer retained⟩

theorem interpreted_argument_cannot_use_a_direct_offer {env : WorldEnvironment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {target : Return}
    {before after : Session World Parent} {frame : RawBindingScopeExit.Frame} {word : List (Offer (Work Context Parent) Answer)}
    (nested : Rel policy.reentry target.demand.1.status target.demand.1.erase target.demand.2 .interpret) :
    ¬ Instruction env policy casts bounds (.evaluate site target frame) before word after := by
  intro direct
  cases direct with
  | keepArgument ready => cases Spec.Eval.Entry.functional nested ready
  | castArgument ready _ _ _ => cases Spec.Eval.Entry.functional nested ready

theorem rejoin_reads_the_reached_scope {env : WorldEnvironment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds : Nat} {site : Site Context Parent} {target : Return} {value : Value}
    {before after : Session World Parent} {frame : RawBindingScopeExit.Frame} {word : List (Offer (Work Context Parent) Answer)} :
    Instruction env policy casts bounds (.rejoin site target value frame) before word after ↔
      after = before ∧ ∃ visible schedule out kept, site.visible before = some visible ∧
        RawBindingScopeExit.Exits frame (visible ++ target.scope).contains schedule value out kept ∧
        word = [.pending (afterArgument site visible kept (target.proceed out kept))] := by
  constructor
  · intro ran
    cases ran with
    | rejoin live projection => exact ⟨rfl,_,_,_,_,live,projection,rfl⟩
  · rintro ⟨rfl,_,_,_,_,live,projection,rfl⟩
    exact .rejoin live projection

theorem missing_equation_does_not_retry_range {env : WorldEnvironment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds : Nat} {site : Site Context Parent} {call : Call} {before after : Session World Parent} {result : HERawEquationEntry.Result}
    (clean : ¬IsErrorRel call.reduced.erase)
    (ordinary : NonGroundedCallRel env.dispatch call.input.erase)
    (queries : refusesQuery call.input.erase = false)
    (ran : Instruction env policy casts bounds (.invoke site call) before [.pending (.returnValue site result.1 result.2)] after) :
    result = (call.reduced,call.frame) ∧ ∃ incoming,
      Presents incoming call.frame ∧ HERawEquationEntry.capture call incoming (env.view before.ambient site.typeContext) before.names bounds =
        some ([],after.names) := by
  generalize surface : ([.pending (.returnValue site result.1 result.2)] : List (Offer (Work Context Parent) Answer)) = word at ran
  cases ran with
  | @query _ _ _ _ _ reached decision _ _ _ read =>
    cases decision with
    | unchanged reply =>
      obtain ⟨value,frame⟩ := result
      obtain ⟨value',frame'⟩ := reply
      change [Offer.pending (Work.returnValue site value frame)] = [.pending (.returnValue site value' frame')] at surface
      cases surface
      exact HERawEquationEntry.unchanged_requires_completed_absence read
    | bodies expected jobs =>
      cases jobs <;> simp [opened] at surface
  | grounded _ host => exact (ordinary.1 host.host).elim
  | embeddedLocal _ _ ran =>
    have both := ordinary.2.symm.trans ran.embedded
    cases both
  | invokeUnify _ _ ran =>
    have both := ordinary.2.symm.trans ran.embedded
    cases both
  | invokeMetta _ _ ran =>
    have both := ordinary.2.symm.trans ran.embedded
    cases both
  | typedError failed => exact (clean failed).elim
  | variableRefusal _ _ notAllowed => rw [queries] at notAllowed; cases notAllowed

omit [DecidableEq Parent] in
theorem native_refusal_has_two_receivers (site : Site Context Parent) (call : Call)
    (demand : ReturnDemand) (cursor : HERawFunctionFrames.Cursor) (parents : FunctionParents) :
    terminalResult site call (.ofAtom Atom.notReducible) .typed = .returnValue site call.reduced call.frame ∧
      terminalResult site call (.ofAtom Atom.notReducible) (.minimal demand cursor parents) =
        .functionValue site demand cursor (.ofAtom Atom.notReducible) call.frame parents := by
  simp [terminalResult, Value.erase_ofAtom]

omit [DecidableEq Parent] in
theorem native_offers_do_not_publish (site : Site Context Parent) (receiver : Receiver)
    (call : Call) (mode : NativeBindingMode) (provenance : NativeValueProvenance)
    (outcome : HERawGroundedInvocation.Outcome) :
    (nativeOffers site receiver call mode provenance outcome).filterMap Offer.answer? = [] := by
  cases outcome <;> simp [nativeOffers, List.filterMap_map, Function.comp_def, Offer.answer?]

omit [DecidableEq Parent] in
theorem native_batch_runs_from_the_top (site : Site Context Parent) (receiver : Receiver)
    (call : Call) (mode : NativeBindingMode) (provenance : NativeValueProvenance)
    (word : List HERawGroundedInvocation.NativeOccurrence) (rest : List (Work Context Parent)) :
    ((nativeOffers site receiver call mode provenance (.occurrences word)).filterMap Offer.work?).reverse ++ rest =
      word.reverse.map (Work.nativeOccurrence site receiver call mode provenance) ++ rest := by
  have ordered : (nativeOffers site receiver call mode provenance (.occurrences word)).filterMap Offer.work? =
      word.map (Work.nativeOccurrence site receiver call mode provenance) := by
    simp [nativeOffers, List.filterMap_map, Function.comp_def, Offer.work?]
  rw [ordered, List.map_reverse]

omit [DecidableEq Parent] in
theorem unify_offers_remain_pending (site : Site Context Parent) (receiver : Receiver) (demand : ReturnDemand)
    (caller : RawBindingScopeExit.Frame) (word : List HERawUnify.Reply) :
    (unifyOffers site receiver demand caller word).filterMap Offer.answer? = [] := by
  simp [unifyOffers, List.filterMap_map, Function.comp_def, Offer.answer?]

theorem unify_occurrence_returns_through_its_receiver
    {env : WorldEnvironment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds : Nat} {site : Site Context Parent} {receiver : Receiver} {demand : ReturnDemand}
    {caller : RawBindingScopeExit.Frame} {reply : HERawUnify.Reply} {before after : Session World Parent}
    {word : List (Offer (Work Context Parent) Answer)} :
    Instruction env policy casts bounds (.unifyOccurrence site receiver demand caller reply) before word after ↔
      after = before ∧ ∃ value frame, HERawUnify.Returns caller reply value frame ∧
        word = [.pending (receiveProduced site demand value frame receiver)] := by
  constructor
  · intro ran
    cases ran with
    | unifyOccurrence returned => exact ⟨rfl,_,_,returned,rfl⟩
  · rintro ⟨rfl,_,_,returned,rfl⟩
    exact .unifyOccurrence returned

theorem deliver_does_not_reopen {env : WorldEnvironment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand} {before after : Session World Parent}
    {value : Value} {frame : RawBindingScopeExit.Frame} {word : List (Offer (Work Context Parent) Answer)}
    (kept : Rel policy.reentry value.status value.erase demand.expected .deliver)
    (ran : Instruction env policy casts bounds (.entry site demand value frame) before word after) :
    after = before ∧ word = [.finished (.raw (value,frame))] := by
  cases ran with
  | deliver _ => exact ⟨rfl,rfl⟩
  | cast compared _ _ _ => cases Spec.Eval.Entry.functional kept compared

theorem casting_only_issues_pending {env : WorldEnvironment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand} {before after : Session World Parent}
    {value : Value} {frame : RawBindingScopeExit.Frame} {word : List (Offer (Work Context Parent) Answer)}
    (entered : Rel policy.reentry value.status value.erase demand.expected .cast)
    (ran : Instruction env policy casts bounds (.entry site demand value frame) before word after) :
    word.filterMap Offer.answer? = [] := by
  cases ran with
  | deliver kept => cases Spec.Eval.Entry.functional entered kept
  | cast _ _ _ _ => simp [castReturns, List.filterMap_map, Function.comp_def, Offer.answer?]

theorem capture_uses_the_reached_world_and_the_original_caller
    {env : WorldEnvironment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand} {receiver : Receiver}
    {caller : RawBindingScopeExit.Frame} {answers : List Answer} {before after : Session World Parent}
    {word : List (Offer (Work Context Parent) Answer)}
    (ran : Instruction env policy casts bounds (.captureBindings site demand receiver caller answers) before word after) :
    after.ambient = before.ambient ∧ after.names = before.names ∧ after.parentScope = before.parentScope ∧
      ∃ rows, snapshotRows answers = some rows ∧
        after.snapshots = before.snapshots ++ (RawBindingSnapshots.survivors rows).map Prod.snd ∧
        word = [.pending (receiveProduced site demand (RawBindingSnapshots.capture before.snapshots rows).1 caller receiver)] := by
  cases ran with
  | captureBindings raw => exact ⟨rfl,rfl,rfl,_,raw,RawBindingSnapshots.capture_store ..,rfl⟩

omit [DecidableEq Parent] in
theorem sentinel_does_not_reenter (site : Site Context Parent) (demand : ReturnDemand) (value : Value)
    (kept : RawBindingScopeExit.Frame) (sentinel : value.erase = Atom.notReducible) :
    afterReturn site demand value kept = [.finished (.raw (demand.reduced,kept))] := by
  simp [afterReturn,sentinel]

abbrev machineInstruction (env : WorldEnvironment Context World) (policy : Policy) (casts : Context → CastReads World) (bounds : Nat) :=
  ExpressionCollection.Instruction (Instruction (Parent := Parent) env policy casts bounds) expression (Opens policy env.dispatch)

#print axioms mark_preserves_atom
#print axioms snapshot_rows_from_raw
#print axioms selected_function_schedules_only_its_head
#print axioms interpreted_argument_cannot_use_a_direct_offer
#print axioms rejoin_reads_the_reached_scope
#print axioms missing_equation_does_not_retry_range
#print axioms native_refusal_has_two_receivers
#print axioms native_offers_do_not_publish
#print axioms native_batch_runs_from_the_top
#print axioms unify_offers_remain_pending
#print axioms unify_occurrence_returns_through_its_receiver
#print axioms deliver_does_not_reopen
#print axioms casting_only_issues_pending
#print axioms capture_uses_the_reached_world_and_the_original_caller
#print axioms sentinel_does_not_reenter

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
