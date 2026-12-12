module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturns
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawCallContinuation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawFunctionFrames
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawWrapperSections
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawGroundedInvocation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawInvocationSyntax
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawPrimitiveFaults
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawNativePrimitive
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeReadback
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawStackDepth
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawUnify
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullRawApplicability
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection

@[expose] public section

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
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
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
open HERawRangeContinuation (Args Resumption ReturnLayout ReturnAction)

variable {Context Parent World : Type}

/-- The reached space supplies its ordered query in addition to the
read-only space view used by type declarations and host operations. -/
structure Environment (Context World : Type) extends WorldEnvironment Context World where
  equations : World → Context → OrderedSpaceReads.Reader
  classes : World → Context → RawBindingReconciliation.Profile
  produceGrounded : HERawGroundedInvocation.Production Context World := fun _ _ _ _ _ => False
  diagnostics : HERawPrimitiveFaults.Access World toWorldEnvironment.services.contextPayload :=
    .structural toWorldEnvironment.services.contextPayload
  callNative : HERawNativePrimitive.Production Context World := fun _ _ _ _ _ _ _ => False
  rangeReturnToken : GroundedValue := .custom "NativeFunc" "metta_call_return"
  maxStackDepth : Nat := 0

def Environment.bindingProfile (env : Environment Context World) (state : Session World Parent)
    (label : Context) : RawBindingReconciliation.Profile :=
  state.bindingProfile.getD (env.classes state.ambient label)

def Environment.readEquation (env : Environment Context World) (state : Session World Parent)
    (label : Context) (bounds : Nat) (call : Call) : Option (HERawSpaceQuery.Dispatch × TypeReadSupply.Supply) :=
  HERawSpaceQuery.dispatchFrom (env.equations state.ambient label) (env.bindingProfile state label) bounds call state.names

abbrev Environment.groundedAt (env : Environment Context World) (state : Session World Parent)
    (label : Context) (call : Call) (bounds : Nat) (mode : NativeBindingMode) (provenance : NativeValueProvenance)
    (outcome : HERawGroundedInvocation.Outcome) (after : World) : Prop :=
  HERawGroundedInvocation.Enter env.toWorldEnvironment env.produceGrounded (env.bindingProfile {state with ambient := after} label)
    label state.ambient call bounds mode provenance outcome after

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
  savedParent : Option HERawFunctionFrames.SavedParent := none

def ReturnDemand.ofCall (call : Call) (expected : Atom) : ReturnDemand :=
  ⟨call.input.erase,call.reduced,expected,call.live,some (.fixed call.input)⟩

/-- Authored root syntax protects its names, but is not a parent atom. -/
def ReturnDemand.atRoot (input : Value) : ReturnDemand :=
  ⟨input.erase,input,Atom.undefinedType,[],some .unparented⟩

def ReturnDemand.complete (demand : ReturnDemand) (value : Value) : HERawFunctionFrames.Terminal :=
  HERawFunctionFrames.completeWithParent (some (demand.savedParent.getD (.fixed (.ofAtom demand.caller)))) value

def ReturnDemand.completeAt (demand : ReturnDemand) (finish : HERawFunctionFrames.Finish)
    (value : Value) : HERawFunctionFrames.Terminal :=
  match finish with
  | .callResult .. => .returned value
  | _ => demand.complete value

theorem ReturnDemand.complete_at_function (demand : ReturnDemand) {finish : HERawFunctionFrames.Finish}
    (function : finish.isFunction = true) (value : Value) :
    demand.completeAt finish value = demand.complete value := by
  cases finish with
  | functionResult _ => rfl
  | callResult _ _ | rangeResult _ _ | operandResult _ _ | root => cases function

theorem ReturnDemand.complete_returns_without_reading_again (demand : ReturnDemand) (status : Status)
    (value : Value) : demand.complete (.expression status [.symbol "return",value]) = .returned value := rfl

def ReturnDemand.request (demand : ReturnDemand) (scope : List String) (value : Value) (bindings : Bindings) : HEPullRawCast.Request :=
  ⟨scope,demand.caller :: demand.live,value,demand.expected,bindings⟩

/-- The saved receivers of nested return handlers, nearest first.
Local chains stay in the cursor of their own handler. -/
abbrev LocalParents := List (ReturnDemand × HERawFunctionFrames.Cursor)

/-- A local handler adds one frame to the saved stack. A root or an
operand delimiter instead locates the base of the represented suffix.
Its absolute depth already accounts for the frames outside that suffix. -/
def finishSourceDepth : HERawFunctionFrames.Finish → Option Nat → Option Nat
  | .root, _ => some 0
  | .functionResult _, older | .callResult _ _, older | .rangeResult _ _, older => older.map (· + 1)
  | .operandResult _ depth, _ => depth

def savedSourceDepth (outer : Option Nat) : List HERawFunctionFrames.Cursor → Option Nat
  | [] => outer
  | cursor :: rest =>
      (finishSourceDepth cursor.finish (savedSourceDepth outer rest)).map (· + cursor.chains.length)

def pendingBodyDepth (outer : Option Nat) (cursor : HERawFunctionFrames.Cursor) (parents : LocalParents) : Option Nat :=
  (savedSourceDepth outer (cursor :: parents.map Prod.snd)).map (· + 1)

def bodyDepthGuard (maximum : Nat) (outer : Option Nat) (cursor : HERawFunctionFrames.Cursor) (parents : LocalParents) :
    HERawStackDepth.Decision :=
  HERawStackDepth.atInstruction maximum (pendingBodyDepth outer cursor parents) true cursor.atom

@[simp] theorem body_depth_unbounded (outer : Option Nat) (cursor : HERawFunctionFrames.Cursor) (parents : LocalParents) :
    bodyDepthGuard 0 outer cursor parents = .enter := by simp [bodyDepthGuard]

inductive Receiver where
  | typed
  | minimal (demand : ReturnDemand) (cursor : HERawFunctionFrames.Cursor) (parents : LocalParents)

def Receiver.parents : Receiver → LocalParents
  | .typed => []
  | .minimal demand cursor parents => (demand,cursor) :: parents

def Receiver.localScope : Receiver → List String
  | .typed => []
  | .minimal _ cursor _ => cursor.scope

/-- Only a minimal operation with no return frame can publish an
already-finished occurrence immediately. A typed return still has a
range continuation, even if it is the last source call. -/
def Receiver.atRoot : Receiver → Bool
  | .minimal _ cursor [] => cursor.atRoot
  | _ => false

/-- An authored local stack has no separately supplied caller scope.
Its chain and function frames carry their own visible names. -/
def Receiver.rooted : Receiver → Bool
  | .typed => false
  | .minimal _ cursor parents =>
    cursor.finish.isRoot || parents.any (fun parent => parent.2.finish.isRoot)

def Receiver.outerNames (receiver : Receiver) (site : Site Context Parent) (state : Session World Parent) :
    Option (List String) :=
  if receiver.rooted then some [] else site.visible state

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
  | range (site : Site Context Parent) (readback : List ReturnAction)
  | resume (site : Site Context Parent) (demand : ReturnDemand) (receiver : Receiver)

structure PendingRange where
  args : Args
  scope : List String
  depth : Option Nat
  readback : List ReturnAction

/-- An interpreter abort is not an atom produced by MeTTa. The source
subject stays annotated, and a malformed capture has distinct failure
points when retaining a child and when closing an exhausted handler. -/
inductive HostAbort where
  | emptyHead (instruction : Value) (maximum depth : Nat)
  | missingCaptureOperand (instruction : Value)
  | captureAppend (instruction : Value)
  | captureFinalize (instruction : Value)

inductive Work (Context Parent : Type) where
  | start (site : Site Context Parent) (input : Value)
  | live (work : HELiveRawReturns.Work Context Parent)
  | invoke (site : Site Context Parent) (call : Call) (receiver : Receiver := .typed)
      (targetSpace : Target Context := .current)
  | equationResult (site : Site Context Parent) (demand : ReturnDemand) (body : HERawSpaceQuery.Hit)
      (receiver : Receiver := .typed)
  | returned (site : Site Context Parent) (demand : ReturnDemand) (value : Value) (classes : RawBindingScopeExit.Frame)
  | entry (site : Site Context Parent) (demand : ReturnDemand) (value : Value) (classes : RawBindingScopeExit.Frame)
      (destination : Destination Context Parent := .report) (origin : EntryOrigin := .callReturn)
  | castReturn (site : Site Context Parent) (raw : HEPullRawCast.Result)
      (destination : Destination Context Parent := .report)
  | collectedEntry (destination : Destination Context Parent) (answer : Answer)
  | captureBindings (site : Site Context Parent) (demand : ReturnDemand) (receiver : Receiver)
      (caller : RawBindingScopeExit.Frame) (answers : List Answer)
  | openCaptureOperand (site : Site Context Parent) (demand : ReturnDemand) (scope : List String)
      (operand : Value) (caller : RawBindingScopeExit.Frame) (handlerDepth : Option Nat := none)
      (surplus : List Value := [])
  | capturedParentReturn (site : Site Context Parent) (demand : ReturnDemand) (cursor : HERawFunctionFrames.Cursor)
      (value : Value) (classes : RawBindingScopeExit.Frame) (parents : LocalParents)
      (status : Status) (caller : RawBindingScopeExit.Frame) (received : List Answer) (surplus : List Value := [])
  | hostAbort (fault : HostAbort)
  | restoreBindings (destination : Destination Context Parent) (input : Value)
      (caller : RawBindingScopeExit.Frame)
  | functionBody (site : Site Context Parent) (demand : ReturnDemand) (cursor : HERawFunctionFrames.Cursor)
      (classes : RawBindingScopeExit.Frame) (parents : LocalParents := [])
  | rejectedWrapper (site : Site Context Parent) (demand : ReturnDemand) (kind : HERawFunctionFrames.WrapperKind)
      (cursor : HERawFunctionFrames.Cursor) (classes : RawBindingScopeExit.Frame) (parents : LocalParents := [])
  | functionChild (site : Site Context Parent) (demand : ReturnDemand) (cursor : HERawFunctionFrames.Cursor)
      (value : Value) (classes : RawBindingScopeExit.Frame) (parents : LocalParents := [])
  | functionValue (site : Site Context Parent) (demand : ReturnDemand) (cursor : HERawFunctionFrames.Cursor)
      (value : Value) (classes : RawBindingScopeExit.Frame) (parents : LocalParents := [])
  | select (site : Site Context Parent) (written : HERawTypedPreparation.Site) (classes : RawBindingScopeExit.Frame)
  | offer (site : Site Context Parent) (written : HERawTypedPreparation.Site) (caller : RawBindingScopeExit.Frame)
      (candidate : HEPullRawApplicability.Offer)
  | evaluate (site : Site Context Parent) (target : Return) (classes : RawBindingScopeExit.Frame)
  | castArgument (site : Site Context Parent) (target : Return) (raw : HEPullRawCast.Result)
  | collectedArgument (site : Site Context Parent) (target : Return) (result : Answer)
  | rejoin (site : Site Context Parent) (target : Return) (value : Value) (classes : RawBindingScopeExit.Frame)
  | exposeTail (site : Site Context Parent) (tail : Tail) (classes : RawBindingScopeExit.Frame)
  | rangeCheck (site : Site Context Parent) (demand : ReturnDemand) (range : PendingRange)
      (classes : RawBindingScopeExit.Frame)
  | rangeReadback (site : Site Context Parent) (readback : List ReturnAction)
      (value : Value) (classes : RawBindingScopeExit.Frame)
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

def functionHead (value : Value) : Prop := ∃ tail, value.erase = .expression (.symbol "function" :: tail)

def startsFunction (value : Value) : Bool :=
  match value.erase with
  | .expression (.symbol name :: _) => name == "function"
  | _ => false

theorem starts_function_exact (value : Value) : startsFunction value = true ↔ functionHead value := by
  unfold startsFunction functionHead
  split
  · rename_i name tail shape
    rw [beq_iff_eq]
    constructor
    · intro equal
      exact ⟨tail,by rw [shape,equal]⟩
    · rintro ⟨_,same⟩
      exact Atom.symbol.inj (List.cons.inj (Atom.expression.inj (shape.symm.trans same))).1
  · rename_i noHead
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨tail,shape⟩
      exact (noHead "function" tail shape).elim

structure TypedRangeFrame where
  allocation : HERawRangeContinuation.Allocation
  saved : HERawFunctionFrames.Chain

def prepareTypedRange (space token : GroundedValue) (before : TypeReadSupply.Supply)
    (visible : List String) (call : Call) : TypedRangeFrame :=
  let allocation := HERawRangeContinuation.allocate before (HERawRangeContinuation.protectedNames visible call)
  let outside := HERawRangeContinuation.enclosingNames visible call space
  ⟨allocation,HERawRangeContinuation.chain allocation.names call space token outside⟩

def TypedRangeFrame.install (range : TypedRangeFrame) (before : Session World Parent) : Session World Parent :=
  {before with names := range.allocation.supply, sharedScopes := before.sharedScopes ++ [range.saved.scope]}

def TypedRangeFrame.cursor (range : TypedRangeFrame) (call : Call) (space : GroundedValue)
    (address : Nat) : HERawFunctionFrames.Cursor :=
  ⟨HERawRangeContinuation.evalOperand call space,range.saved.scope,[],.rangeResult range.saved address⟩

def TypedRangeFrame.receiver (range : TypedRangeFrame) (call : Call) (space : GroundedValue)
    (address : Nat) : Receiver :=
  .minimal (ReturnDemand.ofCall call call.range) (range.cursor call space address) []

structure EnteredEvalc (Context World Parent : Type) where
  site : Site Context Parent
  receiver : Receiver
  state : Session World Parent
  lookup : Context

def enterTypedEvalc (env : Environment Context World) (site : Site Context Parent) (label : Context)
    (before : Session World Parent) (visible : List String) (call : Call) : EnteredEvalc Context World Parent :=
  let space := env.services.contextPayload label
  let range := prepareTypedRange space env.rangeReturnToken before.names visible call
  ⟨site.withTypeContext label,range.receiver call space before.sharedScopes.length,range.install before,label⟩

/-- A typed invocation first creates the chain that hosts its minimal
operand. Both modes read the selected space, but only the typed mode
allocates a new waiting range frame. -/
def enterEvalc (env : Environment Context World) (site : Site Context Parent) (receiver : Receiver)
    (target : Target Context) (before : Session World Parent) (call : Call) : Option (EnteredEvalc Context World Parent) :=
  let label := receiver.lookupContext site target
  match receiver with
  | .minimal .. => some ⟨site,receiver,before,label⟩
  | .typed => (site.visible before).map fun visible => enterTypedEvalc env site label before visible call

/-- Ordinary grounded emissions are children of the same generated
`evalc` frame as an equation reply. An independently completed producer
does not ask the source to evaluate its value again. -/
def enterGroundedEvalc (env : Environment Context World) (site : Site Context Parent) (receiver : Receiver)
    (target : Target Context) (before : Session World Parent) (call : Call)
    (provenance : NativeValueProvenance) : Option (EnteredEvalc Context World Parent) :=
  match provenance with
  | .emitted => enterEvalc env site receiver target before call
  | .completed => some ⟨site,receiver,before,receiver.lookupContext site target⟩

def opened (site : Site Context Parent) (call : Call) (receiver : Receiver) :
    HERawSpaceQuery.Dispatch → List (Offer (Work Context Parent) Answer)
  | .unchanged (value,classes) =>
    if receiver.atRoot then [.finished (.raw (.ofAtom Atom.notReducible,classes))]
    else [.pending (match receiver with
      | .typed => .returnValue site value classes
      | .minimal demand cursor parents => .functionValue site demand cursor (.ofAtom Atom.notReducible) classes parents)]
  | .bodies expected first rest =>
    (first :: rest).map fun body =>
      if receiver.atRoot && !startsFunction body.result then .finished (.raw (body.result,body.frame))
      else .pending (.equationResult site (ReturnDemand.ofCall call expected) body receiver)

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

inductive BodyEntry where
  | pending (atom : Value)
  | finished (original value : Value)

def BodyEntry.subject : BodyEntry → Value
  | .pending atom | .finished atom _ => atom

def BodyEntry.value : BodyEntry → Value
  | .pending atom | .finished _ atom => atom

structure BodyActivation where
  entry : BodyEntry
  demand : ReturnDemand
  cursor : HERawFunctionFrames.Cursor
  parents : LocalParents

/-- Lower an installed mixed stack to the existing function and local
chain continuations. Only an inner function changes the `NoReturn`
subject; the declared range and reached call remain unchanged. -/
def activateSections (outside : List String) (finish : HERawFunctionFrames.Finish) (demand : ReturnDemand)
    (parents : LocalParents) (entry : BodyEntry) : HERawFunctionFrames.Sections → Option BodyActivation
  | .outside chains => some ⟨entry,demand,⟨entry.subject,outside,chains,finish⟩,parents⟩
  | .function chains status scope outer =>
    let saved := (HERawFunctionFrames.WrapperFrame.function status scope).savedAtom
    match activateSections outside finish demand parents (.pending saved) outer, outer.savedParent finish.savedParent with
    | some calling, some parent =>
      some ⟨entry,{demand with savedParent := some parent},⟨entry.subject,scope,chains,.functionResult status⟩,
        (calling.demand,calling.cursor) :: calling.parents⟩
    | _, _ => none

def BodyActivation.enqueue (activation : BodyActivation) (site : Site Context Parent) (value : Value)
    (frame : RawBindingScopeExit.Frame) : Work Context Parent :=
  match activation.entry with
  | .pending _ => .functionBody site activation.demand {activation.cursor with atom := value} frame activation.parents
  | .finished .. => .functionValue site activation.demand activation.cursor value frame activation.parents

/-- The already-finished result of installation at a bare root has no
continuation to schedule. A finished child with a parent is still work. -/
def BodyActivation.offerInstalled (activation : BodyActivation) (site : Site Context Parent)
    (frame : RawBindingScopeExit.Frame) : Offer (Work Context Parent) Answer :=
  match activation.entry with
  | .finished _ value =>
    if activation.cursor.atRoot && activation.parents.isEmpty then .finished (.raw (value,frame))
    else .pending (activation.enqueue site value frame)
  | .pending value => .pending (activation.enqueue site value frame)

def activateInstallation (render : Value → Option String) (outside : List String) (finish : HERawFunctionFrames.Finish)
    (demand : ReturnDemand) (parents : LocalParents) (planned : HERawFunctionFrames.Installation) : Option BodyActivation :=
  let sections := HERawFunctionFrames.Sections.split planned.frames
  match planned.leaf with
  | .pending atom => activateSections outside finish demand parents (.pending atom) sections
  | .rejected kind original => (render original).bind fun shown =>
      activateSections outside finish demand parents (.finished original (kind.diagnostic original shown)) sections

def installFunctionBody (render : Value → Option String) (outside : List String) (status : Status)
    (body : Value) (demand : ReturnDemand) (parents : LocalParents) : Option BodyActivation :=
  activateInstallation render outside (.functionResult status) demand parents
    (HERawFunctionFrames.plan .throughFunctions outside body [])

def installCaptureOperand (render : Value → Option String) (scope : List String)
    (operand : Value) (demand : ReturnDemand) (handlerDepth : Option Nat) (surplus : List Value := []) : Option BodyActivation :=
  activateInstallation render scope (.operandResult (some (.capture surplus)) handlerDepth) demand []
    (HERawFunctionFrames.plan .throughFunctions scope operand [])

def installRoot (render : Value → Option String) (input : Value) : Option BodyActivation :=
  activateInstallation render [] .root (ReturnDemand.atRoot input) []
    (HERawFunctionFrames.plan .throughFunctions [] input [])

def installInvocationChild (render : Value → Option String) (saved : Value) (scope : List String)
    (address : Nat) (demand : ReturnDemand) (receiver : Receiver) (output : Value) : Option BodyActivation :=
  activateInstallation render scope (.callResult saved address) demand receiver.parents
    (HERawFunctionFrames.plan .throughFunctions scope output [])

def installNativePrimitiveResult (render : Value → Option String) (invocation : HERawNativePrimitive.Invocation)
    (inherited : List String) (address : Nat) (demand : ReturnDemand) (receiver : Receiver)
    (output : Value) : Option BodyActivation :=
  installInvocationChild render invocation.saved (invocation.scope inherited) address demand receiver output

def reinstallEmbedded (render : Value → Option String) (shared : HERawFunctionFrames.SharedScopes)
    (cursor : HERawFunctionFrames.Cursor) (operand : Value) (demand : ReturnDemand)
    (parents : LocalParents) : Option BodyActivation := do
  let outside ← cursor.reachedOutside shared
  let planned := HERawFunctionFrames.plan .throughFunctions outside operand (HERawFunctionFrames.asChainFrames cursor.chains)
  activateInstallation render outside cursor.finish demand parents planned

/-- These binding-read operands replace the active eval instruction.
The reached primitive runs in the same body as an authored instruction. -/
inductive EmbeddedStackInput : Value → Prop where
  | wrapper {input} : HERawFunctionFrames.WrapperInput input → EmbeddedStackInput input
  | metta {input} : HERawStackDepth.mettaHead input = true → EmbeddedStackInput input
  | capture {status tail} : EmbeddedStackInput (.expression status (.symbol "collapse-bind" :: tail))

theorem EmbeddedStackInput.embedded {input : Value} (installed : EmbeddedStackInput input) :
    embeddedInstruction input.erase = true := by
  cases installed with
  | wrapper written => exact written.embedded
  | metta head =>
    obtain ⟨_,_,rfl⟩ := (HERawStackDepth.metta_head_exact input).mp head
    simp [Value.erase,embeddedInstruction]
  | capture => simp [Value.erase,embeddedInstruction]

def EnteredEvalc.reinstall (entered : EnteredEvalc Context World Parent)
    (render : Value → Option String) (operand : Value) : Option BodyActivation :=
  match entered.receiver with
  | .minimal demand cursor parents => reinstallEmbedded render entered.state.sharedScopes cursor operand demand parents
  | .typed => none

structure EnteredEmbedded (Context World Parent : Type) where
  evalc : EnteredEvalc Context World Parent
  activation : BodyActivation

/-- Both minimal and typed invocation replace the reached active evalc
frame. Only typed entry allocates a range, in `enterEvalc` itself. -/
def enterEmbedded (env : Environment Context World) (site : Site Context Parent) (receiver : Receiver)
    (target : Target Context) (before : Session World Parent) (call : Call) :
    Option (EnteredEmbedded Context World Parent) := do
  let evalc ← enterEvalc env site receiver target before call
  let activation ← evalc.reinstall (env.diagnostics.display evalc.state.ambient) call.input
  return ⟨evalc,activation⟩

structure TypedWrapperEntry where
  allocation : HERawRangeContinuation.Allocation
  saved : HERawFunctionFrames.Chain
  activation : BodyActivation

def prepareTypedWrapper (render : Value → Option String) (space token : GroundedValue)
    (before : TypeReadSupply.Supply) (address : Nat) (visible : List String) (call : Call) : Option TypedWrapperEntry := do
  let range := prepareTypedRange space token before visible call
  let saved := range.saved
  let demand := ReturnDemand.ofCall call call.range
  let activation ← activateInstallation render saved.scope (.rangeResult saved address) demand []
    (HERawFunctionFrames.plan .throughFunctions saved.scope call.input [])
  return ⟨range.allocation,saved,activation⟩

def reinstallChain (render : Value → Option String) (shared : HERawFunctionFrames.SharedScopes)
    (cursor : HERawFunctionFrames.Cursor) (chain : HERawFunctionFrames.Chain)
    (remaining : List HERawFunctionFrames.Chain) (value : Value) (demand : ReturnDemand) (parents : LocalParents) :
    Option (BodyActivation × HERawFunctionFrames.SharedScopes) := do
  let outside ← cursor.reachedOutside shared
  let plan := HERawFunctionFrames.plan .throughFunctions outside
    (HERawFunctionFrames.fill chain.binder value chain.template) (HERawFunctionFrames.asChainFrames remaining)
  let after := plan.inheritAtReturn cursor.finish outside chain.scope
  let activation ← activateInstallation render after.1 cursor.finish demand parents after.2
  return (activation,plan.inheritShared cursor.finish shared chain.scope)

def Destination.deliver (value : Value) (frame : RawBindingScopeExit.Frame) :
    Destination Context Parent → List (Offer (Work Context Parent) Answer)
  | .report => [.finished (.raw (value,frame))]
  | .range site readback => [.pending (.rangeReadback site readback value frame)]
  | .resume site demand receiver => [.pending (receiveProduced site demand value frame receiver)]

def Destination.collector : Destination Context Parent → Option (Answer → Work Context Parent)
  | .report => none
  | destination@(.range ..) | destination@(.resume ..) => some (.collectedEntry destination)

/-- The queued range instruction uses the scope copied into its actual
inner chain. The outer site remains distinct until the final return. -/
def PendingRange.enter (range : PendingRange) (site : Site Context Parent) (demand : ReturnDemand)
    (frame : RawBindingScopeExit.Frame) : Work Context Parent :=
  .entry (site.withSavedScope range.scope)
    {demand with caller := range.args.invocation.erase, reduced := range.args.invocation, expected := range.args.range.erase}
    range.args.received frame (.range site range.readback) .primitiveMetta

def PendingRange.guard (range : PendingRange) (maximum : Nat) : HERawStackDepth.Decision :=
  HERawStackDepth.atInstruction maximum range.depth true range.args.mettaInstruction

def PendingRange.afterGuard (range : PendingRange) (maximum : Nat) (site : Site Context Parent)
    (demand : ReturnDemand) (frame : RawBindingScopeExit.Frame) : Option (Work Context Parent) :=
  match range.guard maximum with
  | .enter => some (range.enter site demand frame)
  | .overflow => some (.rangeReadback site range.readback (HERawStackDepth.diagnostic range.args.mettaInstruction) frame)
  | .emptyHeadAbort | .unlocated => none

def prepareRangeCheck (site : Site Context Parent) (resumed : Resumption) (layout : ReturnLayout)
    (frame : RawBindingScopeExit.Frame) (before : Session World Parent) : PendingRange × Session World Parent :=
  let issued := HERawRangeContinuation.allocateCheck before.names layout frame
  let child := layout.checkedChild resumed.args issued.binder
  let depth := (before.parentSourceDepth site.parent).map HERawRangeContinuation.rangeMettaDepth
  (⟨resumed.args,child.scope,depth,layout.checkedWord resumed.args issued.binder⟩,{before with names := issued.supply})

def prepareRange (site : Site Context Parent) (demand : ReturnDemand) (resumed : Resumption) (layout : ReturnLayout)
    (frame : RawBindingScopeExit.Frame) (before : Session World Parent) : Work Context Parent × Session World Parent :=
  match resumed.args.shortcut with
  | some value => (.rangeReadback site layout.shortcutWord value frame,before)
  | none =>
    let pending := prepareRangeCheck site resumed layout frame before
    (.rangeCheck site demand pending.1 frame,pending.2)

def resumeRange (env : Environment Context World) (site : Site Context Parent) (demand : ReturnDemand)
    (saved : HERawFunctionFrames.Chain) (address : Nat) (value : Value) (frame : RawBindingScopeExit.Frame)
    (before : Session World Parent) : Option (Work Context Parent × Session World Parent) := do
  let (resumed,layout) ← HERawRangeContinuation.reachedReadback saved before.sharedScopes address value
  if resumed.args.space = env.services.contextPayload site.typeContext then
    some (prepareRange site demand resumed layout frame before)
  else none

def restoreDestination (site : Site Context Parent) (demand : ReturnDemand) (receiver : Receiver) :
    Destination Context Parent :=
  if receiver.atRoot then .report else .resume site demand receiver

/-- Finished top-level occurrences travel in packet order. They keep
their original value and bindings until the public observer reads them.
A caller instead receives an unread pending alternative. -/
def restorationOffers (destination : Destination Context Parent) (word : List RawBindingSnapshots.Result) :
    List (Offer (Work Context Parent) Answer) :=
  match destination with
  | .report => word.map fun saved => .finished (.raw saved)
  | .range site readback => word.map fun saved => .pending (.rangeReadback site readback saved.1 saved.2)
  | .resume site demand receiver => word.map fun saved =>
      .pending (receiveProduced site demand saved.1 saved.2 receiver)

theorem top_level_restore_keeps_occurrence_order (word : List RawBindingSnapshots.Result)
    (waiting : List (Work Context Parent)) (past : List Answer) :
    (restorationOffers (.report : Destination Context Parent) word).foldl
      ScheduledAlternatives.push (waiting,past) = (waiting,past ++ word.map Answer.raw) := by
  rw [ScheduledAlternatives.pushes_exact]
  simp [restorationOffers,List.filterMap_map,Function.comp_def,Offer.work?,Offer.answer?]

theorem nested_restore_enters_pending_in_word_order (site : Site Context Parent) (demand : ReturnDemand)
    (receiver : Receiver) (word : List RawBindingSnapshots.Result) (waiting : List (Work Context Parent)) (past : List Answer) :
    (restorationOffers (.resume site demand receiver) word).foldl ScheduledAlternatives.push (waiting,past) =
      (waiting ++ word.map (fun saved => receiveProduced site demand saved.1 saved.2 receiver),past) := by
  rw [ScheduledAlternatives.pushes_exact]
  simp [restorationOffers,List.filterMap_map,Function.comp_def,Offer.work?,Offer.answer?]

/-- The child checks its own demand in the addressed space. Its receiver
still carries the original site and scope for the subsequent work. -/
def mettaChild (site : Site Context Parent) (demand : ReturnDemand) (receiver : Receiver) (input operand : Value)
    (expected : Atom) (context : Context) (frame : RawBindingScopeExit.Frame) : Work Context Parent :=
  .entry ((site.withTypeContext context).retaining receiver.localScope)
    ⟨operand.erase,operand,expected,input.erase :: demand.caller :: demand.live,none⟩ operand frame
    (.resume site demand receiver) .primitiveMetta

def terminalResult (site : Site Context Parent) (call : Call) (value : Value) :
    Receiver → Work Context Parent
  | .typed =>
    .returnValue site (if value.erase = Atom.notReducible then call.reduced else value) call.frame
  | .minimal demand cursor parents => .functionValue site demand cursor value call.frame parents

def nativeOffers (site : Site Context Parent) (receiver : Receiver) (call : Call) (mode : NativeBindingMode)
    (provenance : NativeValueProvenance) : HERawGroundedInvocation.Outcome → List (Offer (Work Context Parent) Answer)
  | .terminal value =>
    if receiver.atRoot then [.finished (.raw (value,call.frame))]
    else [.pending (terminalResult site call value receiver)]
  | .occurrences word => word.map fun reply =>
    let value := HERawGroundedInvocation.readValue mode reply.2 reply.1
    if receiver.atRoot && (provenance == .completed || !startsFunction value) then
      .finished (.raw (value,reply.2))
    else .pending (.nativeOccurrence site receiver call mode provenance reply)

/-- The ordinary evaluator enters only function-shaped produced values.
A grounded variable can become such a value after its reached readout.
The producer-completed extension never installs the value as syntax. -/
def offeredFunction : Offer (Work Context Parent) Answer → Option (Value × RawBindingScopeExit.Frame)
  | .pending (.equationResult _ _ hit _) =>
      if startsFunction hit.result then some (hit.result,hit.frame) else none
  | .pending (.nativeOccurrence _ _ _ mode .emitted reply) =>
      let value := HERawGroundedInvocation.readValue mode reply.2 reply.1
      if startsFunction value then some (value,reply.2) else none
  | _ => none

def hasOfferedFunction (word : List (Offer (Work Context Parent) Answer)) : Bool :=
  word.any (fun offer => (offeredFunction offer).isSome)

/-- The invocation frame inherits the source eval operand's names and
the names of the materialized application. Its saved subject is that
application, not the reduced syntax kept by the typed receiver. -/
def evalInvocationScope (call : Call) (receiver : Receiver) : List String :=
  receiver.localScope ++ atomVariables call.input.erase

def scopesAfterEval (shared : HERawFunctionFrames.SharedScopes) (call : Call) (receiver : Receiver)
    (word : List (Offer (Work Context Parent) Answer)) : HERawFunctionFrames.SharedScopes :=
  if hasOfferedFunction word then shared ++ [evalInvocationScope call receiver] else shared

def installEvalScopes (state : Session World Parent) (call : Call) (receiver : Receiver)
    (word : List (Offer (Work Context Parent) Answer)) : Session World Parent :=
  {state with sharedScopes := scopesAfterEval state.sharedScopes call receiver word}

/-- The effect has already happened and renewal has completed. Record
the support of every occurrence before the agenda can pop any of them. -/
def afterGrounded (state : Session World Parent) (after : World) (outcome : HERawGroundedInvocation.Outcome) : Session World Parent :=
  {state with ambient := after, names := outcome.reserve state.names}

/-- Install a function reply before scheduling the next occurrence. The
active leaf is exposed against the opening call scope; its eventual
return goes through the shared address. Its stored chain templates are
not part of that initial exposure. Ordinary replies keep their offer. -/
inductive PreparesEvalOffer (render : Value → Option String) (address : Nat)
    (site : Site Context Parent) (call : Call) (receiver : Receiver) :
    Offer (Work Context Parent) Answer → Offer (Work Context Parent) Answer → Prop where
  | plain {original} : offeredFunction original = none →
      PreparesEvalOffer render address site call receiver original original
  | function {original value frame activation schedule projected kept} :
      offeredFunction original = some (value,frame) →
      installInvocationChild render call.input (evalInvocationScope call receiver) address
        (ReturnDemand.ofCall call call.range) receiver value = some activation →
      RawBindingScopeExit.Exits frame (evalInvocationScope call receiver).contains schedule
        activation.entry.value projected kept →
      PreparesEvalOffer render address site call receiver original (.pending (activation.enqueue site projected kept))

abbrev PreparesEvalWord (render : Value → Option String) (address : Nat)
    (site : Site Context Parent) (call : Call) (receiver : Receiver) :=
  List.Forall₂ (PreparesEvalOffer render address site call receiver)

theorem plain_eval_word (render : Value → Option String) (address : Nat)
    (site : Site Context Parent) (call : Call) (receiver : Receiver) (word : List (Offer (Work Context Parent) Answer))
    (plain : hasOfferedFunction word = false) :
    PreparesEvalWord render address site call receiver word word := by
  induction word with
  | nil => exact .nil
  | cons first rest ih =>
    have neither : (offeredFunction first).isSome = false ∧ hasOfferedFunction rest = false := by
      simpa only [hasOfferedFunction,List.any_cons,Bool.or_eq_false_iff] using plain
    have noFunction : offeredFunction first = none := by
      cases selected : offeredFunction first with
      | none => rfl
      | some _ => simp [selected] at neither
    exact .cons (.plain noFunction) (ih neither.2)

theorem scopes_after_plain_eval (shared : HERawFunctionFrames.SharedScopes) (call : Call) (receiver : Receiver)
    (word : List (Offer (Work Context Parent) Answer)) (plain : hasOfferedFunction word = false) :
    scopesAfterEval shared call receiver word = shared := by simp [scopesAfterEval,plain]

def nativePrimitiveOffers (render : World → Value → Option String) (address : Nat)
    (site : Site Context Parent) (receiver : Receiver) (demand : ReturnDemand)
    (invocation : HERawNativePrimitive.Invocation) (inherited : List String)
    (word : List (HERawNativePrimitive.Emission World)) :
    Option (List (Offer (Work Context Parent) Answer)) :=
  word.mapM fun emitted => do
    let activation ← installNativePrimitiveResult (render emitted.world) invocation inherited address demand receiver emitted.result.1
    return .pending (activation.enqueue site activation.entry.value emitted.result.2)

def scopeAfterNative (shared : HERawFunctionFrames.SharedScopes) (invocation : HERawNativePrimitive.Invocation)
    (inherited : List String) (word : List (HERawNativePrimitive.Emission World)) : HERawFunctionFrames.SharedScopes :=
  if word.isEmpty then shared else shared ++ [invocation.scope inherited]

def nativePrimitiveInherited (site : Site Context Parent) (before : Session World Parent) (call : Call) :
    Receiver → Option (List String)
  | .typed => (site.visible before).map (· ++ call.scope)
  | .minimal _ cursor _ => some cursor.scope

def unifyOffers (site : Site Context Parent) (receiver : Receiver) (demand : ReturnDemand)
    (caller : RawBindingScopeExit.Frame) (word : List HERawUnify.Reply) : List (Offer (Work Context Parent) Answer) :=
  if receiver.atRoot then word.map (fun reply => .finished (.raw (HERawUnify.finishReply caller reply)))
  else word.map fun reply => .pending (.unifyOccurrence site receiver demand caller reply)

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

/-- The nearest capture answers only the missing-parent request of a
function whose immediate receiver is this capture. An ordinary explicit
return or an embedded result does not expose the packet. -/
def observeCapture (status : Status) (caller : RawBindingScopeExit.Frame) (received : List Answer) :
    Work Context Parent → Work Context Parent
  | work@(.functionChild site demand cursor value classes parents) =>
    match cursor.finish.isFunction, cursor.chains, demand.complete value, parents with
    | true, [], .needsCapture, (_,saved) :: _ =>
      match saved.chains, saved.finish.savedParent with
      | [], some (.capture surplus) =>
        .capturedParentReturn site demand cursor value classes parents status caller received surplus
      | _, _ => work
    | _, _, _, _ => work
  | work => work

theorem observe_capture_parent_exact (status : Status) (caller : RawBindingScopeExit.Frame)
    (received : List Answer) (site : Site Context Parent) (demand outer : ReturnDemand)
    (cursor saved : HERawFunctionFrames.Cursor) (value : Value) (frame : RawBindingScopeExit.Frame)
    (parents : LocalParents) {surplus : List Value}
    (isFunction : cursor.finish.isFunction = true) (noChain : cursor.chains = [])
    (needsParent : demand.complete value = .needsCapture) (immediate : saved.chains = [])
    (isCapture : saved.finish.savedParent = some (.capture surplus)) :
    observeCapture status caller received (.functionChild site demand cursor value frame ((outer,saved) :: parents)) =
      .capturedParentReturn site demand cursor value frame ((outer,saved) :: parents) status caller received surplus := by
  simp only [observeCapture,isFunction,noChain,needsParent,immediate,isCapture]

def captureRegion (site : Site Context Parent) (demand : ReturnDemand) (receiver : Receiver)
    (scope : List String) (status : Status) (operand : Value) (frame : RawBindingScopeExit.Frame)
    (handlerDepth : Option Nat := none) (surplus : List Value := []) :
    ExpressionCollection.Region (Work Context Parent) Atom Answer :=
  let input := Value.expression status (.symbol "collapse-bind" :: operand :: surplus)
  let resumed := if surplus.isEmpty then Work.captureBindings site demand receiver frame else fun received =>
    .hostAbort (if received.any expression.keep then .captureAppend input else .captureFinalize input)
  let interrupt := if surplus.isEmpty then fun _ => none else fun received =>
    if received.any expression.keep then some (.hostAbort (.captureAppend input)) else none
  ⟨operand.erase,[.openCaptureOperand site demand scope operand frame handlerDepth surplus],
    .batch resumed (observeCapture status frame) interrupt⟩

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
  | bodyCapture {site demand cursor frame parents status operand surplus before} :
      cursor.atom = .expression status (.symbol "collapse-bind" :: operand :: surplus) →
      Opens policy dispatch before (.functionBody site demand cursor frame parents)
        (captureRegion site demand (.minimal demand cursor parents) cursor.scope status operand frame
          (pendingBodyDepth (before.parentSourceDepth site.parent) cursor parents) surplus) before

inductive Instruction [DecidableEq Parent] (env : Environment Context World) (policy : Policy)
    (casts : Context → CastReads World) (bounds : Nat) :
    ScheduledAlternatives.Instruction (Session World Parent) (Work Context Parent) Answer where
  | start {site input activation before} :
      installRoot (env.diagnostics.display before.ambient) input = some activation →
      Instruction env policy casts bounds (.start site input) before
        [.pending (activation.enqueue site activation.entry.value [])] before
  | live {work before word after} : HELiveRawReturns.Instruction env.toWorldEnvironment policy casts work before word after →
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
  | query {site receiver targetSpace call before entered reached decision offers} :
      receiver.mayInvoke call.reduced → NonGroundedCallRel env.dispatch call.input.erase →
      refusesQuery call.input.erase = false →
      enterEvalc env site receiver targetSpace before call = some entered →
      env.readEquation entered.state entered.lookup bounds call = some (decision,reached) →
      PreparesEvalWord (env.diagnostics.display entered.state.ambient) entered.state.sharedScopes.length
        entered.site call entered.receiver (opened entered.site call entered.receiver decision) offers →
      Instruction env policy casts bounds (.invoke site call receiver targetSpace) before offers
        (installEvalScopes {entered.state with names := reached} call entered.receiver
          (opened entered.site call entered.receiver decision))
  | variableRefusal {site receiver targetSpace call before entered} :
      receiver.mayInvoke call.reduced → NonGroundedCallRel env.dispatch call.input.erase →
      refusesQuery call.input.erase = true →
      enterEvalc env site receiver targetSpace before call = some entered →
      Instruction env policy casts bounds (.invoke site call receiver targetSpace) before
        [.pending (terminalResult entered.site call (.ofAtom Atom.notReducible) entered.receiver)] entered.state
  | equationResult {site demand work before receiver} :
      Instruction env policy casts bounds (.equationResult site demand work receiver) before
        [.pending (.produced site receiver demand .emitted work.result work.frame)] before
  | bodyTerminal {site demand cursor frame before schedule value kept parents} :
      bodyDepthGuard env.maxStackDepth (before.parentSourceDepth site.parent) cursor parents = .enter →
      embeddedInstruction cursor.atom.erase = false →
      cursor.Exits before.sharedScopes frame schedule cursor.atom value kept →
      Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before
        [.pending (.functionChild site demand cursor value kept parents)] before
  | chainNext {site demand cursor frame before chain remaining value activation shared parents} :
      cursor.chains = chain :: remaining →
      reinstallChain (env.diagnostics.display before.ambient) before.sharedScopes cursor chain remaining value demand parents =
        some (activation,shared) →
      Instruction env policy casts bounds (.functionChild site demand cursor value frame parents) before
        [.pending (activation.enqueue site activation.entry.value frame)] {before with sharedScopes := shared}
  | frameDone {site demand cursor frame before value result} :
      cursor.finish.hasHandler = true →
      cursor.chains = [] → demand.completeAt cursor.finish value = .returned result →
      Instruction env policy casts bounds (.functionChild site demand cursor value frame) before
        [.pending (.returned site demand result frame)] before
  | frameDoneInside {site demand cursor frame before value result outer saved parents} :
      cursor.finish.hasHandler = true →
      cursor.chains = [] → demand.completeAt cursor.finish value = .returned result →
      Instruction env policy casts bounds (.functionChild site demand cursor value frame ((outer,saved) :: parents)) before
        [.pending (.functionValue site outer saved result frame parents)] before
  | rangeDone {site demand cursor frame before reached value saved address next} :
      cursor.finish = .rangeResult saved address → cursor.chains = [] →
      resumeRange env site demand saved address value frame before = some (next,reached) →
      Instruction env policy casts bounds (.functionChild site demand cursor value frame) before
        [.pending next] reached
  | capturedParentReturn {site demand cursor value frame before outer saved parents status caller answers rows surplus} :
      cursor.finish.isFunction = true →
      cursor.chains = [] → demand.complete value = .needsCapture →
      saved.chains = [] → saved.finish.savedParent = some (.capture surplus) →
      snapshotRows answers = some rows →
      Instruction env policy casts bounds (.capturedParentReturn site demand cursor value frame ((outer,saved) :: parents)
        status caller answers surplus) before
        [.pending (.functionValue site outer saved
          (HERawFunctionFrames.noReturn (RawBindingSnapshots.captureParent status before.snapshots caller rows surplus).1)
          frame parents)]
        {before with snapshots := (RawBindingSnapshots.captureParent status before.snapshots caller rows surplus).2}
  | functionAgain {site demand cursor frame before value operand activation parents} :
      cursor.finish.isFunction = true →
      cursor.chains = [] → demand.complete value = .runAgain operand →
      reinstallEmbedded (env.diagnostics.display before.ambient) before.sharedScopes cursor operand demand parents = some activation →
      Instruction env policy casts bounds (.functionChild site demand cursor value frame parents) before
        [.pending (activation.enqueue site activation.entry.value frame)] before
  | finishRejectedWrapper {site demand cursor frame before kind shown parents} :
      HERawFunctionFrames.opening cursor.atom = .malformed kind →
      env.diagnostics.display before.ambient cursor.atom = some shown →
      Instruction env policy casts bounds (.rejectedWrapper site demand kind cursor frame parents) before
        [.pending (.functionValue site demand cursor (kind.diagnostic cursor.atom shown) frame parents)] before
  | operandDone {site demand cursor frame before value} :
      cursor.finish.isOperand = true → cursor.chains = [] →
      Instruction env policy casts bounds (.functionChild site demand cursor value frame) before
        [.finished (.raw (value,frame))] before
  | functionInvoke {site demand cursor frame operand targetSpace before parents} :
      MinimalEval env.services.contextPayload cursor.atom operand targetSpace →
      Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before
        [.pending (.invoke site (evalCall demand cursor operand frame) (.minimal demand cursor parents) targetSpace)] before
  | invokeEmbedded {site receiver targetSpace call before entered} :
      receiver.mayInvoke call.reduced →
      ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase →
      EmbeddedStackInput call.input →
      enterEmbedded env site receiver targetSpace before call = some entered →
      Instruction env policy casts bounds (.invoke site call receiver targetSpace) before
        [entered.activation.offerInstalled entered.evalc.site call.frame] entered.evalc.state
  | functionMetta {site demand cursor frame operand expected context before parents} :
      TypedMetta env.services.contextPayload cursor.atom operand expected context →
      bodyDepthGuard env.maxStackDepth (before.parentSourceDepth site.parent) cursor parents = .enter →
      Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before
        [.pending (mettaChild site demand (.minimal demand cursor parents) cursor.atom operand expected context frame)] before
  | functionOverflow {site demand cursor frame before parents} :
      bodyDepthGuard env.maxStackDepth (before.parentSourceDepth site.parent) cursor parents = .overflow →
      Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before
        [.pending (.functionValue site demand cursor (HERawStackDepth.diagnostic cursor.atom) frame parents)] before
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
  | functionFault {site demand cursor frame before parents result} :
      HERawPrimitiveFaults.Reads env.diagnostics before.ambient cursor.atom result →
      bodyDepthGuard env.maxStackDepth (before.parentSourceDepth site.parent) cursor parents = .enter →
      Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before
        [.pending (.functionValue site demand cursor result frame parents)] before
  | invokeFault {site receiver targetSpace call before result} :
      receiver.mayInvoke call.reduced →
      ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase →
      ¬EmbeddedStackInput call.input →
      HERawPrimitiveFaults.Reads env.diagnostics before.ambient call.input result →
      Instruction env policy casts bounds (.invoke site call receiver targetSpace) before
        [.pending (receiveProduced site (ReturnDemand.ofCall call call.range) result call.frame receiver)] before
  | functionNativePrimitive {site demand cursor frame before after parents invocation word offers} :
      HERawNativePrimitive.Ready env.diagnostics before.ambient cursor.atom invocation →
      env.callNative site.label before.ambient invocation.function invocation.args frame word after →
      nativePrimitiveOffers env.diagnostics.display before.sharedScopes.length site
        (.minimal demand cursor parents) demand invocation cursor.scope word = some offers →
      Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before
        offers {before with ambient := after, sharedScopes := scopeAfterNative before.sharedScopes invocation cursor.scope word}
  | invokeNativePrimitive {site receiver targetSpace call before after invocation inherited word offers} :
      receiver.mayInvoke call.reduced →
      ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase →
      HERawNativePrimitive.Ready env.diagnostics before.ambient call.input invocation →
      nativePrimitiveInherited site before call receiver = some inherited →
      env.callNative site.label before.ambient invocation.function invocation.args call.frame word after →
      nativePrimitiveOffers env.diagnostics.display before.sharedScopes.length site receiver
        (ReturnDemand.ofCall call call.range) invocation inherited word = some offers →
      Instruction env policy casts bounds (.invoke site call receiver targetSpace) before
        offers {before with ambient := after, sharedScopes := scopeAfterNative before.sharedScopes invocation inherited word}
  | functionUnify {site demand cursor frame before parents word} :
      HERawUnify.Reads env.dispatch before.bindingProfile bounds frame cursor.atom word →
      Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before
        (unifyOffers site (.minimal demand cursor parents) demand frame word) before
  | invokeUnify {site receiver targetSpace call before word} :
      receiver.mayInvoke call.reduced →
      ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase →
      HERawUnify.Reads env.dispatch before.bindingProfile bounds call.frame call.input word →
      Instruction env policy casts bounds (.invoke site call receiver targetSpace) before
        (unifyOffers site receiver (ReturnDemand.ofCall call call.range) call.frame word) before
  | functionRestore {site demand cursor frame before parents} :
      HERawSnapshotRestore.Recognizes cursor.atom →
      Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before
        [.pending (.restoreBindings (restoreDestination site demand (.minimal demand cursor parents)) cursor.atom frame)] before
  | invokeRestore {site receiver targetSpace call before} :
      receiver.mayInvoke call.reduced →
      ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase →
      HERawSnapshotRestore.Recognizes call.input →
      Instruction env policy casts bounds (.invoke site call receiver targetSpace) before
        [.pending (.restoreBindings (restoreDestination site (ReturnDemand.ofCall call call.range) receiver)
          call.input call.frame)] before
  | restoreBindings {destination input frame before access word} :
      before.snapshotAccess = some access →
      HERawSnapshotRestore.readCall access bounds before.snapshots frame input = some word →
      Instruction env policy casts bounds (.restoreBindings destination input frame) before
        (restorationOffers destination word) before
  | unifyOccurrence {site receiver demand caller reply before value frame} :
      HERawUnify.Returns caller reply value frame →
      Instruction env policy casts bounds (.unifyOccurrence site receiver demand caller reply) before
        [.pending (receiveProduced site demand value frame receiver)] before
  | functionValue {site demand cursor value frame before schedule projected kept parents} :
      cursor.Exits before.sharedScopes frame schedule value projected kept →
      Instruction env policy casts bounds (.functionValue site demand cursor value frame parents) before
        [.pending (.functionChild site demand cursor projected kept parents)] before
  | grounded {site receiver targetSpace call before entered after mode provenance outcome offers} :
      receiver.mayInvoke call.reduced →
      enterGroundedEvalc env site receiver targetSpace before call provenance = some entered →
      env.groundedAt entered.state entered.lookup call bounds mode provenance outcome after →
      PreparesEvalWord (env.diagnostics.display after) entered.state.sharedScopes.length
        entered.site call entered.receiver (nativeOffers entered.site entered.receiver call mode provenance outcome) offers →
      Instruction env policy casts bounds (.invoke site call receiver targetSpace) before offers
        (installEvalScopes (afterGrounded entered.state after outcome) call entered.receiver
          (nativeOffers entered.site entered.receiver call mode provenance outcome))
  | nativeOccurrence {site receiver call before mode provenance reply} :
      Instruction env policy casts bounds (.nativeOccurrence site receiver call mode provenance reply) before
        [.pending (.produced site receiver (ReturnDemand.ofCall call call.range) provenance
          (HERawGroundedInvocation.readValue mode reply.2 reply.1) reply.2)] before
  | emittedValue {site receiver demand before value frame} :
      ¬functionHead value →
      Instruction env policy casts bounds (.produced site receiver demand .emitted value frame) before
        [.pending (receiveProduced site demand value frame receiver)] before
  | emittedFunction {site receiver demand before value frame visible status bodyStatus children activation schedule leaf kept} :
      value = .expression status [.symbol "function",.expression bodyStatus children] →
      receiver.outerNames site before = some visible →
      installFunctionBody (env.diagnostics.display before.ambient)
        (visible ++ receiver.localScope ++ atomVariables demand.caller) status (.expression bodyStatus children)
        demand receiver.parents = some activation →
      RawBindingScopeExit.Exits frame (visible ++ receiver.localScope ++ atomVariables demand.caller).contains schedule
        activation.entry.value leaf kept →
      Instruction env policy casts bounds (.produced site receiver demand .emitted value frame) before
        [.pending (activation.enqueue site leaf kept)] before
  | rejectedFunction {site receiver demand before value frame visible shown schedule leaf kept} :
      HERawFunctionFrames.opening value = .malformed .function →
      receiver.outerNames site before = some visible → env.diagnostics.display before.ambient value = some shown →
      RawBindingScopeExit.Exits frame (visible ++ receiver.localScope ++ atomVariables demand.caller).contains schedule
        (HERawFunctionFrames.WrapperKind.function.diagnostic value shown) leaf kept →
      Instruction env policy casts bounds (.produced site receiver demand .emitted value frame) before
        [.pending (receiveProduced site demand leaf kept receiver)] before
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
      (casts site.typeContext).Casts before.ambient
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
      (casts site.typeContext).Casts before.ambient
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
  | openCaptureOperand {site demand scope operand caller handlerDepth surplus activation before} :
      installCaptureOperand (env.diagnostics.display before.ambient) scope operand demand handlerDepth surplus = some activation →
      Instruction env policy casts bounds (.openCaptureOperand site demand scope operand caller handlerDepth surplus) before
        [.pending (activation.enqueue site activation.entry.value caller)] before
  | captureBindings {site demand receiver caller answers rows before} :
      snapshotRows answers = some rows →
      Instruction env policy casts bounds (.captureBindings site demand receiver caller answers) before
        [.pending (receiveProduced site demand (RawBindingSnapshots.capture before.snapshots rows).1 caller receiver)]
        {before with snapshots := (RawBindingSnapshots.capture before.snapshots rows).2}
  | select {site written before frame visible record word reached} :
      site.visible before = some visible → Presents record frame →
      (casts site.typeContext).Selects before.ambient (applicability written visible record) before.names reached word →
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
      (casts site.typeContext).Casts before.ambient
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
  | rangeGuard {site demand range frame before next} :
      range.afterGuard env.maxStackDepth site demand frame = some next →
      Instruction env policy casts bounds (.rangeCheck site demand range frame) before [.pending next] before
  | rangeExpose {site scope tail value frame before schedule projected kept} :
      RawBindingScopeExit.Exits frame scope.contains schedule value projected kept →
      Instruction env policy casts bounds (.rangeReadback site (.expose scope :: tail) value frame) before
        [.pending (.rangeReadback site tail projected kept)] before
  | rangeFill {site name tail value frame before} :
      Instruction env policy casts bounds (.rangeReadback site (.fillPrivate name :: tail) value frame) before
        [.pending (.rangeReadback site tail (HERawRangeContinuation.resultSlot name value) frame)] before
  | rangeReport {site value frame before} :
      Instruction env policy casts bounds (.rangeReadback site [] value frame) before
        [.pending (.returnValue site value frame)] before

variable [DecidableEq Parent]

/-- A query whose word requires no function installation has exactly
the ordinary reply layout and does not open an invocation address. -/
theorem Instruction.queryPlain {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat}
    {site : Site Context Parent} {receiver : Receiver} {targetSpace : Target Context} {call : Call}
    {before : Session World Parent} {entered : EnteredEvalc Context World Parent}
    {reached : TypeReadSupply.Supply} {decision : HERawSpaceQuery.Dispatch}
    (clean : receiver.mayInvoke call.reduced) (ordinary : NonGroundedCallRel env.dispatch call.input.erase)
    (queries : refusesQuery call.input.erase = false)
    (installed : enterEvalc env site receiver targetSpace before call = some entered)
    (read : env.readEquation entered.state entered.lookup bounds call = some (decision,reached))
    (plain : hasOfferedFunction (opened entered.site call entered.receiver decision) = false) :
    Instruction env policy casts bounds (.invoke site call receiver targetSpace) before
      (opened entered.site call entered.receiver decision) {entered.state with names := reached} := by
  simpa only [installEvalScopes,scopes_after_plain_eval _ _ _ _ plain] using
    (Instruction.query (env := env) (policy := policy) (casts := casts) (bounds := bounds)
      (site := site) (receiver := receiver) (targetSpace := targetSpace) (call := call)
      clean ordinary queries installed read (plain_eval_word _ _ _ _ _ _ plain))

theorem Instruction.groundedPlain {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat}
    {site : Site Context Parent} {receiver : Receiver} {targetSpace : Target Context} {call : Call}
    {before : Session World Parent} {entered : EnteredEvalc Context World Parent} {after : World}
    {mode : NativeBindingMode} {provenance : NativeValueProvenance} {outcome : HERawGroundedInvocation.Outcome}
    (clean : receiver.mayInvoke call.reduced)
    (installed : enterGroundedEvalc env site receiver targetSpace before call provenance = some entered)
    (served : env.groundedAt entered.state entered.lookup call bounds mode provenance outcome after)
    (plain : hasOfferedFunction (nativeOffers entered.site entered.receiver call mode provenance outcome) = false) :
    Instruction env policy casts bounds (.invoke site call receiver targetSpace) before
      (nativeOffers entered.site entered.receiver call mode provenance outcome) (afterGrounded entered.state after outcome) := by
  simpa only [installEvalScopes,scopes_after_plain_eval _ _ _ _ plain] using
    (Instruction.grounded (env := env) (policy := policy) (casts := casts) (bounds := bounds)
      (site := site) (receiver := receiver) (targetSpace := targetSpace) (call := call) (entered := entered)
      clean installed served (plain_eval_word _ _ _ _ _ _ plain))

theorem selected_function_schedules_only_its_head {env : Environment Context World} {policy : Policy}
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
  exact ⟨.select live represents ((casts site.typeContext).selects_exact .. |>.mpr read), .functionOffer retained⟩

theorem interpreted_argument_cannot_use_a_direct_offer {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {target : Return}
    {before after : Session World Parent} {frame : RawBindingScopeExit.Frame} {word : List (Offer (Work Context Parent) Answer)}
    (nested : Rel policy.reentry target.demand.1.status target.demand.1.erase target.demand.2 .interpret) :
    ¬ Instruction env policy casts bounds (.evaluate site target frame) before word after := by
  intro direct
  cases direct with
  | keepArgument ready => cases Spec.Eval.Entry.functional nested ready
  | castArgument ready _ _ _ => cases Spec.Eval.Entry.functional nested ready

theorem rejoin_reads_the_reached_scope {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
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

theorem ordinary_query_step_iff
    {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds : Nat} {site : Site Context Parent} {call : Call} {receiver : Receiver} {targetSpace : Target Context}
    {before after : Session World Parent} {word : List (Offer (Work Context Parent) Answer)}
    (clean : receiver.mayInvoke call.reduced) (ordinary : NonGroundedCallRel env.dispatch call.input.erase)
    (queries : refusesQuery call.input.erase = false) :
    Instruction env policy casts bounds (.invoke site call receiver targetSpace) before word after ↔
      ∃ entered decision reached,
        enterEvalc env site receiver targetSpace before call = some entered ∧
        env.readEquation entered.state entered.lookup bounds call = some (decision,reached) ∧
        PreparesEvalWord (env.diagnostics.display entered.state.ambient) entered.state.sharedScopes.length
          entered.site call entered.receiver (opened entered.site call entered.receiver decision) word ∧
        after = installEvalScopes {entered.state with names := reached} call entered.receiver
          (opened entered.site call entered.receiver decision) := by
  constructor
  · intro ran
    cases ran with
    | query _ _ _ entered read prepared => exact ⟨_,_,_,entered,read,prepared,rfl⟩
    | grounded _ _ host _ => exact (ordinary.1 host.host).elim
    | embeddedLocal _ _ ran => cases ordinary.2.symm.trans ran.embedded
    | invokeUnify _ _ ran => cases ordinary.2.symm.trans ran.embedded
    | invokeRestore _ _ ran => cases ordinary.2.symm.trans ran.embedded
    | invokeFault _ _ _ ran => cases ordinary.2.symm.trans ran.embedded
    | invokeNativePrimitive _ _ ran _ _ _ => cases ordinary.2.symm.trans ran.embedded
    | invokeEmbedded _ _ ran _ => cases ordinary.2.symm.trans ran.embedded
    | typedError failed => exact (clean failed).elim
    | variableRefusal _ _ notAllowed _ => rw [queries] at notAllowed; cases notAllowed
  · rintro ⟨_,_,_,entered,read,prepared,rfl⟩
    exact .query clean ordinary queries entered read prepared

theorem unfinished_ordinary_equation_does_not_step
    {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds : Nat} {site : Site Context Parent} {call : Call} {receiver : Receiver} {targetSpace : Target Context}
    {before after : Session World Parent} {word : List (Offer (Work Context Parent) Answer)}
    (clean : receiver.mayInvoke call.reduced) (ordinary : NonGroundedCallRel env.dispatch call.input.erase)
    (queries : refusesQuery call.input.erase = false)
    (unfinished : ∀ entered, enterEvalc env site receiver targetSpace before call = some entered →
      env.readEquation entered.state entered.lookup bounds call = none) :
    ¬ Instruction env policy casts bounds (.invoke site call receiver targetSpace) before word after := by
  intro ran
  obtain ⟨entered,_,_,prepared,read,_,_⟩ := (ordinary_query_step_iff clean ordinary queries).mp ran
  rw [unfinished entered prepared] at read
  cases read

theorem equation_body_preserves_reached_result {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand} {body : HERawSpaceQuery.Hit}
    {receiver : Receiver} {before after : Session World Parent} {word : List (Offer (Work Context Parent) Answer)}
    (ran : Instruction env policy casts bounds (.equationResult site demand body receiver) before word after) :
    after = before ∧ word = [.pending (.produced site receiver demand .emitted body.result body.frame)] := by
  cases ran with
  | equationResult => exact ⟨rfl,rfl⟩

omit [DecidableEq Parent] in
theorem native_refusal_has_two_receivers (site : Site Context Parent) (call : Call)
    (demand : ReturnDemand) (cursor : HERawFunctionFrames.Cursor) (parents : LocalParents) :
    terminalResult site call (.ofAtom Atom.notReducible) .typed = .returnValue site call.reduced call.frame ∧
      terminalResult site call (.ofAtom Atom.notReducible) (.minimal demand cursor parents) =
        .functionValue site demand cursor (.ofAtom Atom.notReducible) call.frame parents := by
  simp [terminalResult, Value.erase_ofAtom]

omit [DecidableEq Parent] in
theorem native_offers_do_not_publish (site : Site Context Parent) (receiver : Receiver)
    (call : Call) (mode : NativeBindingMode) (provenance : NativeValueProvenance)
    (outcome : HERawGroundedInvocation.Outcome) (nested : receiver.atRoot = false) :
    (nativeOffers site receiver call mode provenance outcome).filterMap Offer.answer? = [] := by
  cases outcome <;> simp [nativeOffers,nested,List.filterMap_map,Function.comp_def,Offer.answer?]

omit [DecidableEq Parent] in
theorem native_batch_runs_from_the_top (site : Site Context Parent) (receiver : Receiver)
    (call : Call) (mode : NativeBindingMode) (provenance : NativeValueProvenance)
    (word : List HERawGroundedInvocation.NativeOccurrence) (rest : List (Work Context Parent))
    (nested : receiver.atRoot = false) :
    ((nativeOffers site receiver call mode provenance (.occurrences word)).filterMap Offer.work?).reverse ++ rest =
      word.reverse.map (Work.nativeOccurrence site receiver call mode provenance) ++ rest := by
  have ordered : (nativeOffers site receiver call mode provenance (.occurrences word)).filterMap Offer.work? =
      word.map (Work.nativeOccurrence site receiver call mode provenance) := by
    simp [nativeOffers,nested,List.filterMap_map,Function.comp_def,Offer.work?]
  rw [ordered, List.map_reverse]

omit [DecidableEq Parent] in
theorem unify_offers_remain_pending (site : Site Context Parent) (receiver : Receiver) (demand : ReturnDemand)
    (caller : RawBindingScopeExit.Frame) (word : List HERawUnify.Reply) (nested : receiver.atRoot = false) :
    (unifyOffers site receiver demand caller word).filterMap Offer.answer? = [] := by
  simp [unifyOffers,nested,List.filterMap_map,Function.comp_def,Offer.answer?]

theorem unify_occurrence_returns_through_its_receiver
    {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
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

theorem deliver_does_not_reopen {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand} {before after : Session World Parent}
    {value : Value} {frame : RawBindingScopeExit.Frame} {word : List (Offer (Work Context Parent) Answer)}
    (kept : Rel policy.reentry value.status value.erase demand.expected .deliver)
    (ran : Instruction env policy casts bounds (.entry site demand value frame) before word after) :
    after = before ∧ word = [.finished (.raw (value,frame))] := by
  cases ran with
  | deliver _ => exact ⟨rfl,rfl⟩
  | cast compared _ _ _ => cases Spec.Eval.Entry.functional kept compared

theorem casting_only_issues_pending {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand} {before after : Session World Parent}
    {value : Value} {frame : RawBindingScopeExit.Frame} {word : List (Offer (Work Context Parent) Answer)}
    (entered : Rel policy.reentry value.status value.erase demand.expected .cast)
    (ran : Instruction env policy casts bounds (.entry site demand value frame) before word after) :
    word.filterMap Offer.answer? = [] := by
  cases ran with
  | deliver kept => cases Spec.Eval.Entry.functional entered kept
  | cast _ _ _ _ => simp [castReturns, List.filterMap_map, Function.comp_def, Offer.answer?]

theorem capture_uses_the_reached_world_and_the_original_caller
    {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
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

theorem restore_reads_the_reached_session {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {destination : Destination Context Parent}
    {input : Value} {frame : RawBindingScopeExit.Frame} {before after : Session World Parent}
    {offers : List (Offer (Work Context Parent) Answer)} :
    Instruction env policy casts bounds (.restoreBindings destination input frame) before offers after ↔
      after = before ∧ ∃ access word, before.snapshotAccess = some access ∧
        HERawSnapshotRestore.readCall access bounds before.snapshots frame input = some word ∧
        offers = restorationOffers destination word := by
  constructor
  · intro ran
    cases ran with
    | restoreBindings selected read => exact ⟨rfl,_,_,selected,read,rfl⟩
  · rintro ⟨rfl,_,_,selected,read,rfl⟩
    exact .restoreBindings selected read

theorem unfinished_restoration_cannot_take_a_step {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {destination : Destination Context Parent}
    {input : Value} {frame : RawBindingScopeExit.Frame} {before after : Session World Parent}
    {offers : List (Offer (Work Context Parent) Answer)} {access : HERawSnapshotRestore.Access}
    (selected : before.snapshotAccess = some access)
    (unfinished : HERawSnapshotRestore.readCall access bounds before.snapshots frame input = none) :
    ¬ Instruction env policy casts bounds (.restoreBindings destination input frame) before offers after := by
  intro ran
  obtain ⟨_,other,_,actual,read,_⟩ := restore_reads_the_reached_session.mp ran
  have same : other = access := Option.some.inj (actual.symm.trans selected)
  subst other
  rw [unfinished] at read
  cases read

omit [DecidableEq Parent] in
theorem sentinel_does_not_reenter (site : Site Context Parent) (demand : ReturnDemand) (value : Value)
    (kept : RawBindingScopeExit.Frame) (sentinel : value.erase = Atom.notReducible) :
    afterReturn site demand value kept = [.finished (.raw (demand.reduced,kept))] := by
  simp [afterReturn,sentinel]

abbrev machineInstruction (env : Environment Context World) (policy : Policy) (casts : Context → CastReads World) (bounds : Nat) :=
  ExpressionCollection.Instruction (Instruction (Parent := Parent) env policy casts bounds) expression (Opens policy env.dispatch)

theorem a_capture_request_cannot_return_without_its_parent
    {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World} {bounds : Nat}
    {site : Site Context Parent} {demand : ReturnDemand} {cursor : HERawFunctionFrames.Cursor}
    {value : Value} {frame : RawBindingScopeExit.Frame} {parents : LocalParents}
    {before after : Session World Parent} {offers : List (Offer (Work Context Parent) Answer)}
    (isFunction : cursor.finish.isFunction = true) (noChain : cursor.chains = [])
    (needsParent : demand.complete value = .needsCapture) :
    ¬ Instruction env policy casts bounds (.functionChild site demand cursor value frame parents) before offers after := by
  intro ran
  cases ran with
  | chainNext chain _ => simp [noChain] at chain
  | frameDone _ _ done | frameDoneInside _ _ done =>
    rw [demand.complete_at_function isFunction] at done
    rw [needsParent] at done
    cases done
  | functionAgain _ _ next _ =>
    rw [needsParent] at next
    cases next
  | rangeDone finish _ _ => rw [finish] at isFunction; cases isFunction
  | operandDone isOperand _ =>
    cases (HERawFunctionFrames.Finish.function_not_operand isFunction).symm.trans isOperand

/-- Reading the live capture creates a diagnostic for its own receiver.
The reached private word and the public program world do not change in
this step. Only the diagnostic's snapshot payloads are made readable. -/
theorem capture_parent_step
    {env : Environment Context World} {policy : Policy} {casts : Context → CastReads World} {bounds : Nat}
    {site : Site Context Parent} {demand outer : ReturnDemand} {cursor saved : HERawFunctionFrames.Cursor}
    {value : Value} {frame caller : RawBindingScopeExit.Frame} {parents : LocalParents}
    {before : Session World Parent} {status : Status} {received : List Answer} {word : List RawBindingSnapshots.Result}
    {resume : List Answer → Work Context Parent} {waiting : List (ExpressionCollection.Job (Work Context Parent) Atom Answer)}
    (isFunction : cursor.finish.isFunction = true) (noChain : cursor.chains = [])
    (needsParent : demand.complete value = .needsCapture) (immediate : saved.chains = [])
    (isCapture : saved.finish.savedParent = some .capture) (rows : snapshotRows received = some word) :
    let snapshot := RawBindingSnapshots.captureParent status before.snapshots caller word
    ExpressionCollection.ChildStep (machineInstruction env policy casts bounds) (.batch resume (observeCapture status caller))
      ⟨before,waiting ++ [.ordinary (.functionChild site demand cursor value frame ((outer,saved) :: parents))],received⟩
      ⟨{before with snapshots := snapshot.2},
        waiting ++ [.ordinary (.functionValue site outer saved (HERawFunctionFrames.noReturn snapshot.1) frame parents)],
        received⟩ := by
  have projected := observe_capture_parent_exact status caller received site demand outer cursor saved value frame
    parents isFunction noChain needsParent immediate isCapture
  let snapshot := RawBindingSnapshots.captureParent status before.snapshots caller word
  have fires : machineInstruction env policy casts bounds
      ((ExpressionCollection.Completion.batch resume (observeCapture status caller)).atChild received
        (.ordinary (.functionChild site demand cursor value frame ((outer,saved) :: parents)))) before
      [.pending (.ordinary (.functionValue site outer saved (HERawFunctionFrames.noReturn snapshot.1) frame parents))]
      {before with snapshots := snapshot.2} := by
    simp only [ExpressionCollection.Completion.atChild,projected]
    exact ExpressionCollection.Instruction.ordinary
      (Instruction.capturedParentReturn isFunction noChain needsParent immediate isCapture rows)
  exact ExpressionCollection.ChildStep.pop (inside := waiting) (received := received)
    (work := .ordinary (.functionChild site demand cursor value frame ((outer,saved) :: parents))) fires

#print axioms mark_preserves_atom
#print axioms snapshot_rows_from_raw
#print axioms selected_function_schedules_only_its_head
#print axioms interpreted_argument_cannot_use_a_direct_offer
#print axioms rejoin_reads_the_reached_scope
#print axioms ordinary_query_step_iff
#print axioms unfinished_ordinary_equation_does_not_step
#print axioms equation_body_preserves_reached_result
#print axioms native_refusal_has_two_receivers
#print axioms starts_function_exact
#print axioms ReturnDemand.complete_at_function
#print axioms native_offers_do_not_publish
#print axioms native_batch_runs_from_the_top
#print axioms unify_offers_remain_pending
#print axioms unify_occurrence_returns_through_its_receiver
#print axioms deliver_does_not_reopen
#print axioms casting_only_issues_pending
#print axioms capture_uses_the_reached_world_and_the_original_caller
#print axioms top_level_restore_keeps_occurrence_order
#print axioms nested_restore_enters_pending_in_word_order
#print axioms restore_reads_the_reached_session
#print axioms unfinished_restoration_cannot_take_a_step
#print axioms sentinel_does_not_reenter
#print axioms observe_capture_parent_exact
#print axioms a_capture_request_cannot_return_without_its_parent
#print axioms capture_parent_step

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
