module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEmbedded
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeSchedule

@[expose] public section

/-!
# The generated range frame at a typed HE wrapper entry

An entered typed call has a generated outer chain waiting for evalc.
Its binding-read wrapper opens inside that chain, whereas a wrapper
entered by a minimal eval or evalc inherits that invocation's caller.
The two ways of reaching the same wrapper need not give the same result.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (IsErrorRel)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads)
open HERawEquationEntry (Call)
open HERawInvocationSyntax (Target)
open HERawFunctionFrames (Chain Cursor Installs WrapperInput Sections plan)
open HERawRangeContinuation (Args)
open ScheduledAlternatives (EvalAgenda Offer)

variable {Context World Parent : Type}

theorem typed_wrapper_preparation_iff {render : Value → Option String} {space token : GroundedValue}
    {before : TypeReadSupply.Supply} {address : Nat} {visible : List String} {call : Call}
    {prepared : TypedWrapperEntry} :
    prepareTypedWrapper render space token before address visible call = some prepared ↔
      prepared.allocation = HERawRangeContinuation.allocate before (HERawRangeContinuation.protectedNames visible call) ∧
      prepared.saved = HERawRangeContinuation.chain prepared.allocation.names call space token
        (HERawRangeContinuation.enclosingNames visible call space) ∧
      ∃ installed, Installs .throughFunctions prepared.saved.scope call.input [] installed ∧
        activateInstallation render prepared.saved.scope (.rangeResult prepared.saved address)
          (ReturnDemand.ofCall call call.range) [] installed = some prepared.activation := by
  let allocation := HERawRangeContinuation.allocate before (HERawRangeContinuation.protectedNames visible call)
  let saved := HERawRangeContinuation.chain allocation.names call space token (HERawRangeContinuation.enclosingNames visible call space)
  change ((activateInstallation render saved.scope (.rangeResult saved address) (ReturnDemand.ofCall call call.range) []
    (plan .throughFunctions saved.scope call.input [])).bind (fun work => some ⟨allocation,saved,work⟩)) = some prepared ↔ _
  constructor
  · intro entered
    obtain ⟨activation,opened,equal⟩ := Option.bind_eq_some_iff.mp entered
    rcases Option.some.inj equal with rfl
    exact ⟨rfl,rfl,_,HERawFunctionFrames.plan_installs ..,opened⟩
  · cases prepared with
    | mk prior chain activation =>
      rintro ⟨sameAllocation,sameChain,installed,parsed,opened⟩
      change prior = allocation at sameAllocation
      subst prior
      change chain = saved at sameChain
      subst chain
      exact Option.bind_eq_some_iff.mpr ⟨activation,by rwa [parsed.exact],rfl⟩

/-- An entered range frame needs no additional typing or termination
hypothesis to read its generated template. Even a cyclic child produces
the still-unbound occurrence of the private result name. -/
theorem prepared_typed_range_resumes {render : Value → Option String} {space token : GroundedValue}
    {before : TypeReadSupply.Supply} {address : Nat} {visible : List String} {call : Call} {prepared : TypedWrapperEntry}
    (entered : prepareTypedWrapper render space token before address visible call = some prepared) (value : Value) :
    HERawRangeContinuation.resume prepared.saved value = some
      ⟨call.reduced,HERawRangeContinuation.resultSlot prepared.allocation.names.result value,.ofAtom call.range,space⟩ := by
  obtain ⟨allocation,saved,_,_,_⟩ := typed_wrapper_preparation_iff.mp entered
  rw [saved,allocation]
  exact HERawRangeContinuation.resume_allocated before visible call space token value

theorem typed_evalc_reinstall_exact (env : Environment Context World) (site : Site Context Parent)
    (context : Context) (before : Session World Parent) (visible : List String) (call : Call) :
    (enterTypedEvalc env site context before visible call).reinstall (env.diagnostics.display before.ambient) call.input =
      (prepareTypedWrapper (env.diagnostics.display before.ambient) (env.services.contextPayload context)
        env.rangeReturnToken before.names before.sharedScopes.length visible call).map TypedWrapperEntry.activation := by
  let space := env.services.contextPayload context
  let range := prepareTypedRange space env.rangeReturnToken before.names visible call
  let cursor := range.cursor call space before.sharedScopes.length
  have scopeRead : cursor.reachedOutside (range.install before).sharedScopes = some range.saved.scope :=
    HERawFunctionFrames.SharedScopes.append_opens_at_length _ _
  let installed := activateInstallation (env.diagnostics.display before.ambient) range.saved.scope
    (.rangeResult range.saved before.sharedScopes.length) (ReturnDemand.ofCall call call.range) []
      (plan .throughFunctions range.saved.scope call.input [])
  change reinstallEmbedded (env.diagnostics.display before.ambient) (range.install before).sharedScopes
    cursor call.input (ReturnDemand.ofCall call call.range) [] = _
  unfold reinstallEmbedded
  rw [scopeRead]
  change installed = (installed.bind (fun activation => some ⟨range.allocation,range.saved,activation⟩)).map
    TypedWrapperEntry.activation
  cases installed <;> rfl

theorem enter_typed_embedded_iff {env : Environment Context World} {site : Site Context Parent}
    {target : Target Context} {before : Session World Parent} {call : Call} {entered : EnteredEmbedded Context World Parent} :
    enterEmbedded env site .typed target before call = some entered ↔
      let context := Receiver.lookupContext site .typed target
      ∃ visible prepared, site.visible before = some visible ∧
        prepareTypedWrapper (env.diagnostics.display before.ambient) (env.services.contextPayload context)
          env.rangeReturnToken before.names before.sharedScopes.length visible call = some prepared ∧
        entered = ⟨enterTypedEvalc env site context before visible call,prepared.activation⟩ := by
  rw [enter_embedded_iff]
  let context := Receiver.lookupContext site .typed target
  constructor
  · rintro ⟨evalc,installed⟩
    obtain ⟨visible,read,same⟩ := Option.map_eq_some_iff.mp evalc
    change enterTypedEvalc env site context before visible call = entered.evalc at same
    rw [← same] at installed
    change (enterTypedEvalc env site context before visible call).reinstall
      (env.diagnostics.display before.ambient) call.input = some entered.activation at installed
    rw [typed_evalc_reinstall_exact] at installed
    obtain ⟨prepared,installation,activation⟩ := Option.map_eq_some_iff.mp installed
    exact ⟨visible,prepared,read,installation,by cases entered; cases same; cases activation; rfl⟩
  · rintro ⟨visible,prepared,read,installed,rfl⟩
    refine ⟨Option.map_eq_some_iff.mpr ⟨visible,read,rfl⟩,?_⟩
    change (enterTypedEvalc env site context before visible call).reinstall
      (env.diagnostics.display before.ambient) call.input = some prepared.activation
    rw [typed_evalc_reinstall_exact,installed]
    rfl

private theorem installed_below_range_is_pending {render : Value → Option String} {space token : GroundedValue}
    {before : TypeReadSupply.Supply} {address : Nat} {visible : List String} {call : Call}
    {prepared : TypedWrapperEntry}
    (installed : prepareTypedWrapper render space token before address visible call = some prepared)
    (site : Site Context Parent) :
    prepared.activation.offerInstalled site call.frame =
      .pending (prepared.activation.enqueue site prepared.activation.entry.value call.frame) := by
  obtain ⟨_,_,_,_,active⟩ := typed_wrapper_preparation_iff.mp installed
  obtain ⟨_,opened⟩ := installed_activation_uses_sections active
  have notRoot : prepared.activation.cursor.finish.isRoot = false := by
    generalize Sections.split _ = sections at opened
    cases sections with
    | outside chains =>
      have equal := Option.some.inj opened
      rw [← equal]
      rfl
    | function chains status scope outer =>
      rw [activateSections] at opened
      split at opened
      · rw [← Option.some.inj opened]
        rfl
      · cases opened
  cases value : prepared.activation.entry <;>
    simp [BodyActivation.offerInstalled,BodyEntry.value,value,Cursor.atRoot,notRoot]

variable [DecidableEq Parent]

theorem invoked_typed_wrapper_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {call : Call}
    {target : Target Context} {before reached : Session World Parent}
    {offers : List (Offer (Work Context Parent) Answer)}
    (wrapper : WrapperInput call.input) (clean : ¬IsErrorRel call.reduced.erase)
    (notGrounded : ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase) :
    Instruction env policy casts bounds (.invoke site call .typed target) before offers reached ↔
      let context := Receiver.lookupContext site .typed target
      ∃ visible prepared,
        site.visible before = some visible ∧
        prepareTypedWrapper (env.diagnostics.display before.ambient) (env.services.contextPayload context)
          env.rangeReturnToken before.names before.sharedScopes.length visible call = some prepared ∧
        reached = {before with
          names := prepared.allocation.supply
          sharedScopes := before.sharedScopes ++ [prepared.saved.scope]} ∧
        offers = [.pending (prepared.activation.enqueue (site.withTypeContext context)
          prepared.activation.entry.value call.frame)] := by
  rw [invoked_embedded_step_iff (receiver := .typed) (.wrapper wrapper) clean notGrounded]
  constructor
  · rintro ⟨entered,issued,rfl,rfl⟩
    obtain ⟨visible,prepared,read,opened,rfl⟩ := enter_typed_embedded_iff.mp issued
    obtain ⟨sameNames,sameChain,_,_,_⟩ := typed_wrapper_preparation_iff.mp opened
    refine ⟨visible,prepared,read,opened,?_,congrArg List.singleton (installed_below_range_is_pending opened _)⟩
    rw [sameChain,sameNames]
    rfl
  · rintro ⟨visible,prepared,read,opened,rfl,rfl⟩
    refine ⟨_,enter_typed_embedded_iff.mpr ⟨visible,prepared,read,opened,rfl⟩,?_,?_⟩
    · obtain ⟨sameNames,sameChain,_,_,_⟩ := typed_wrapper_preparation_iff.mp opened
      rw [sameChain,sameNames]
      rfl
    · exact congrArg List.singleton (installed_below_range_is_pending opened _).symm

theorem reached_range_frame_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : Cursor} {value : Value} {frame : RawBindingScopeExit.Frame} {saved : Chain} {address : Nat}
    {before reached : Session World Parent} {offers : List (Offer (Work Context Parent) Answer)}
    (isRange : cursor.finish = .rangeResult saved address) (noChains : cursor.chains = []) :
    Instruction env policy casts bounds (.functionChild site demand cursor value frame) before offers reached ↔
      ∃ next, resumeRange env site demand saved address value frame before = some (next,reached) ∧
        offers = [.pending next] := by
  constructor
  · intro issued
    cases issued with
    | chainNext nonempty _ => rw [noChains] at nonempty; cases nonempty
    | frameDone handler _ _ => rw [isRange] at handler; cases handler
    | rangeDone finish _ launched =>
      rw [isRange] at finish
      cases finish
      exact ⟨_,launched,rfl⟩
    | functionAgain handler _ _ _ => rw [isRange] at handler; cases handler
    | operandDone operand _ => rw [isRange] at operand; cases operand
  · rintro ⟨_,launched,rfl⟩
    exact .rangeDone isRange noChains launched

/-- The range step uses the actual reached scope. A copied scope cannot
stand in for an unavailable waiting chain. -/
theorem reached_range_has_readback {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : Cursor} {value : Value} {frame : RawBindingScopeExit.Frame} {saved : Chain} {address : Nat}
    {before reached : Session World Parent} {offers : List (Offer (Work Context Parent) Answer)}
    (isRange : cursor.finish = .rangeResult saved address) (noChains : cursor.chains = [])
    (step : Instruction env policy casts bounds (.functionChild site demand cursor value frame) before offers reached) :
    ∃ resumed layout, HERawRangeContinuation.reachedReadback saved before.sharedScopes address value =
      some (resumed,layout) := by
  obtain ⟨_,opened,_⟩ := (reached_range_frame_step_iff isRange noChains).mp step
  obtain ⟨resumed,layout,read,_,_⟩ := resume_range_exact.mp opened
  exact ⟨resumed,layout,read⟩

theorem completed_typed_wrapper_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {call : Call}
    {target : Target Context} {before reached : Session World Parent} {reports : List Answer}
    (wrapper : WrapperInput call.input) (clean : ¬IsErrorRel call.reduced.erase)
    (notGrounded : ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase) :
    ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression (Opens policy env.dispatch)
      before (.invoke site call .typed target) reports reached ↔
      let context := Receiver.lookupContext site .typed target
      ∃ visible prepared,
        site.visible before = some visible ∧
        prepareTypedWrapper (env.diagnostics.display before.ambient) (env.services.contextPayload context)
          env.rangeReturnToken before.names before.sharedScopes.length visible call = some prepared ∧
        EvalAgenda (machineInstruction env policy casts bounds)
          {before with names := prepared.allocation.supply,sharedScopes := before.sharedScopes ++ [prepared.saved.scope]}
          [.ordinary (prepared.activation.enqueue (site.withTypeContext context) prepared.activation.entry.value call.frame)]
          reports reached := by
  constructor
  · intro complete
    cases complete with
    | direct entered remainder =>
      obtain ⟨visible,prepared,read,shape,rfl,rfl⟩ := (invoked_typed_wrapper_step_iff wrapper clean notGrounded).mp entered
      exact ⟨visible,prepared,read,shape,remainder⟩
    | delimited opened _ _ => cases opened
  · rintro ⟨visible,prepared,read,shape,remainder⟩
    exact .direct ((invoked_typed_wrapper_step_iff wrapper clean notGrounded).mpr
      ⟨visible,prepared,read,shape,rfl,rfl⟩) remainder

#print axioms typed_wrapper_preparation_iff
#print axioms prepared_typed_range_resumes
#print axioms typed_evalc_reinstall_exact
#print axioms enter_typed_embedded_iff
#print axioms invoked_typed_wrapper_step_iff
#print axioms reached_range_frame_step_iff
#print axioms reached_range_has_readback
#print axioms completed_typed_wrapper_iff

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
