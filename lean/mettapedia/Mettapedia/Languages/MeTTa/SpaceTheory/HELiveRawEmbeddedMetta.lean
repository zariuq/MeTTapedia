module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEmbedded
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodyDepth

@[expose] public section

/-!
# Materialized HE primitives on the reached eval stack

An eval's materialized primitive replaces the active instruction. It
does not add a frame to the minimal caller or remove the typed call's
saved range. A materialized `metta` is therefore checked at that depth
and about that marked atom, before it reads the address it names.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawFunctionFrames (Cursor SharedScopes Sections Installs plan asChainFrames)
open HERawInvocationSyntax (Target)
open HERawTypedPreparation (CastReads)
open ScheduledAlternatives (Offer)

variable {Context World Parent : Type}

def primitiveReplacement (cursor : Cursor) (outside : List String) (input : Value)
    (demand : ReturnDemand) (parents : LocalParents) : BodyActivation :=
  ⟨.pending input,demand,{cursor with atom := input, outside := outside},parents⟩

theorem reinstall_primitive_exact (render : Value → Option String) (shared : SharedScopes)
    (cursor : Cursor) (input : Value) (demand : ReturnDemand) (parents : LocalParents)
    (primitive : HERawFunctionFrames.opening input = .primitive) :
    reinstallEmbedded render shared cursor input demand parents =
      (cursor.reachedOutside shared).map fun outside => primitiveReplacement cursor outside input demand parents := by
  have installed (outside : List String) : plan .throughFunctions outside input (asChainFrames cursor.chains) =
      ⟨.pending input,asChainFrames cursor.chains⟩ := (Installs.pending primitive).exact
  have sections : Sections.split (asChainFrames cursor.chains) = .outside cursor.chains :=
    Sections.split_frames (.outside cursor.chains)
  unfold reinstallEmbedded
  cases reached : cursor.reachedOutside shared with
  | none => rfl
  | some outside =>
    change activateInstallation render outside cursor.finish demand parents
      (plan .throughFunctions outside input (asChainFrames cursor.chains)) = _
    rw [installed]
    unfold activateInstallation
    rw [sections]
    rfl

theorem enter_minimal_primitive_exact (env : Environment Context World) (site : Site Context Parent)
    (demand : ReturnDemand) (cursor : Cursor) (parents : LocalParents) (target : Target Context)
    (before : Session World Parent) (call : Call) (primitive : HERawFunctionFrames.opening call.input = .primitive) :
    enterEmbedded env site (.minimal demand cursor parents) target before call =
      (cursor.reachedOutside before.sharedScopes).map fun outside =>
        ⟨⟨site,.minimal demand cursor parents,before,
          Receiver.lookupContext site (.minimal demand cursor parents) target⟩,
          primitiveReplacement cursor outside call.input demand parents⟩ := by
  change (reinstallEmbedded (env.diagnostics.display before.ambient) before.sharedScopes cursor call.input demand parents).bind
    (fun activation => some (EnteredEmbedded.mk ⟨site,.minimal demand cursor parents,before,
      Receiver.lookupContext site (.minimal demand cursor parents) target⟩ activation)) = _
  rw [reinstall_primitive_exact _ _ _ _ _ _ primitive]
  cases cursor.reachedOutside before.sharedScopes <;> rfl

def typedPrimitiveReplacement (env : Environment Context World) (site : Site Context Parent) (context : Context)
    (before : Session World Parent) (visible : List String) (call : Call) : EnteredEmbedded Context World Parent :=
  let space := env.services.contextPayload context
  let range := prepareTypedRange space env.rangeReturnToken before.names visible call
  ⟨enterTypedEvalc env site context before visible call,
    primitiveReplacement (range.cursor call space before.sharedScopes.length) range.saved.scope
      call.input (ReturnDemand.ofCall call call.range) []⟩

theorem enter_typed_primitive_exact (env : Environment Context World) (site : Site Context Parent)
    (target : Target Context) (before : Session World Parent) (call : Call)
    (primitive : HERawFunctionFrames.opening call.input = .primitive) :
    enterEmbedded env site .typed target before call =
      (site.visible before).map fun visible =>
        typedPrimitiveReplacement env site (Receiver.lookupContext site .typed target) before visible call := by
  unfold enterEmbedded enterEvalc
  cases visible : site.visible before with
  | none => rfl
  | some names =>
    let context := Receiver.lookupContext site .typed target
    let space := env.services.contextPayload context
    let range := prepareTypedRange space env.rangeReturnToken before.names names call
    let cursor := range.cursor call space before.sharedScopes.length
    change (reinstallEmbedded (env.diagnostics.display before.ambient) (range.install before).sharedScopes
      cursor call.input (ReturnDemand.ofCall call call.range) []).bind
        (fun activation => some (EnteredEmbedded.mk (enterTypedEvalc env site context before names call) activation)) = _
    have reached : cursor.reachedOutside (range.install before).sharedScopes = some range.saved.scope :=
      SharedScopes.append_opens_at_length _ _
    rw [reinstall_primitive_exact _ _ _ _ _ _ primitive,reached]
    rfl

theorem metta_opens_as_primitive {input : Value} (isMetta : HERawStackDepth.mettaHead input = true) :
    HERawFunctionFrames.opening input = .primitive := by
  obtain ⟨_,_,rfl⟩ := (HERawStackDepth.metta_head_exact input).mp isMetta
  rfl

theorem entered_minimal_primitive_preserves_depth {env : Environment Context World} {site : Site Context Parent}
    {demand : ReturnDemand} {cursor : Cursor} {parents : LocalParents} {target : Target Context}
    {before : Session World Parent} {call : Call} {entered : EnteredEmbedded Context World Parent}
    (primitive : HERawFunctionFrames.opening call.input = .primitive)
    (installed : enterEmbedded env site (.minimal demand cursor parents) target before call = some entered) :
    pendingBodyDepth (entered.evalc.state.parentSourceDepth entered.evalc.site.parent)
      entered.activation.cursor entered.activation.parents = pendingBodyDepth (before.parentSourceDepth site.parent) cursor parents := by
  rw [enter_minimal_primitive_exact _ _ _ _ _ _ _ _ primitive] at installed
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp installed
  rfl

theorem entered_typed_primitive_preserves_evalc_depth {env : Environment Context World} {site : Site Context Parent}
    {target : Target Context} {before : Session World Parent} {call : Call} {entered : EnteredEmbedded Context World Parent}
    (primitive : HERawFunctionFrames.opening call.input = .primitive)
    (installed : enterEmbedded env site .typed target before call = some entered) :
    pendingBodyDepth (entered.evalc.state.parentSourceDepth entered.evalc.site.parent)
      entered.activation.cursor entered.activation.parents = (before.parentSourceDepth site.parent).map (· + 2) := by
  rw [enter_typed_primitive_exact _ _ _ _ _ primitive] at installed
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp installed
  change (((before.parentSourceDepth site.parent).map (· + 1)).map (· + 0)).map (· + 1) = _
  cases before.parentSourceDepth site.parent <;> rfl

theorem installed_materialized_metta_pending {env : Environment Context World} {site : Site Context Parent}
    {receiver : Receiver} {target : Target Context} {before : Session World Parent} {call : Call}
    {entered : EnteredEmbedded Context World Parent}
    (isMetta : HERawStackDepth.mettaHead call.input = true)
    (installed : enterEmbedded env site receiver target before call = some entered) :
    entered.activation.entry = .pending call.input ∧ entered.activation.cursor.atom = call.input := by
  have opened := (enter_embedded_iff.mp installed).2
  cases receiverRead : entered.evalc.receiver with
  | typed => simp [EnteredEvalc.reinstall,receiverRead] at opened
  | minimal demand cursor parents =>
    simp only [EnteredEvalc.reinstall,receiverRead] at opened
    rw [reinstall_primitive_exact _ _ _ _ _ _ (metta_opens_as_primitive isMetta)] at opened
    obtain ⟨_,_,same⟩ := Option.map_eq_some_iff.mp opened
    rw [← same]
    exact ⟨rfl,rfl⟩

variable [DecidableEq Parent]

/-- An installed materialized `metta` uses the authored instruction's
guard. Before entry it can only return the diagnostic about the reached
atom, and it cannot step at all if the depth is unavailable. -/
theorem blocked_materialized_metta_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {receiver : Receiver}
    {target : Target Context} {before after : Session World Parent} {call : Call}
    {entered : EnteredEmbedded Context World Parent} {offers : List (Offer (Work Context Parent) Answer)}
    (isMetta : HERawStackDepth.mettaHead call.input = true)
    (installed : enterEmbedded env site receiver target before call = some entered)
    (blocked : bodyDepthGuard env.maxStackDepth (entered.evalc.state.parentSourceDepth entered.evalc.site.parent)
      entered.activation.cursor entered.activation.parents ≠ .enter) :
    let active := entered.activation
    Instruction env policy casts bounds (active.enqueue entered.evalc.site active.entry.value call.frame)
      entered.evalc.state offers after ↔
      bodyDepthGuard env.maxStackDepth (entered.evalc.state.parentSourceDepth entered.evalc.site.parent)
        active.cursor active.parents = .overflow ∧ after = entered.evalc.state ∧
        offers = [.pending (.functionValue entered.evalc.site active.demand active.cursor
          (HERawStackDepth.diagnostic call.input) call.frame active.parents)] := by
  obtain ⟨pending,subject⟩ := installed_materialized_metta_pending isMetta installed
  dsimp only
  simp only [BodyActivation.enqueue,pending,BodyEntry.value,← subject]
  exact blocked_body_step_iff blocked

#print axioms reinstall_primitive_exact
#print axioms enter_minimal_primitive_exact
#print axioms enter_typed_primitive_exact
#print axioms entered_minimal_primitive_preserves_depth
#print axioms entered_typed_primitive_preserves_evalc_depth
#print axioms blocked_materialized_metta_step_iff

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
