module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawMixedReturns

@[expose] public section

/-!
# Entering a wrapper reached by minimal evaluation

The invocation classifies the binding-read input. A wrapper replaces the
active instruction, keeping its actual enclosing chain and return frames.
There is no new invocation frame between the wrapper and that receiver.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval.Entry (Value Status)
open Spec.Eval.Completed (Policy)
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads)
open HERawEquationEntry (Call)
open HERawInvocationSyntax (Target)
open HERawFunctionFrames (Cursor SharedScopes Installation Installs WrapperInput plan)
open ScheduledAlternatives (EvalAgenda Offer)

variable {Context World Parent : Type}

theorem embedded_installation_iff {render : Value → Option String} {shared : SharedScopes}
    {cursor : Cursor} {input : Value} {demand : ReturnDemand} {parents : LocalParents} {activation : BodyActivation} :
    reinstallEmbedded render shared cursor input demand parents = some activation ↔
      ∃ outside installed,
        cursor.reachedOutside shared = some outside ∧
        Installs .throughFunctions outside input (HERawFunctionFrames.asChainFrames cursor.chains) installed ∧
        activateInstallation render outside cursor.finish demand parents installed = some activation := by
  unfold reinstallEmbedded
  constructor
  · intro ready
    obtain ⟨outside,read,opened⟩ := Option.bind_eq_some_iff.mp ready
    exact ⟨outside,_,read,HERawFunctionFrames.plan_installs ..,opened⟩
  · rintro ⟨outside,installed,read,parsed,opened⟩
    refine Option.bind_eq_some_iff.mpr ⟨outside,read,?_⟩
    change activateInstallation render outside cursor.finish demand parents
      (plan .throughFunctions outside input (HERawFunctionFrames.asChainFrames cursor.chains)) = some activation
    rw [parsed.exact]
    exact opened

/-- An embedded entry adds exactly its newly installed wrappers. The
enclosing chain suffix and return weight are not replaced or counted again. -/
theorem embedded_installation_real_frame_delta {render : Value → Option String} {shared : SharedScopes}
    {cursor : Cursor} {input : Value} {demand : ReturnDemand} {parents : LocalParents} {activation : BodyActivation}
    (entered : reinstallEmbedded render shared cursor input demand parents = some activation) :
    ∃ outside added,
      cursor.reachedOutside shared = some outside ∧
      (plan .throughFunctions outside input (HERawFunctionFrames.asChainFrames cursor.chains)).frames =
        added ++ HERawFunctionFrames.asChainFrames cursor.chains ∧
      activation.cursor.chains.length + savedWrapperWeight activation.parents =
        added.length + cursor.chains.length + savedWrapperWeight parents := by
  obtain ⟨outside,installed,read,parsed,active⟩ := embedded_installation_iff.mp entered
  obtain ⟨added,layout⟩ := parsed.keeps_original_parents
  refine ⟨outside,added,read,(congrArg Installation.frames parsed.exact).trans layout,?_⟩
  have counts := activateInstallation_counts_wrappers active
  rw [layout,List.length_append] at counts
  simpa only [HERawFunctionFrames.asChainFrames,List.length_map] using counts

theorem wrapper_head_disjoint {input : Value} {status : Status} {head : String} {tail : List Value}
    (wrapper : WrapperInput input) (other : input = .expression status (.symbol head :: tail))
    (notChain : head ≠ "chain") (notFunction : head ≠ "function") : False := by
  cases wrapper with
  | chain => exact notChain (Value.symbol.inj (List.cons.inj (Value.expression.inj other).2).1.symm)
  | function => exact notFunction (Value.symbol.inj (List.cons.inj (Value.expression.inj other).2).1.symm)

theorem EmbeddedStackInput.head_disjoint {input : Value} {status : Status} {head : String} {tail : List Value}
    (source : EmbeddedStackInput input) (other : input = .expression status (.symbol head :: tail))
    (notInstalled : head ∉ ["chain","function","metta","collapse-bind"]) : False := by
  have notChain : head ≠ "chain" := fun same => notInstalled (by simp [same])
  have notFunction : head ≠ "function" := fun same => notInstalled (by simp [same])
  have notMetta : head ≠ "metta" := fun same => notInstalled (by simp [same])
  cases source with
  | wrapper written => exact wrapper_head_disjoint written other notChain notFunction
  | metta read => simp [other,HERawStackDepth.mettaHead,notMetta] at read
  | capture =>
    have same := Value.symbol.inj (List.cons.inj (Value.expression.inj other).2).1
    exact notInstalled (by simp [← same])

theorem enter_embedded_iff {env : Environment Context World} {site : Site Context Parent} {call : Call}
    {receiver : Receiver} {target : Target Context} {before : Session World Parent}
    {entered : EnteredEmbedded Context World Parent} :
    enterEmbedded env site receiver target before call = some entered ↔
      enterEvalc env site receiver target before call = some entered.evalc ∧
        entered.evalc.reinstall (env.diagnostics.display entered.evalc.state.ambient) call.input =
          some entered.activation := by
  constructor
  · intro ready
    obtain ⟨evalc,enteredEvalc,pending⟩ := Option.bind_eq_some_iff.mp ready
    obtain ⟨activation,installed,exactEntry⟩ := Option.bind_eq_some_iff.mp pending
    cases exactEntry
    exact ⟨enteredEvalc,installed⟩
  · rintro ⟨enteredEvalc,installed⟩
    cases entered
    exact Option.bind_eq_some_iff.mpr ⟨_,enteredEvalc,Option.bind_eq_some_iff.mpr ⟨_,installed,rfl⟩⟩

theorem enter_minimal_embedded_iff {env : Environment Context World} {site : Site Context Parent} {call : Call}
    {demand : ReturnDemand} {cursor : Cursor} {parents : LocalParents} {target : Target Context}
    {before : Session World Parent} {entered : EnteredEmbedded Context World Parent} :
    enterEmbedded env site (.minimal demand cursor parents) target before call = some entered ↔
      ∃ activation, reinstallEmbedded (env.diagnostics.display before.ambient) before.sharedScopes
        cursor call.input demand parents = some activation ∧
        ⟨⟨site,.minimal demand cursor parents,before,
          Receiver.lookupContext site (.minimal demand cursor parents) target⟩,activation⟩ = entered := by
  change (reinstallEmbedded (env.diagnostics.display before.ambient) before.sharedScopes
    cursor call.input demand parents).bind (fun activation => some ⟨
      ⟨site,.minimal demand cursor parents,before,Receiver.lookupContext site (.minimal demand cursor parents) target⟩,
      activation⟩) = some entered ↔ _
  rw [Option.bind_eq_some_iff]
  simp only [Option.some.injEq]

variable [DecidableEq Parent]

theorem invoked_embedded_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {call : Call}
    {receiver : Receiver} {target : Target Context} {before reached : Session World Parent}
    {offers : List (Offer (Work Context Parent) Answer)}
    (embedded : EmbeddedStackInput call.input) (clean : receiver.mayInvoke call.reduced)
    (notGrounded : ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase) :
    Instruction env policy casts bounds (.invoke site call receiver target) before offers reached ↔
      ∃ entered, enterEmbedded env site receiver target before call = some entered ∧
        reached = entered.evalc.state ∧ offers = [entered.activation.offerInstalled entered.evalc.site call.frame] := by
  constructor
  · intro issued
    cases issued with
    | typedError error => exact (clean error).elim
    | query _ ordinary _ _ _ _ => cases ordinary.2.symm.trans embedded.embedded
    | variableRefusal _ ordinary _ _ => cases ordinary.2.symm.trans embedded.embedded
    | grounded _ _ native _ => exact (notGrounded native.host).elim
    | embeddedLocal _ _ entered =>
      generalize shape : call.input = atom at entered
      cases entered <;> exact (embedded.head_disjoint shape (by decide)).elim
    | invokeUnify _ _ entered =>
      generalize shape : call.input = atom at entered
      cases entered <;> exact (embedded.head_disjoint shape (by decide)).elim
    | invokeRestore _ _ entered =>
      obtain ⟨_,_,shape⟩ := entered
      exact (embedded.head_disjoint shape (by decide)).elim
    | invokeFault _ _ excluded _ => exact (excluded embedded).elim
    | invokeNativePrimitive _ _ entered _ _ _ =>
      exact (embedded.head_disjoint entered.input_eq (by decide)).elim
    | invokeEmbedded _ _ _ entered => exact ⟨_,entered,rfl,rfl⟩
  · rintro ⟨_,entered,rfl,rfl⟩
    exact .invokeEmbedded clean notGrounded embedded entered

theorem completed_invoked_embedded_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {call : Call}
    {receiver : Receiver} {target : Target Context} {before reached : Session World Parent} {reports : List Answer}
    (embedded : EmbeddedStackInput call.input) (clean : receiver.mayInvoke call.reduced)
    (notGrounded : ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase) :
    ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression (Opens policy env.dispatch)
      before (.invoke site call receiver target) reports reached ↔
      ∃ entered later, enterEmbedded env site receiver target before call = some entered ∧
        let offers := [entered.activation.offerInstalled entered.evalc.site call.frame]
        EvalAgenda (machineInstruction env policy casts bounds) entered.evalc.state
          ((offers.filterMap Offer.work?).map ExpressionCollection.Job.ordinary).reverse later reached ∧
        reports = offers.filterMap Offer.answer? ++ later := by
  constructor
  · intro complete
    cases complete with
    | direct fired remainder =>
      obtain ⟨entered,read,rfl,rfl⟩ := (invoked_embedded_step_iff embedded clean notGrounded).mp fired
      exact ⟨entered,_,read,remainder,rfl⟩
    | delimited opened _ _ => cases opened
  · rintro ⟨entered,_,read,remainder,rfl⟩
    exact .direct ((invoked_embedded_step_iff embedded clean notGrounded).mpr ⟨entered,read,rfl,rfl⟩) remainder

theorem invoked_wrapper_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {call : Call}
    {demand : ReturnDemand} {cursor : Cursor} {parents : LocalParents} {target : Target Context}
    {before reached : Session World Parent} {offers : List (Offer (Work Context Parent) Answer)}
    (wrapper : WrapperInput call.input)
    (notGrounded : ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase) :
    Instruction env policy casts bounds (.invoke site call (.minimal demand cursor parents) target) before offers reached ↔
      ∃ outside installed activation,
        cursor.reachedOutside before.sharedScopes = some outside ∧
        Installs .throughFunctions outside call.input (HERawFunctionFrames.asChainFrames cursor.chains) installed ∧
        activateInstallation (env.diagnostics.display before.ambient) outside cursor.finish demand parents installed =
          some activation ∧
        reached = before ∧ offers = [activation.offerInstalled site call.frame] := by
  rw [invoked_embedded_step_iff (receiver := .minimal demand cursor parents) (.wrapper wrapper) trivial notGrounded]
  constructor
  · rintro ⟨entered,ready,rfl,rfl⟩
    obtain ⟨activation,installed,rfl⟩ := enter_minimal_embedded_iff.mp ready
    obtain ⟨outside,installed,read,parsed,active⟩ := embedded_installation_iff.mp installed
    exact ⟨outside,installed,activation,read,parsed,active,rfl,rfl⟩
  · rintro ⟨outside,installed,activation,read,parsed,active,rfl,rfl⟩
    exact ⟨_,enter_minimal_embedded_iff.mpr ⟨activation,
      embedded_installation_iff.mpr ⟨outside,installed,read,parsed,active⟩,rfl⟩,rfl,rfl⟩

theorem completed_invoked_wrapper_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {call : Call}
    {demand : ReturnDemand} {cursor : Cursor} {parents : LocalParents} {target : Target Context}
    {before reached : Session World Parent} {reports : List Answer}
    (wrapper : WrapperInput call.input)
    (notGrounded : ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase) :
    ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression (Opens policy env.dispatch)
      before (.invoke site call (.minimal demand cursor parents) target) reports reached ↔
      ∃ outside installed activation later,
        cursor.reachedOutside before.sharedScopes = some outside ∧
        Installs .throughFunctions outside call.input (HERawFunctionFrames.asChainFrames cursor.chains) installed ∧
        activateInstallation (env.diagnostics.display before.ambient) outside cursor.finish demand parents installed =
          some activation ∧
        EvalAgenda (machineInstruction env policy casts bounds) before
          (([activation.offerInstalled site call.frame].filterMap Offer.work?).map ExpressionCollection.Job.ordinary).reverse
          later reached ∧
        reports = [activation.offerInstalled site call.frame].filterMap Offer.answer? ++ later := by
  constructor
  · intro complete
    cases complete with
    | direct entered remainder =>
      obtain ⟨outside,installed,activation,read,parsed,active,rfl,rfl⟩ :=
        (invoked_wrapper_step_iff wrapper notGrounded).mp entered
      exact ⟨outside,installed,activation,_,read,parsed,active,remainder,rfl⟩
    | delimited opened _ _ => cases opened
  · rintro ⟨outside,installed,activation,_,read,parsed,active,remainder,rfl⟩
    exact .direct ((invoked_wrapper_step_iff wrapper notGrounded).mpr
      ⟨outside,installed,activation,read,parsed,active,rfl,rfl⟩) remainder

#print axioms embedded_installation_iff
#print axioms embedded_installation_real_frame_delta
#print axioms enter_embedded_iff
#print axioms enter_minimal_embedded_iff
#print axioms invoked_embedded_step_iff
#print axioms completed_invoked_embedded_iff
#print axioms invoked_wrapper_step_iff
#print axioms completed_invoked_wrapper_iff

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
