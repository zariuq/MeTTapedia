module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEvaluation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEmbedded

@[expose] public section

/-!
# Completed explicit native invocations

The native word consists of emitted syntax, not final answers. Each
occurrence is installed before the scheduler takes a continuation,
and all of them hold the scope of one invocation.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawInvocationSyntax (Target)
open HERawTypedPreparation (CastReads)
open HERawFunctionFrames (Cursor SharedScopes)
open HERawNativePrimitive (Invocation Ready Emission)
open ScheduledAlternatives (EvalAgenda Offer)

variable {Context World Parent : Type}

/-- Source preparation of one offered occurrence keeps its complete
binding frame and the installation of its own authored atom. -/
def NativePrepared (render : World → Value → Option String) (address : Nat) (site : Site Context Parent)
    (receiver : Receiver) (demand : ReturnDemand) (invocation : Invocation) (inherited : List String)
    (emitted : Emission World) (offer : Offer (Work Context Parent) Answer) : Prop :=
  ∃ installed activation,
    HERawFunctionFrames.Installs .throughFunctions (invocation.scope inherited) emitted.result.1 [] installed ∧
    activateInstallation (render emitted.world) (invocation.scope inherited) (.callResult invocation.saved address)
      demand receiver.parents installed = some activation ∧
    offer = .pending (activation.enqueue site activation.entry.value emitted.result.2)

private theorem mapM_option_word {A B : Type} (f : A → Option B) (inputs : List A) (outputs : List B) :
    inputs.mapM f = some outputs ↔ List.Forall₂ (fun x y => f x = some y) inputs outputs := by
  induction inputs generalizing outputs with
  | nil =>
    constructor
    · intro issued
      cases Option.some.inj issued
      exact .nil
    · intro issued
      cases issued
      rfl
  | cons first rest ih =>
    rw [List.mapM_cons]
    constructor
    · intro issued
      obtain ⟨result,read,more⟩ := Option.bind_eq_some_iff.mp issued
      obtain ⟨tail,remaining,shape⟩ := Option.bind_eq_some_iff.mp more
      cases Option.some.inj shape
      exact .cons read (ih _ |>.mp remaining)
    · intro issued
      cases issued with
      | cons first tail =>
        exact Option.bind_eq_some_iff.mpr ⟨_,first,Option.bind_eq_some_iff.mpr ⟨_,(ih _).mpr tail,rfl⟩⟩

theorem native_primitive_preparation_iff (render : World → Value → Option String) (address : Nat) (site : Site Context Parent)
    (receiver : Receiver) (demand : ReturnDemand) (invocation : Invocation) (inherited : List String)
    (word : List (Emission World)) (offers : List (Offer (Work Context Parent) Answer)) :
    nativePrimitiveOffers render address site receiver demand invocation inherited word = some offers ↔
      List.Forall₂ (NativePrepared render address site receiver demand invocation inherited) word offers := by
  unfold nativePrimitiveOffers
  rw [mapM_option_word]
  constructor
  · apply List.Forall₂.imp
    intro emitted offer issued
    obtain ⟨activation,prepared,shape⟩ := Option.bind_eq_some_iff.mp issued
    exact ⟨_,activation,HERawFunctionFrames.plan_installs .throughFunctions (invocation.scope inherited) emitted.result.1 [],
      prepared,(Option.some.inj shape).symm⟩
  · apply List.Forall₂.imp
    rintro emitted offer ⟨installed,activation,parsed,prepared,rfl⟩
    refine Option.bind_eq_some_iff.mpr ⟨activation,?_,rfl⟩
    dsimp only [installNativePrimitiveResult,installInvocationChild]
    rw [parsed.exact]
    exact prepared

theorem prepared_native_primitive_does_not_publish {render : World → Value → Option String} {address : Nat}
    {site : Site Context Parent} {receiver : Receiver} {demand : ReturnDemand} {invocation : Invocation}
    {inherited : List String} {word : List (Emission World)} {offers : List (Offer (Work Context Parent) Answer)}
    (prepared : List.Forall₂ (NativePrepared render address site receiver demand invocation inherited) word offers) :
    offers.filterMap Offer.answer? = [] := by
  induction prepared with
  | nil => rfl
  | cons first _ remaining =>
    obtain ⟨_,_,_,_,rfl⟩ := first
    exact remaining

variable [DecidableEq Parent]

theorem native_primitive_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : Cursor} {frame : RawBindingScopeExit.Frame} {parents : LocalParents}
    {invocation : Invocation} {before reached : Session World Parent} {offers : List (Offer (Work Context Parent) Answer)}
    (ready : Ready env.diagnostics before.ambient cursor.atom invocation) :
    Instruction env policy casts bounds (.functionBody site demand cursor frame parents) before offers reached ↔
      ∃ word after, env.callNative site.label before.ambient invocation.function invocation.args frame word after ∧
        List.Forall₂ (NativePrepared env.diagnostics.display before.sharedScopes.length
          site (.minimal demand cursor parents) demand invocation cursor.scope) word offers ∧
        reached = {before with ambient := after, sharedScopes := scopeAfterNative before.sharedScopes invocation cursor.scope word} := by
  constructor
  · intro entered
    cases entered with
    | bodyTerminal _ terminal _ => cases terminal.symm.trans ready.embedded
    | functionInvoke eval =>
      generalize shape : cursor.atom = atom at eval
      rw [ready.input_eq] at shape
      cases eval <;> simp [Invocation.atom] at shape
    | functionMetta metta _ =>
      generalize shape : cursor.atom = atom at metta
      rw [ready.input_eq] at shape
      cases metta
      simp [Invocation.atom] at shape
    | functionOverflow exceeds =>
      unfold bodyDepthGuard at exceeds
      have metta := HERawStackDepth.overflow_requires_metta exceeds
      rw [ready.input_eq] at metta
      simp [Invocation.atom,HERawStackDepth.mettaHead] at metta
    | functionLocal localInstruction =>
      generalize shape : cursor.atom = atom at localInstruction
      rw [ready.input_eq] at shape
      cases localInstruction <;> simp [Invocation.atom] at shape
    | functionUnify unified =>
      generalize shape : cursor.atom = atom at unified
      rw [ready.input_eq] at shape
      cases unified <;> simp [Invocation.atom] at shape
    | functionRestore restores =>
      obtain ⟨_,_,shape⟩ := restores
      rw [ready.input_eq] at shape
      simp [Invocation.atom] at shape
    | functionFault fault _ => exact (ready.no_fault fault).elim
    | functionNativePrimitive other produced prepared =>
      cases ready.unique other
      exact ⟨_,_,produced,(native_primitive_preparation_iff ..).mp prepared,rfl⟩
  · rintro ⟨_,_,produced,prepared,rfl⟩
    exact .functionNativePrimitive ready produced ((native_primitive_preparation_iff ..).mpr prepared)

theorem completed_native_primitive_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : Cursor} {frame : RawBindingScopeExit.Frame} {parents : LocalParents}
    {invocation : Invocation} {before reached : Session World Parent} {reports : List Answer}
    (ready : Ready env.diagnostics before.ambient cursor.atom invocation) :
    ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression (Opens policy env.dispatch)
      before (.functionBody site demand cursor frame parents) reports reached ↔
      ∃ word after offers, env.callNative site.label before.ambient invocation.function invocation.args frame word after ∧
        List.Forall₂ (NativePrepared env.diagnostics.display before.sharedScopes.length
          site (.minimal demand cursor parents) demand invocation cursor.scope) word offers ∧
        EvalAgenda (machineInstruction env policy casts bounds)
          {before with ambient := after, sharedScopes := scopeAfterNative before.sharedScopes invocation cursor.scope word}
          ((offers.filterMap Offer.work?).map ExpressionCollection.Job.ordinary).reverse reports reached := by
  constructor
  · intro complete
    cases complete with
    | direct entered pending =>
      obtain ⟨word,after,produced,prepared,rfl⟩ := (native_primitive_step_iff ready).mp entered
      rw [prepared_native_primitive_does_not_publish prepared,List.nil_append]
      exact ⟨word,after,_,produced,prepared,pending⟩
    | delimited opened _ _ =>
      cases opened with
      | bodyCapture shape =>
        rw [ready.input_eq] at shape
        simp [Invocation.atom] at shape
  · rintro ⟨word,after,offers,produced,prepared,pending⟩
    have entered := (native_primitive_step_iff (policy := policy) (casts := casts) (bounds := bounds) ready).mpr
      ⟨word,after,produced,prepared,rfl⟩
    have complete := ExpressionCollection.CompletedCall.direct (policy := expression)
      (opening := Opens policy env.dispatch) entered pending
    simpa only [prepared_native_primitive_does_not_publish prepared,List.nil_append] using complete

theorem invoked_native_primitive_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {call : Call}
    {receiver : Receiver} {target : Target Context} {invocation : Invocation} {before reached : Session World Parent}
    {offers : List (Offer (Work Context Parent) Answer)}
    (ready : Ready env.diagnostics before.ambient call.input invocation)
    (permitted : receiver.mayInvoke call.reduced)
    (notGrounded : ¬Spec.Eval.Minimal.HostCall env.dispatch call.input.erase) :
    Instruction env policy casts bounds (.invoke site call receiver target) before offers reached ↔
      ∃ inherited word after, nativePrimitiveInherited site before call receiver = some inherited ∧
        env.callNative site.label before.ambient invocation.function invocation.args call.frame word after ∧
        List.Forall₂ (NativePrepared env.diagnostics.display before.sharedScopes.length
          site receiver (ReturnDemand.ofCall call call.range) invocation inherited) word offers ∧
        reached = {before with ambient := after, sharedScopes := scopeAfterNative before.sharedScopes invocation inherited word} := by
  constructor
  · intro entered
    cases entered with
    | typedError stopped => exact (permitted stopped).elim
    | query _ ordinary _ _ _ _ => cases ordinary.2.symm.trans ready.embedded
    | variableRefusal _ ordinary _ _ => cases ordinary.2.symm.trans ready.embedded
    | embeddedLocal _ _ localInstruction =>
      generalize shape : call.input = atom at localInstruction
      rw [ready.input_eq] at shape
      cases localInstruction <;> simp [Invocation.atom] at shape
    | invokeUnify _ _ unified =>
      generalize shape : call.input = atom at unified
      rw [ready.input_eq] at shape
      cases unified <;> simp [Invocation.atom] at shape
    | invokeRestore _ _ restores =>
      obtain ⟨_,_,shape⟩ := restores
      rw [ready.input_eq] at shape
      simp [Invocation.atom] at shape
    | invokeFault _ _ _ fault => exact (ready.no_fault fault).elim
    | invokeEmbedded _ _ installed _ =>
      exact (installed.head_disjoint ready.input_eq (by decide)).elim
    | grounded _ _ host _ => exact (notGrounded host.host).elim
    | invokeNativePrimitive _ _ other inherited produced prepared =>
      cases ready.unique other
      exact ⟨_,_,_,inherited,produced,(native_primitive_preparation_iff ..).mp prepared,rfl⟩
  · rintro ⟨_,_,_,inherited,produced,prepared,rfl⟩
    exact .invokeNativePrimitive permitted notGrounded ready inherited produced
      ((native_primitive_preparation_iff ..).mpr prepared)

#print axioms native_primitive_preparation_iff
#print axioms prepared_native_primitive_does_not_publish
#print axioms native_primitive_step_iff
#print axioms completed_native_primitive_iff
#print axioms invoked_native_primitive_step_iff

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
