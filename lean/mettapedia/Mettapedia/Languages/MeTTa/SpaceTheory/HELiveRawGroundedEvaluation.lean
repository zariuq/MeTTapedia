module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawGroundedSource
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEvaluation

@[expose] public section

/-!
# Completed ordinary grounded evaluation

Once the reached operator selects the ordinary grounded branch, a
completed invocation has one primitive execution followed by completed
raw renewal and its pending continuations. There is no direct publication
of the producer word, no equation lookup, and no expression collection
at this invocation boundary. A continuation can still open its own
expression later.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (IsErrorRel NativeBindingMode)
open Spec.Eval.Minimal (HostCall)
open Spec.Eval.Entry (Value Status)
open Spec.Eval.Completed (Policy)
open HERawEquationEntry (Call)
open HERawTypedPreparation (CastReads)
open HERawInvocationSyntax (Target)
open HERawGroundedInvocation (ExecuteBindings PrimitiveReply Outcome installExecution reached_source_entry_exact)
open HELiveRawReturns (Session Site)
open ScheduledAlternatives (EvalAgenda Offer SourceStep)

variable {Context World Parent : Type} [DecidableEq Parent]

theorem completed_grounded_source_exact (base : Environment Context World) (execute : ExecuteBindings Context World)
    (policy : Policy) (casts : Context → CastReads World) (bounds : Nat)
    (site : Site Context Parent) (call : Call) (receiver : Receiver) (targetSpace : Target Context)
    (before reached : Session World Parent) (reports : List Answer)
    (clean : receiver.mayInvoke call.reduced) (selected : HostCall base.dispatch call.input.erase) :
    let env := installExecution base execute
    ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression (Opens policy env.dispatch)
      before (.invoke site call receiver targetSpace) reports reached ↔
      base.services.scopedGroundedCall = none ∧
      ∃ (entered : EnteredEvalc Context World Parent) (after : World) (status : Status)
        (operator : GroundedValue) (arguments : List Value) (reply : PrimitiveReply) (outcome : Outcome)
        (offers : List (Offer (Work Context Parent) Answer)) (later : List Answer),
        enterEvalc env site receiver targetSpace before call = some entered ∧
        call.input = .expression status (.grounded operator :: arguments) ∧
        base.dispatch.executable (.grounded operator) ∧
        execute entered.lookup entered.state.ambient operator arguments reply after ∧
        HERawGroundedInvocation.capture (base.bindingProfile {entered.state with ambient := after} entered.lookup)
          call.input call.frame bounds reply = some outcome ∧
        PreparesEvalWord (env.diagnostics.display after) entered.state.sharedScopes.length entered.site call entered.receiver
          (nativeOffers entered.site entered.receiver call .materialized .emitted outcome) offers ∧
        EvalAgenda (machineInstruction env policy casts bounds)
          (installEvalScopes (afterGrounded entered.state after outcome) call entered.receiver
            (nativeOffers entered.site entered.receiver call .materialized .emitted outcome))
          ((offers.filterMap Offer.work?).map ExpressionCollection.Job.ordinary).reverse later reached ∧
        reports = offers.filterMap Offer.answer? ++ later := by
  let env := installExecution base execute
  have executing : HostCall env.dispatch call.input.erase := selected
  constructor
  · intro completed
    cases completed with
    | direct dispatched continuation =>
      cases dispatched with
      | typedError failed => exact (clean failed).elim
      | query _ other _ _ _ _ => exact (other.1 executing).elim
      | variableRefusal _ other _ _ => exact (other.1 executing).elim
      | embeddedLocal _ blocked _ => exact (blocked executing).elim
      | invokeUnify _ blocked _ => exact (blocked executing).elim
      | invokeRestore _ blocked _ => exact (blocked executing).elim
      | invokeFault _ blocked _ _ => exact (blocked executing).elim
      | invokeNativePrimitive _ blocked _ _ _ _ => exact (blocked executing).elim
      | invokeEmbedded _ blocked _ _ => exact (blocked executing).elim
      | @grounded _ _ _ _ _ entered after mode provenance outcome offers _ installed execution prepared =>
        obtain ⟨authorized,rfl,rfl,status,operator,arguments,reply,shape,enabled,produced,renewed⟩ :=
          (reached_source_entry_exact base execute entered.state entered.lookup call bounds mode provenance outcome after).mp execution
        exact ⟨authorized,entered,after,status,operator,arguments,reply,outcome,_,_,installed,shape,enabled,
          produced,renewed,prepared,continuation,rfl⟩
    | delimited opened _ _ => cases opened
  · rintro ⟨authorized,entered,after,status,operator,arguments,reply,outcome,offers,later,installed,shape,enabled,produced,
      renewed,prepared,continuation,rfl⟩
    have execution : env.groundedAt entered.state entered.lookup call bounds .materialized .emitted outcome after :=
      (reached_source_entry_exact base execute entered.state entered.lookup call bounds .materialized .emitted outcome after).mpr
        ⟨authorized,rfl,rfl,status,operator,arguments,reply,shape,enabled,produced,renewed⟩
    exact ExpressionCollection.CompletedCall.direct
      (policy := expression) (opening := Opens policy env.dispatch)
      (Instruction.grounded (env := env) (policy := policy) (casts := casts) (bounds := bounds)
        (site := site) (receiver := receiver) (targetSpace := targetSpace) (entered := entered)
        (mode := .materialized) (provenance := .emitted) clean installed execution prepared) continuation

/-- Plain emitted values use one generated range frame. Pending occurrences
are pushed in order and none is published while the producer runs. -/
theorem generated_plain_grounded_word_step (env : Environment Context World) (policy : Policy)
    (casts : Context → CastReads World) (bounds : Nat)
    (site : Site Context Parent) (target : Target Context) (before : Session World Parent)
    (visible : List String) (call : Call) (mode : NativeBindingMode)
    (word : List HERawGroundedInvocation.NativeOccurrence) (after : World)
    (waiting : List (ExpressionCollection.Job (Work Context Parent) Atom Answer)) (past : List Answer)
    (clean : ¬IsErrorRel call.reduced.erase) (hasScope : site.visible before = some visible)
    (served :
      let entered := enterTypedEvalc env site (target.read site.typeContext) before visible call
      env.groundedAt entered.state entered.lookup call bounds mode .emitted (.occurrences word) after)
    (plain :
      let entered := enterTypedEvalc env site (target.read site.typeContext) before visible call
      hasOfferedFunction (nativeOffers entered.site entered.receiver call mode .emitted (.occurrences word)) = false) :
    let entered := enterTypedEvalc env site (target.read site.typeContext) before visible call
    let pending := word.map fun one =>
      ExpressionCollection.Job.ordinary (.nativeOccurrence entered.site entered.receiver call mode .emitted one)
    SourceStep (machineInstruction env policy casts bounds)
      ⟨before,waiting ++ [.ordinary (.invoke site call .typed target)],past⟩
      ⟨afterGrounded entered.state after (.occurrences word),waiting ++ pending,past⟩ := by
  let entered := enterTypedEvalc env site (target.read site.typeContext) before visible call
  have installed : enterGroundedEvalc env site .typed target before call .emitted = some entered := by
    simp only [enterGroundedEvalc,enterEvalc,Receiver.lookupContext,hasScope,Option.map_some,entered]
  have queued : Instruction env policy casts bounds (.invoke site call .typed target) before
      (nativeOffers entered.site entered.receiver call mode .emitted (.occurrences word))
      (afterGrounded entered.state after (.occurrences word)) :=
    Instruction.groundedPlain (receiver := .typed) (targetSpace := target) (entered := entered) clean installed served plain
  have pending : nativeOffers entered.site entered.receiver call mode .emitted (.occurrences word) =
      word.map (fun one => Offer.pending (.nativeOccurrence entered.site entered.receiver call mode .emitted one)) := by
    have nested : entered.receiver.atRoot = false := rfl
    simp [nativeOffers,nested]
  rw [pending] at queued
  have step := SourceStep.pop (waiting := waiting) (past := past)
    (ExpressionCollection.Instruction.ordinary (policy := expression) (opening := Opens policy env.dispatch) queued)
  simpa [ScheduledAlternatives.pushes_exact,ExpressionCollection.embedOffer,List.map_map,Function.comp_def,
    List.filterMap_map,Offer.work?,Offer.answer?] using step

#print axioms completed_grounded_source_exact
#print axioms generated_plain_grounded_word_step

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
