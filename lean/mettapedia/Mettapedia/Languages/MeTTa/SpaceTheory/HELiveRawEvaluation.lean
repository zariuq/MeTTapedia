module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection.Completed

@[expose] public section

/-!
# Completed live HE evaluation on the Transform step

The source composition uses the live local judgments for typed calls,
context selection, host effects, and return to a parent. A private
expression finishes its child evaluation before running its publication
or continuation. The physical correspondence preserves the reached
session and the ordered word of annotated answers, not only the answer
bag at the endpoint.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Mettapedia.Machines.ProgressObservation (observePath)
open Spec.Eval.Entry (Action Value)
open Spec.Eval.Completed (Policy)
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads)
open ScheduledAlternatives (EvalAgenda EvalWork Offer)

variable {Context Parent World : Type} [DecidableEq Parent]

theorem completed_call_firings_iff (Frame : Type) (env : Environment Context World) (policy : Policy)
    (casts : Context → CastReads World) (bounds : Nat) (before reached : Session World Parent)
    (work : Work Context Parent) (reports : List Answer) :
    ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression (Opens policy env.dispatch)
      before work reports reached ↔
      let machine := ScheduledAlternatives.machine Frame (machineInstruction env policy casts bounds)
      ∃ (first last : Fired machine) (path : Quiver.Path first last),
        Represents first (ScheduledAlternatives.quiescent Frame ⟨before,[.ordinary work],[]⟩) ∧
        Represents last (ScheduledAlternatives.quiescent Frame ⟨reached,[],reports⟩) ∧
        observePath (publication machine) path = reports := by
  rw [ExpressionCollection.completed_call_iff,← EvalAgenda.singleton_iff]
  simpa only [List.reverse_singleton] using
    ScheduledAlternatives.completed_firing_iff Frame (machineInstruction env policy casts bounds) before reached
      [ExpressionCollection.Job.ordinary work] reports

/-- Starting an authored input performs the complete source wrapper
installation with no outside frame or inherited bindings. It uses the
same scheduler as every other activation. -/
theorem authored_entry_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {input : Value}
    {before reached : Session World Parent} {offers : List (Offer (Work Context Parent) Answer)} :
    Instruction env policy casts bounds (.start site input) before offers reached ↔
      ∃ installed activation,
        HERawFunctionFrames.Installs .throughFunctions [] input [] installed ∧
        activateInstallation (env.diagnostics.display before.ambient) [] .root (ReturnDemand.atRoot input)
          [] installed = some activation ∧
        reached = before ∧ offers = [.pending (activation.enqueue site activation.entry.value [])] := by
  constructor
  · intro fired
    cases fired with
    | start active =>
      exact ⟨_,_,HERawFunctionFrames.plan_installs .throughFunctions [] input [],active,rfl,rfl⟩
  · rintro ⟨installed,activation,parsed,active,rfl,rfl⟩
    apply Instruction.start
    unfold installRoot
    rw [parsed.exact]
    exact active

theorem completed_authored_input_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {input : Value}
    {before reached : Session World Parent} {reports : List Answer} :
    ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression (Opens policy env.dispatch)
      before (.start site input) reports reached ↔
      ∃ installed activation,
        HERawFunctionFrames.Installs .throughFunctions [] input [] installed ∧
        activateInstallation (env.diagnostics.display before.ambient) [] .root (ReturnDemand.atRoot input)
          [] installed = some activation ∧
        EvalWork (machineInstruction env policy casts bounds) before
          (.ordinary (activation.enqueue site activation.entry.value [])) reports reached := by
  constructor
  · intro completed
    cases completed with
    | direct fired remaining =>
      obtain ⟨installed,activation,parsed,active,rfl,rfl⟩ := authored_entry_step_iff.mp fired
      exact ⟨installed,activation,parsed,active,EvalAgenda.singleton_iff.mp remaining⟩
    | delimited opened _ _ => cases opened
  · rintro ⟨installed,activation,parsed,active,remaining⟩
    exact .direct (authored_entry_step_iff.mpr ⟨installed,activation,parsed,active,rfl,rfl⟩)
      (EvalAgenda.singleton_iff.mpr remaining)

theorem root_value_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : HERawFunctionFrames.Cursor} {value : Value} {frame : RawBindingScopeExit.Frame}
    {before reached : Session World Parent} {offers : List (Offer (Work Context Parent) Answer)}
    (root : cursor.atRoot = true) :
    Instruction env policy casts bounds (.functionValue site demand cursor value frame) before offers reached ↔
      reached = before ∧ offers = [.pending (.functionChild site demand cursor value frame)] := by
  constructor
  · intro fired
    cases fired with
    | functionValue passed =>
      obtain ⟨rfl,rfl⟩ := (HERawFunctionFrames.Cursor.root_exit_exact root).mp passed
      exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .functionValue (schedule := ⟨[],[]⟩) ((HERawFunctionFrames.Cursor.root_exit_exact root).mpr ⟨rfl,rfl⟩)

private theorem allows_functional (origin : EntryOrigin) (policy : Spec.Eval.Entry.ReentryPolicy)
    {status : Spec.Eval.Entry.Status} {atom expected : Atom} {first second : Action}
    (left : origin.Allows policy status atom expected first) (right : origin.Allows policy status atom expected second) :
    first = second := by
  cases origin with
  | callReturn => exact Spec.Eval.Entry.functional left right
  | primitiveMetta => exact left.symm.trans right

/-- For a demand that really interprets this expression, direct delivery
and direct casting cannot explain a completed evaluation. The selected
child call must finish in the reached world before the saved destination
receives the selected word. -/
theorem interpreted_entry_completion_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {before reached : Session World Parent}
    {site : Site Context Parent} {demand : ReturnDemand} {status : Spec.Eval.Entry.Status}
    {head : Value} {arguments : List Value} {frame : RawBindingScopeExit.Frame}
    {destination : Destination Context Parent} {origin : EntryOrigin} {reports : List Answer}
    (interprets : origin.Allows policy.reentry status (Value.expression status (head :: arguments)).erase
      demand.expected .interpret) :
    ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression (Opens policy env.dispatch)
      before (.entry site demand (.expression status (head :: arguments)) frame destination origin) reports reached ↔
      ∃ between raw,
        EvalAgenda (machineInstruction env policy casts bounds) before
          [.ordinary (.select site (written status head arguments demand.expected (demand.caller :: demand.live)) frame)] raw between ∧
        ExpressionCollection.Closes (machineInstruction env policy casts bounds) expression
          (Value.expression status (head :: arguments)).erase (.selected destination.collector) between raw reports reached := by
  constructor
  · intro finished
    cases finished with
    | direct step _ =>
      cases step with
      | deliver kept => cases allows_functional origin policy.reentry interprets kept
      | cast compared _ _ _ => cases allows_functional origin policy.reentry interprets compared
    | delimited opened child close =>
      cases opened with
      | range _ =>
        exact ⟨_,_,child.to_plain_agenda (ExpressionCollection.Completion.selected_plain _ _),close⟩
  · rintro ⟨between,raw,child,close⟩
    exact .delimited (.range interprets)
      (ExpressionCollection.PrivateRun.of_plain_agenda (ExpressionCollection.Completion.selected_plain _ _) child) close

#print axioms completed_call_firings_iff
#print axioms authored_entry_step_iff
#print axioms completed_authored_input_iff
#print axioms root_value_step_iff
#print axioms interpreted_entry_completion_iff

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
