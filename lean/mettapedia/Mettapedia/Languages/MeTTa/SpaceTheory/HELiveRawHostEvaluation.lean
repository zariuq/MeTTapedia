module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodyDepth
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawCaptureDepth

@[expose] public section

/-!
# A host abort at the reached HE agenda

The abort is observed at the active instruction, including inside
private collections. It neither returns an error atom nor authorizes
running an older alternative. The preceding ordered reports and the
world reached by the preceding firings remain part of the observation.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Mettapedia.Machines.ProgressObservation (observePath)
open Spec.Eval.Entry (Status Value)
open Spec.Eval.Completed (Policy)
open HELiveRawReturns (Session)
open HERawTypedPreparation (CastReads)
open ExpressionCollection (Job)
open ScheduledAlternatives (EvalAgenda Offer Source SourceStep)

variable {Context World Parent : Type}

abbrev ScheduledJob (Context Parent : Type) := Job (Work Context Parent) Atom Answer

/-- The host boundary follows the same active child as ordinary evaluation.
The unlocated and unfinished cases do not supply a failure witness. -/
inductive AbortsAt (env : Environment Context World) :
    Session World Parent → ScheduledJob Context Parent → HostAbort → Prop where
  | emptyHead {before site demand cursor frame parents depth} :
      pendingBodyDepth (before.parentSourceDepth site.parent) cursor parents = some depth →
      bodyDepthGuard env.maxStackDepth (before.parentSourceDepth site.parent) cursor parents = .emptyHeadAbort →
      AbortsAt env before (.ordinary (.functionBody site demand cursor frame parents))
        (.emptyHead cursor.atom env.maxStackDepth depth)
  | missingOperand {before site demand cursor frame parents status} :
      cursor.atom = .expression status [.symbol "collapse-bind"] →
      AbortsAt env before (.ordinary (.functionBody site demand cursor frame parents)) (.missingCaptureOperand cursor.atom)
  | retained {before fault} : AbortsAt env before (.ordinary (.hostAbort fault)) fault
  | collection {before original older child received completion fault} :
      AbortsAt env before (completion.atChild received child) fault →
      AbortsAt env before (.collect original (older ++ [child]) received completion) fault

variable [DecidableEq Parent]

/-- A capture can only open a collector, never use the ordinary
instruction route. An operand-free capture cannot open that collector. -/
theorem capture_is_not_ordinary {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site demand cursor frame parents before after offers}
    {status : Status} {tail : List Value} (written : cursor.atom = .expression status (.symbol "collapse-bind" :: tail)) :
    ¬ Instruction (Parent := Parent) env policy casts bounds (.functionBody site demand cursor frame parents) before offers after := by
  intro normal
  cases normal with
  | bodyTerminal _ ended _ => simp [written,Value.erase,Spec.Eval.Minimal.embeddedInstruction] at ended
  | functionInvoke request =>
    generalize input : cursor.atom = atom at request
    rw [written] at input
    cases request <;> simp at input
  | functionMetta request _ =>
    generalize input : cursor.atom = atom at request
    rw [written] at input
    cases request
    simp at input
  | functionOverflow exceeds =>
    have metta := HERawStackDepth.overflow_requires_metta exceeds
    simp [written,HERawStackDepth.mettaHead] at metta
  | functionLocal operation =>
    generalize input : cursor.atom = atom at operation
    rw [written] at input
    cases operation <;> simp at input
  | functionFault fault _ =>
    have reported := (HERawPrimitiveFaults.inspect_exact ..).mpr fault
    rw [written,HERawPrimitiveFaults.no_diagnostic_for_unlisted_head _ _ _ _ _ rfl] at reported
    cases reported
  | functionNativePrimitive ready _ _ =>
    have same := ready.input_eq
    rw [written] at same
    simp [HERawNativePrimitive.Invocation.atom] at same
  | functionUnify unified =>
    generalize input : cursor.atom = atom at unified
    rw [written] at input
    cases unified <;> simp at input
  | functionRestore restores =>
    obtain ⟨_,_,shape⟩ := restores
    rw [written] at shape
    simp at shape

theorem AbortsAt.no_instruction {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {before : Session World Parent} {job : ScheduledJob Context Parent}
    {fault : HostAbort} (aborts : AbortsAt env before job fault) :
    ∀ offers after, ¬ machineInstruction env policy casts bounds job before offers after := by
  induction aborts with
  | @emptyHead site demand cursor frame parents depth _ gate =>
    intro offers after ran
    have blocked : bodyDepthGuard env.maxStackDepth (before.parentSourceDepth site.parent) cursor parents ≠ .enter := by
      rw [gate]
      decide
    cases ran with
    | ordinary normal =>
      have overflow := ((blocked_body_step_iff blocked).mp normal).1
      rw [gate] at overflow
      cases overflow
    | enter opened =>
      cases opened with
      | bodyCapture written =>
        have inspected := HERawStackDepth.nonentry_requires_head_inspection blocked
        simp [written,HERawStackDepth.mettaHead,HERawStackDepth.emptyHead] at inspected
  | missingOperand written =>
    intro offers after ran
    cases ran with
    | ordinary normal => exact capture_is_not_ordinary written normal
    | enter opened =>
      cases opened with
      | bodyCapture shape => simp [written] at shape
  | retained =>
    intro offers after ran
    cases ran with
    | ordinary normal => cases normal
    | enter opened => cases opened
  | @collection original older child received completion fault _ childStops =>
    intro offers after ran
    obtain ⟨_,_,step,_⟩ := ExpressionCollection.unfinished_requires_child ran (by simp)
    generalize pending : older ++ [child] = inside at step
    cases step with
    | pop first =>
      have same := congrArg List.reverse pending
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at same
      exact childStops _ _ (same.1 ▸ first)

theorem AbortsAt.no_source_step {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {before : Session World Parent} {job : ScheduledJob Context Parent}
    {fault : HostAbort} (aborts : AbortsAt env before job fault) (older : List (ScheduledJob Context Parent))
    (past : List Answer) (after : Source (Session World Parent) (ScheduledJob Context Parent) Answer) :
    ¬ SourceStep (machineInstruction env policy casts bounds) ⟨before,older ++ [job],past⟩ after := by
  intro runs
  generalize pending : older ++ [job] = inside at runs
  cases runs with
  | pop first =>
    have same := congrArg List.reverse pending
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at same
    exact aborts.no_instruction _ _ (same.1 ▸ first)

theorem AbortsAt.no_completed_agenda {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {before after : Session World Parent} {job : ScheduledJob Context Parent}
    {fault : HostAbort} (aborts : AbortsAt env before job fault) (older : List (ScheduledJob Context Parent)) (word : List Answer) :
    ¬ EvalAgenda (machineInstruction env policy casts bounds) before (job :: older) word after := by
  intro finished
  cases finished with
  | cons first _ =>
    cases first with
    | fire instruction _ => exact aborts.no_instruction _ _ instruction

theorem AbortsAt.no_framed_step (Frame : Type) {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {before : Session World Parent} {job : ScheduledJob Context Parent}
    {fault : HostAbort} (aborts : AbortsAt env before job fault)
    (older : List (ScheduledJob Context Parent)) (past : List Answer)
    {after : Config (Session World Parent) (ScheduledAlternatives.Control (ScheduledJob Context Parent) Answer) Frame Answer} :
    ¬ (ScheduledAlternatives.machine Frame (machineInstruction env policy casts bounds)).Step
      (ScheduledAlternatives.quiescent Frame ⟨before,older ++ [job],past⟩) after := by
  intro executes
  cases executes with
  | internal advanced =>
    obtain ⟨work,waiting,_,control,_,_,ran⟩ := advanced
    have same := congrArg ScheduledAlternatives.Control.pending control
    change (older ++ [job]).reverse = work :: waiting at same
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at same
    exact aborts.no_instruction _ _ ((List.cons.inj same).1.symm ▸ ran)
  | publish emitted => cases emitted

theorem AbortsAt.no_firing (Frame : Type) {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {before : Session World Parent} {job : ScheduledJob Context Parent}
    {fault : HostAbort} (aborts : AbortsAt env before job fault)
    (older : List (ScheduledJob Context Parent)) (past : List Answer)
    {current next : Fired (ScheduledAlternatives.machine Frame (machineInstruction env policy casts bounds))}
    (represented : Represents current (ScheduledAlternatives.quiescent Frame ⟨before,older ++ [job],past⟩))
    (event : current ⟶ next) : False := by
  obtain ⟨_,step,_⟩ := store_to_machine represented ⟨event.val,event.property⟩
  exact aborts.no_framed_step Frame older past step

/-- Retain the prefix which really ran, without inventing a completed
empty search or clearing the obligations that were not run. -/
def AbortedRun (env : Environment Context World) (policy : Policy) (casts : Context → CastReads World) (bounds : Nat)
    (before : Session World Parent) (initial : Work Context Parent) (reached : Session World Parent)
    (fault : HostAbort) (publicWord : List Answer) : Prop :=
  ∃ older active,
    Relation.ReflTransGen (SourceStep (machineInstruction env policy casts bounds))
      ⟨before,[.ordinary initial],[]⟩ ⟨reached,older ++ [active],publicWord⟩ ∧ AbortsAt env reached active fault

theorem aborted_firing_iff (Frame : Type) (env : Environment Context World) (policy : Policy)
    (casts : Context → CastReads World) (bounds : Nat) (before : Session World Parent) (initial : Work Context Parent)
    (reached : Session World Parent) (fault : HostAbort) (publicWord : List Answer) :
    AbortedRun env policy casts bounds before initial reached fault publicWord ↔
      let machine := ScheduledAlternatives.machine Frame (machineInstruction env policy casts bounds)
      ∃ older active, ∃ (first last : Fired machine) (path : Quiver.Path first last),
        Represents first (ScheduledAlternatives.quiescent Frame ⟨before,[.ordinary initial],[]⟩) ∧
        Represents last (ScheduledAlternatives.quiescent Frame ⟨reached,older ++ [active],publicWord⟩) ∧
        observePath (publication machine) path = publicWord ∧ AbortsAt env reached active fault := by
  dsimp only
  constructor
  · rintro ⟨older,active,ran,fails⟩
    obtain ⟨first,last,path,origin,stop,reports⟩ := (ScheduledAlternatives.source_firing_iff Frame _ _ _).mp ran
    exact ⟨older,active,first,last,path,origin,stop,reports.symm,fails⟩
  · rintro ⟨older,active,first,last,path,origin,stop,reports,fails⟩
    exact ⟨older,active,(ScheduledAlternatives.source_firing_iff Frame _ _ _).mpr
      ⟨first,last,path,origin,stop,reports.symm⟩,fails⟩

#print axioms capture_is_not_ordinary
#print axioms AbortsAt.no_instruction
#print axioms AbortsAt.no_source_step
#print axioms AbortsAt.no_completed_agenda
#print axioms AbortsAt.no_firing
#print axioms aborted_firing_iff

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
