module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports
public import Mettapedia.Machines.VersionedValidation.Execution

/-!
# Validated type reads in the live HE schedule

A reached selection or cast can use a retained read-only query. The
same HE instruction consumes the result in either case. Matching,
return handlers, and publication are not part of the cached query.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (Program)
open Mettapedia.Machines.VersionedValidation (IsVersioning RetainedDecision)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval.Completed (Policy WorldEnvironment)
open HERawTypedPreparation (CastReads)
open TypeReadSupply (Supply)

namespace HERawTypedPreparation

def CastReads.versioned {World Inference Class : Type} [DecidableEq Class] {steps : Nat}
    (source : HEImportedPullApplicability.TypeSource Inference) (bounds : HEPullRawCast.Limits)
    (snapshot : Cut steps → HEPullRawCast.Key → HEPullRawCast.Reply) (current : World → Cut steps)
    (classify : HEPullRawCast.Key → Class) (version : Cut steps → Class → Nat)
    (discipline : IsVersioning snapshot classify version)
    (available : {A : Type} → (world : World) → (query : Program HEPullRawCast.Key HEPullRawCast.Reply A) →
      Option (RetainedDecision snapshot classify version query (current world))) :
    CastReads World :=
  ⟨Inference,source,bounds,fun world => snapshot (current world),
    some (Mettapedia.Machines.VersionedValidation.execution current discipline available)⟩

end HERawTypedPreparation

namespace HELiveRawBodies

variable {Context World Parent : Type} [DecidableEq Parent]

private structure ReadTransfer (first second : Context → CastReads World) : Prop where
  casting : ∀ label world request names reached word,
    (first label).Casts world request names reached word → (second label).Casts world request names reached word
  selection : ∀ label world request names reached word,
    (first label).Selects world request names reached word → (second label).Selects world request names reached word

private theorem transfer_return {first second : Context → CastReads World} (read : ReadTransfer first second)
    {env : WorldEnvironment Context World} {policy : Policy} {task : HELiveRawReturns.Work Context Parent}
    {before after : HELiveRawReturns.Session World Parent} {word : List (ScheduledAlternatives.Offer _ _)}
    (steps : HELiveRawReturns.Instruction env policy first task before word after) :
    HELiveRawReturns.Instruction env policy second task before word after := by
  cases steps with
  | cast names entry observed => exact .cast names entry (read.casting _ _ _ _ _ _ observed)
  | scopeExit names exits => exact .scopeExit names exits
  | resumeEmpty context empty => exact .resumeEmpty context empty
  | inherit names => exact .inherit names
  | ordinaryMove move => exact .ordinaryMove move
  | ordinaryReport report => exact .ordinaryReport report
  | ordinaryDone => exact .ordinaryDone

private theorem transfer_instruction {first second : Context → CastReads World} (read : ReadTransfer first second)
    {env : Environment Context World} {policy : Policy} {bounds : Nat} {task : Work Context Parent}
    {before after : HELiveRawReturns.Session World Parent} {word : List (ScheduledAlternatives.Offer (Work Context Parent) Answer)}
    (steps : Instruction env policy first bounds task before word after) :
    Instruction env policy second bounds task before word after := by
  cases steps with
  | start a => exact .start a
  | live a => exact .live (transfer_return read a)
  | resume a b c => exact .resume a b c
  | stop a b c => exact .stop a b c
  | typedError a => exact .typedError a
  | query a b c d e f => exact .query a b c d e f
  | variableRefusal a b c d => exact .variableRefusal a b c d
  | equationResult => exact .equationResult
  | bodyTerminal a b c => exact .bodyTerminal a b c
  | chainNext a b => exact .chainNext a b
  | frameDone a b c => exact .frameDone a b c
  | frameDoneInside a b c => exact .frameDoneInside a b c
  | rangeDone a b c => exact .rangeDone a b c
  | capturedParentReturn a b c d e f => exact .capturedParentReturn a b c d e f
  | functionAgain a b c d => exact .functionAgain a b c d
  | finishRejectedWrapper a b => exact .finishRejectedWrapper a b
  | operandDone a b => exact .operandDone a b
  | functionInvoke a => exact .functionInvoke a
  | invokeEmbedded a b c d => exact .invokeEmbedded a b c d
  | functionMetta a b => exact .functionMetta a b
  | functionOverflow a => exact .functionOverflow a
  | functionLocal a => exact .functionLocal a
  | embeddedLocal a b c => exact .embeddedLocal a b c
  | functionFault a b => exact .functionFault a b
  | invokeFault a b c d => exact .invokeFault a b c d
  | functionNativePrimitive a b c => exact .functionNativePrimitive a b c
  | invokeNativePrimitive a b c d e f => exact .invokeNativePrimitive a b c d e f
  | functionUnify a => exact .functionUnify a
  | invokeUnify a b c => exact .invokeUnify a b c
  | functionRestore a => exact .functionRestore a
  | invokeRestore a b c => exact .invokeRestore a b c
  | restoreBindings a b => exact .restoreBindings a b
  | unifyOccurrence a => exact .unifyOccurrence a
  | functionValue a => exact .functionValue a
  | grounded a b c d => exact .grounded a b c d
  | nativeOccurrence => exact .nativeOccurrence
  | emittedValue a => exact .emittedValue a
  | emittedFunction a b c d => exact .emittedFunction a b c d
  | rejectedFunction a b c d => exact .rejectedFunction a b c d
  | completedMinimal => exact .completedMinimal
  | completedKeep a => exact .completedKeep a
  | completedCast a b c d => exact .completedCast a b c (read.casting _ _ _ _ _ _ d)
  | projectReturn a b => exact .projectReturn a b
  | deliver a => exact .deliver a
  | cast a b c d => exact .cast a b c (read.casting _ _ _ _ _ _ d)
  | finishCast a b c => exact .finishCast a b c
  | collectedEntry => exact .collectedEntry
  | openCaptureOperand a => exact .openCaptureOperand a
  | captureBindings a => exact .captureBindings a
  | select a b c => exact .select a b (read.selection _ _ _ _ _ _ c)
  | functionOffer a => exact .functionOffer a
  | tupleOffer => exact .tupleOffer
  | diagnosticOffer a => exact .diagnosticOffer a
  | keepArgument a => exact .keepArgument a
  | castArgument a b c d => exact .castArgument a b c (read.casting _ _ _ _ _ _ d)
  | castArrived a => exact .castArrived a
  | childrenArrived => exact .childrenArrived
  | rejoin a b => exact .rejoin a b
  | openTail a b c => exact .openTail a b c
  | returnValue a b => exact .returnValue a b
  | rangeGuard a => exact .rangeGuard a
  | rangeExpose a => exact .rangeExpose a
  | rangeFill => exact .rangeFill
  | rangeReport => exact .rangeReport

private theorem without_reuse_transfers (reads : Context → CastReads World) :
    ReadTransfer reads (fun label => (reads label).withoutReuse) ∧
    ReadTransfer (fun label => (reads label).withoutReuse) reads := by
  constructor <;> constructor
  · intro label world request names reached word observed
    exact ((reads label).casts_exact ..).mp observed
  · intro label world request names reached word observed
    exact ((reads label).selects_exact ..).mp observed
  · intro label world request names reached word observed
    exact ((reads label).casts_exact ..).mpr observed
  · intro label world request names reached word observed
    exact ((reads label).selects_exact ..).mpr observed

/-- Disabling reuse changes no instruction, including the name supply
or the ordered word of pending offers. -/
theorem instruction_without_reuse (env : Environment Context World) (policy : Policy)
    (reads : Context → CastReads World) (bounds : Nat) :
    Instruction (Parent := Parent) env policy reads bounds =
      Instruction (Parent := Parent) env policy (fun label => (reads label).withoutReuse) bounds := by
  funext task before offers after
  exact propext ⟨transfer_instruction (without_reuse_transfers reads).1,transfer_instruction (without_reuse_transfers reads).2⟩

theorem scheduled_without_reuse (env : Environment Context World) (policy : Policy)
    (reads : Context → CastReads World) (bounds : Nat) :
    machineInstruction (Parent := Parent) env policy reads bounds =
      machineInstruction (Parent := Parent) env policy (fun label => (reads label).withoutReuse) bounds := by
  unfold machineInstruction
  rw [instruction_without_reuse env policy reads bounds]

open HELiveRawPublicReports (ObservesSource ObservesFiring RunObservation public_execution_iff)

theorem source_observation_without_reuse (env : Environment Context World) (policy : Policy)
    (reads : Context → CastReads World) (bounds : Nat) (before reached : HELiveRawReturns.Session World Parent)
    (task : Work Context Parent) (keys : List String) (outcome : RunObservation) :
    ObservesSource env policy reads bounds before reached task keys outcome ↔
      ObservesSource env policy (fun label => (reads label).withoutReuse) bounds before reached task keys outcome := by
  cases outcome with
  | completed reports =>
    simp only [ObservesSource]
    rw [instruction_without_reuse env policy reads bounds]
  | aborted fault published =>
    simp only [ObservesSource,AbortedRun]
    rw [scheduled_without_reuse env policy reads bounds]

/-- Actual firings give the same completed ordered word or aborted
prefix. No assumption of termination or a stable program world is used. -/
theorem firing_observation_without_reuse (Frame : Type) (env : Environment Context World) (policy : Policy)
    (reads : Context → CastReads World) (bounds : Nat) (before reached : HELiveRawReturns.Session World Parent)
    (task : Work Context Parent) (keys : List String) (outcome : RunObservation) :
    ObservesFiring Frame env policy reads bounds before reached task keys outcome ↔
      ObservesFiring Frame env policy (fun label => (reads label).withoutReuse) bounds before reached task keys outcome :=
  (public_execution_iff Frame env policy reads bounds before reached task keys outcome).symm.trans
    ((source_observation_without_reuse env policy reads bounds before reached task keys outcome).trans
    (public_execution_iff Frame env policy (fun label => (reads label).withoutReuse) bounds before reached task keys outcome))

#print axioms instruction_without_reuse
#print axioms scheduled_without_reuse
#print axioms source_observation_without_reuse
#print axioms firing_observation_without_reuse

end HELiveRawBodies

end Mettapedia.Languages.MeTTa.SpaceTheory
