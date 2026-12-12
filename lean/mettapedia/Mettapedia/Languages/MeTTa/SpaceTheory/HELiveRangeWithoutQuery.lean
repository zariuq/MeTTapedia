module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReadbackSupport

/-!
# Publication without another range query

Stopped returns enter readback immediately. An allocated check can
enter and deliver, or read back its stack diagnostic without entering.
All three use the reached caller's visibility and the same raw readout.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads)
open HERawRangeContinuation (Reply ReturnAction renameReturned scope_contains_renamed mettaInstruction_renamed)
open HELiveRawPublicReports (RenamedAnswer RawWordSupported)
open RawBindingReconciliation (termSupport frameSupport)
open RawBindingScopeExit (Frame renameFrame)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (EvalWork)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies (diagnostic_renamed)

variable {Context Parent World : Type} [DecidableEq Parent]

/-- A readback and publication do not consult the type service or the
producer. Only the displayed marked value, bindings and caller scope
are moved. Support follows the actual readback and outer exit. -/
theorem completed_readback_with_support
    {env otherEnv : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds otherBounds : Nat} {readback : List ReturnAction} {source : Reply}
    {left right : Site Context Parent} {first firstEnd second : Session World Parent} {reports : List Answer}
    (p : Equiv.Perm String) (live : List String)
    (caller : right.visible second = (left.visible first).map (List.map p))
    (saved : readback.flatMap ReturnAction.names ⊆ live)
    (value : termSupport source.1 ⊆ live) (bindings : frameSupport source.2 ⊆ live)
    (ran : EvalWork (machineInstruction env policy casts bounds) first
      (.ordinary (.rangeReadback left readback source.1 source.2)) reports firstEnd) :
    firstEnd = first ∧ RawWordSupported live reports ∧ ∃ replies,
      (∀ otherCasts, EvalWork (machineInstruction otherEnv policy otherCasts otherBounds) second
        (.ordinary (.rangeReadback right (readback.map (ReturnAction.rename p))
          (renameReturned p source).1 (renameReturned p source).2)) replies second) ∧
      List.Forall₂ (RenamedAnswer p) reports replies := by
  obtain ⟨inner,visible,schedule,out,kept,read,found,exits,same,rfl⟩ := completed_range_publication_iff.mp ran
  have passed := read.support saved value bindings
  have answer := exits.support passed.2 passed.1
  refine ⟨same,?_,[.raw (out.rename p,renameFrame p kept)],?_,
    .cons (.raw ⟨rfl,RawBindingScopeExit.graph_reads_renamed p kept⟩) .nil⟩
  · intro report issued
    obtain rfl := List.mem_singleton.mp issued
    exact answer
  · intro otherCasts
    refine completed_range_publication_iff.mpr ⟨renameReturned p inner,visible.map p,schedule.rename p,_,_,read.renamed p,
      by rw [caller,found]; rfl,?_,rfl,rfl⟩
    rw [scope_contains_renamed]
    exact exits.renamed p

omit [DecidableEq Parent] in
def PendingRange.withoutQuery (range : PendingRange) (policy : Policy) (maximum : Nat) : Prop :=
  range.guard maximum = .overflow ∨ range.guard maximum = .enter ∧
    HERawInvocationSyntax.mettaEntryAction policy.reentry range.args.received.status
      range.args.received.erase range.args.range.erase = .deliver

theorem completed_check_without_query_related
    {env otherEnv : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds otherBounds : Nat} {range : PendingRange} {frame : Frame} {left right : Site Context Parent}
    {demand otherDemand : ReturnDemand} {first firstEnd second : Session World Parent} {reports : List Answer}
    (p : Equiv.Perm String) (live : List String) (limit : otherEnv.maxStackDepth = env.maxStackDepth)
    (caller : right.visible second = (left.visible first).map (List.map p))
    (saved : range.readback.flatMap ReturnAction.names ⊆ live) (args : range.args.scope ⊆ live)
    (bindings : frameSupport frame ⊆ live) (noQuery : range.withoutQuery policy env.maxStackDepth)
    (ran : EvalWork (machineInstruction env policy casts bounds) first
      (.ordinary (.rangeCheck left demand range frame)) reports firstEnd) :
    firstEnd = first ∧ RawWordSupported live reports ∧ ∃ replies,
      (∀ otherCasts, EvalWork (machineInstruction otherEnv policy otherCasts otherBounds) second
        (.ordinary (.rangeCheck right otherDemand (range.rename p) (renameFrame p frame))) replies second) ∧
      List.Forall₂ (RenamedAnswer p) reports replies := by
  have alignedGuard : (range.rename p).guard otherEnv.maxStackDepth = range.guard env.maxStackDepth := by
    rw [limit,PendingRange.guard_renamed]
  rcases noQuery with overflow | ⟨entered,delivers⟩
  · let diagnostic := HERawStackDepth.diagnostic range.args.mettaInstruction
    have selected : range.afterGuard env.maxStackDepth left demand frame =
        some (.rangeReadback left range.readback diagnostic frame) := by simp only [PendingRange.afterGuard,overflow,diagnostic]
    have moved : (range.rename p).afterGuard otherEnv.maxStackDepth right otherDemand (renameFrame p frame) =
        some (.rangeReadback right (range.readback.map (ReturnAction.rename p)) (diagnostic.rename p) (renameFrame p frame)) := by
      simp only [PendingRange.afterGuard,alignedGuard,overflow]
      change some (Work.rangeReadback right (range.readback.map (ReturnAction.rename p))
        (HERawStackDepth.diagnostic (range.args.rename p).mettaInstruction) (renameFrame p frame)) = _
      rw [mettaInstruction_renamed,diagnostic_renamed]
    obtain ⟨same,known,replies,run,paired⟩ := completed_readback_with_support
      (otherEnv := otherEnv) (otherBounds := otherBounds) (source := (diagnostic,frame))
      p live caller saved (fun _ name => args (range.args.overflow_supported name)) bindings
      ((completed_range_after_guard selected).mp ran)
    exact ⟨same,known,replies,fun otherCasts => (completed_range_after_guard moved).mpr (run otherCasts),paired⟩
  · have moved := alignedGuard.trans entered
    have delivering := (range.enter_action_renamed p policy.reentry).trans delivers
    obtain ⟨same,known,replies,run,paired⟩ := completed_readback_with_support
      (otherEnv := otherEnv) (otherBounds := otherBounds) (source := (range.args.received,frame))
      p live caller saved (fun _ name => args (range.args.received_supported name)) bindings
      ((completed_checked_delivery_iff entered delivers).mp ran)
    exact ⟨same,known,replies,fun otherCasts => (completed_checked_delivery_iff moved delivering).mpr (run otherCasts),paired⟩

#print axioms completed_readback_with_support
#print axioms completed_check_without_query_related

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
