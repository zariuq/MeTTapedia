module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveInstalledRangeReturn

/-!
# Decode the check reached by a queued reply

A checked continuation identifies the reached scope, actual filled
template, and check allocation. A local reply property can restrict a
re-entered continuation to an indexed symbolic cast without supplying
the continuation's computation or report.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open HELiveRawReturns (Session Site)
open HERawFunctionFrames (Chain)
open HERawRangeContinuation (Resumption resumeResumption reached_readback_exact)
open RawBindingScopeExit (Frame Schedule)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies (projected_symbol decode_installed_symbol)

theorem checked_resume_exact {Context Parent World : Type} {env : Environment Context World}
    {site : Site Context Parent} {demand : ReturnDemand} {saved : Chain} {address : Nat}
    {value : Value} {frame : Frame} {first ready : Session World Parent} {range : PendingRange} :
    resumeRange env site demand saved address value frame first = some (.rangeCheck site demand range frame,ready) ↔
      ∃ (resumed : Resumption) (here : List String), first.sharedScopes[address]? = some here ∧
        resumeResumption saved value = some resumed ∧ resumed.args.space = env.services.contextPayload site.typeContext ∧
        resumed.args.shortcut = none ∧ prepareRangeCheck site resumed (resumed.layout saved.scope here) frame first = (range,ready) := by
  constructor
  · intro reached
    obtain ⟨resumed,_,decoded,named,prepared⟩ := resume_range_exact.mp reached
    obtain ⟨here,available,read,rfl⟩ := reached_readback_exact.mp decoded
    cases mode : resumed.args.shortcut with
    | some value =>
      rw [prepare_stopped_range mode] at prepared
      have impossible := (Prod.mk.inj prepared).1
      cases impossible
    | none =>
      rw [prepare_checked_range mode] at prepared
      dsimp only at prepared
      obtain ⟨work,state⟩ := Prod.mk.inj prepared
      exact ⟨resumed,here,available,read,named,mode,Prod.ext (Work.rangeCheck.inj work).2.2.1 state⟩
  · rintro ⟨resumed,here,available,decoded,named,checked,shape⟩
    refine resume_range_exact.mpr ⟨resumed,_,reached_readback_exact.mpr ⟨here,available,decoded,rfl⟩,named,?_⟩
    rw [prepare_checked_range checked,shape]

def PendingRange.entryChoice (range : PendingRange) (policy : Policy) : Spec.Eval.Entry.Action :=
  HERawInvocationSyntax.mettaEntryAction policy.reentry range.args.received.status range.args.received.erase range.args.range.erase

/-- Restrict only a re-entered check. Stopped, directly delivered, and
overflow replies are not required to have symbolic input. The premises
describe the actual read and guard, not a result of replaying them. -/
def TypedReplyEntry.symbolicReentry {Context Parent World : Type} (entry : TypedReplyEntry)
    (env : Environment Context World) (policy : Policy) (site : Site Context Parent) (item : EmittedReply) : Prop :=
  let payload := env.services.contextPayload site.typeContext
  let prepared := prepareTypedRange payload env.rangeReturnToken entry.supply entry.visible entry.call
  let demand := ReturnDemand.ofCall entry.call entry.call.range
  ∀ {world ready : Session World Parent} {schedule : Schedule} {projected : Value} {kept : Frame} {range : PendingRange},
    (prepared.cursor entry.call payload entry.address).Exits world.sharedScopes item.frame schedule item.value projected kept →
    resumeRange env site demand prepared.saved entry.address projected kept world = some (.rangeCheck site demand range kept,ready) →
    range.guard env.maxStackDepth = .enter →
    (range.entryChoice policy = .cast ∨ range.entryChoice policy = .interpret) →
    ∃ subject, range.args.received.erase = .symbol subject ∧ range.entryChoice policy = .cast

theorem TypedReplyEntry.symbolicReentry_of_symbol {Context Parent World : Type} (entry : TypedReplyEntry)
    (env : Environment Context World) (policy : Policy) (site : Site Context Parent) (item : EmittedReply) {subject : String}
    (symbolic : item.value = .symbol subject) : entry.symbolicReentry env policy site item := by
  dsimp only [TypedReplyEntry.symbolicReentry]
  intro world ready schedule projected kept range exited entered _ choice
  rw [symbolic] at exited
  obtain rfl := projected_symbol exited
  obtain ⟨resumed,here,_,decode,_,_,reached⟩ := checked_resume_exact.mp entered
  let payload := env.services.contextPayload site.typeContext
  let prepared := prepareTypedRange payload env.rangeReturnToken entry.supply entry.visible entry.call
  let wanted : Resumption := ⟨symbolicReturnArgs entry.call payload subject,prepared.allocation.names.returned,env.rangeReturnToken⟩
  have actual : resumeResumption prepared.saved (.symbol subject) = some wanted :=
    decode_installed_symbol entry.call payload env.rangeReturnToken entry.supply entry.visible subject
  have same := Option.some.inj (actual.symm.trans decode)
  have arguments : range.args = (symbolicReturnArgs entry.call payload subject) := by
    have shape := congrArg (fun (armed : PendingRange × Session World Parent) => armed.1.args) reached
    exact shape.symm.trans (congrArg Resumption.args same).symm
  have notInterpret : range.entryChoice policy ≠ .interpret := by
    unfold PendingRange.entryChoice
    rw [arguments]
    simp only [symbolicReturnArgs,HERawInvocationSyntax.mettaEntryAction,Value.erase]
    split <;> decide
  refine ⟨subject,?_,choice.resolve_right notInterpret⟩
  simp only [arguments,symbolicReturnArgs,Value.erase]

#print axioms checked_resume_exact
#print axioms TypedReplyEntry.symbolicReentry_of_symbol

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
