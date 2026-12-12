module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveGeneratedSymbolRange
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEntryCoordinates

/-!
# Replaying a symbolic reply at an installed typed receiver

The receiver installed at invocation owns the return demand and the
saved template. A completed reply supplies its actual scope exit and
the address read at that exit. Neither is chosen by replay.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawFunctionFrames (Cursor)
open HERawRangeContinuation (Args Resumption resultSlot resumeResumption resume_allocated_with_return
  reached_readback_exact rangeMettaDepth)
open HERawTypedPreparation (CastReads)
open HELiveRawPublicReports (RenamedAnswer RawWordSupported)
open IndexedSpaceQuery (NameExtension)
open RawBindingReconciliation (termSupport)
open RawBindingScopeExit (Frame Schedule renameFrame)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (EvalWork)
open TypeReadSupply (Supply)

theorem call_range_demand_supported (call : Call) : (ReturnDemand.ofCall call call.range).names ⊆ call.support := by
  intro name used
  simp only [ReturnDemand.ofCall,ReturnDemand.names,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,HERawFunctionFrames.SavedParent.names,List.mem_append] at used
  rcases used with input | reduced | range | live | parent
  · exact call.input_supported input
  · exact call.reduced_supported reduced
  · exact call.range_supported range
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ live)))
  · exact call.input_supported parent

protected theorem projected_symbol {cursor : Cursor} {shared : HERawFunctionFrames.SharedScopes}
    {frame kept : Frame} {schedule : Schedule} {subject : String} {projected : Value}
    (exit : cursor.Exits shared frame schedule (.symbol subject) projected kept) : projected = .symbol subject := by
  unfold Cursor.Exits at exit
  split at exit
  · exact exit.1
  · split at exit
    · cases exit with
      | returnToParent _ exposes _ _ =>
        simpa only [RawBindingScopeExit.expose,Value.substitute] using ((RawBindingScopeExit.exposes_iff ..).mp exposes).symm
    · exact exit.elim
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies (projected_symbol)

private theorem result_slot_symbol (binder subject : String) : resultSlot binder (.symbol subject) = .symbol subject := by
  change (match RawBindingReadout.resolve [(binder,.assigned (.symbol subject))] ⟨[],binder⟩ with
    | .value found => found
    | _ => .var binder) = .symbol subject
  have read : RawBindingReadout.Resolves [(binder,.assigned (.symbol subject))] ⟨[],binder⟩ (.value (.symbol subject)) := by
    refine .assigned (request := ⟨[],binder⟩) (value := .symbol subject) (fun _ => .missing) ?_ ?_ ?_
    · exact List.not_mem_nil
    · simp [List.lookup]
    · intro query absent
      change query ∈ [] at absent
      cases absent
  rw [read.exact]

def symbolicReturnArgs (call : Call) (space : GroundedValue) (symbol : String) : Args :=
  ⟨call.reduced,.symbol symbol,.ofAtom call.range,space⟩

protected theorem decode_installed_symbol (call : Call) (space token : GroundedValue) (entry : Supply)
    (visible : List String) (subject : String) :
    let installed := prepareTypedRange space token entry visible call
    let decoded : Resumption := ⟨symbolicReturnArgs call space subject,installed.allocation.names.returned,token⟩
    resumeResumption installed.saved (.symbol subject) = some decoded := by
  simpa only [prepareTypedRange,symbolicReturnArgs,result_slot_symbol] using
    resume_allocated_with_return entry visible call space token (.symbol subject)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies (decode_installed_symbol)

variable {Context Parent World : Type} [DecidableEq Parent]

/-- Neither reply source has to reconstruct the generated receiver or
provide its intermediate run: use the actual completion at the receiver.
The admission tests here distinguish checked symbolic replies from
stopped values, another entry action, or a stack-overflow return. -/
theorem completed_installed_symbol_receiver_related {env : Environment Context World} {policy : Policy} {bounds : Nat}
    {first firstEnd second : Session World Parent} {reports : List Answer}
    (view : Context → World → HEImportedRawTypes.Snapshot) (object : RawReducedTypes.UndefinedObject)
    (external : RetainedTypePayloads.ExternalView) (base otherBase : String) (ground : AtomComparison.GroundEquality)
    (probes : Nat) (limits : HEPullRawCast.Limits) (p : Equiv.Perm String) (live : List String)
    (left right : Site Context Parent) (call : Call) (entry : Supply) (visible : List String) (address : Nat)
    (leftDemand rightDemand : ReturnDemand) (subject : String) (frame : Frame)
    (views : HEImportedRawTypes.RelatedViews (view left.typeContext first.ambient) (view right.typeContext second.ambient))
    (sameSpace : env.services.contextPayload left.typeContext = env.services.contextPayload right.typeContext)
    (parentDepth : first.parentSourceDepth left.parent = second.parentSourceDepth right.parent)
    (scopes : second.sharedScopes = first.sharedScopes.map (List.map p))
    (leftNames : live ⊆ first.names.used) (rightNames : live.map p ⊆ second.names.used)
    (caller : right.visible second = (left.visible first).map (List.map p))
    (outerKnown : (left.visible first).toList.flatten ⊆ live) (callKnown : call.support ⊆ live) :
    let space := env.services.contextPayload left.typeContext
    let installed := prepareTypedRange space env.rangeReturnToken entry visible call
    let receiver := installed.receiver call space address
    let args := symbolicReturnArgs call space subject
    let leftCasts := fun context => CastReads.indexedAt (view context) first.ambient object external base ground probes limits
    let rightCasts := fun depth context => CastReads.indexedAt (view context) second.ambient object external otherBase ground probes
      ⟨limits.orderedDepth,depth⟩
    args.shortcut = none →
    HERawInvocationSyntax.mettaEntryAction policy.reentry args.received.status args.received.erase args.range.erase = .cast →
    HERawStackDepth.atInstruction env.maxStackDepth ((first.parentSourceDepth left.parent).map rangeMettaDepth)
      true args.mettaInstruction = .enter →
    EvalWork (machineInstruction env policy leftCasts bounds) first
      (.ordinary (receiveProduced left leftDemand (.symbol subject) frame receiver)) reports firstEnd →
    ∃ (q : Equiv.Perm String) (outgoing : List String) (required : Nat) (issued otherIssued : Supply),
      NameExtension p live q outgoing ∧ outgoing ⊆ issued.used ∧ outgoing.map q ⊆ otherIssued.used ∧
      firstEnd = {first with names := issued} ∧ RawWordSupported outgoing reports ∧
      ∀ depth, required ≤ depth → ∃ replies, EvalWork (machineInstruction env policy (rightCasts depth) bounds) second
        (.ordinary (receiveProduced right rightDemand (.symbol subject) (renameFrame p frame) (receiver.rename p)))
        replies {second with names := otherIssued} ∧ List.Forall₂ (RenamedAnswer q) reports replies := by
  dsimp only
  let space := env.services.contextPayload left.typeContext
  let installed := prepareTypedRange space env.rangeReturnToken entry visible call
  let cursor := installed.cursor call space address
  let demand := ReturnDemand.ofCall call call.range
  let resumed : Resumption := ⟨symbolicReturnArgs call space subject,installed.allocation.names.returned,env.rangeReturnToken⟩
  intro checked casts guarded ran
  obtain ⟨schedule,projected,kept,next,reached,exited,resume,remaining⟩ :=
    (completed_range_arrival_iff (cursor := cursor) (saved := installed.saved) (address := address)
      (demand := demand) rfl rfl).mp ran
  have projectedIs := projected_symbol exited
  subst projected
  obtain ⟨decoded,layout,readback,_,_⟩ := resume_range_exact.mp resume
  obtain ⟨here,available,decodedAt,_⟩ := reached_readback_exact.mp readback
  have decodedActual : resumeResumption installed.saved (.symbol subject) = some resumed :=
    decode_installed_symbol call space env.rangeReturnToken entry visible subject
  have savedRead : HERawRangeContinuation.reachedReadback installed.saved first.sharedScopes address (.symbol subject) =
      some (resumed,resumed.layout installed.saved.scope here) :=
    reached_readback_exact.mpr ⟨here,available,decodedActual,rfl⟩
  let a := prepareRangeCheck left resumed (resumed.layout installed.saved.scope here) kept first
  have exactNext : resumeRange env left demand installed.saved address (.symbol subject) kept first =
      some (.rangeCheck left demand a.1 kept,a.2) :=
    resume_range_exact.mpr ⟨resumed,_,savedRead,rfl,prepare_checked_range checked⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (resume.symm.trans exactNext))
  have symbolic : resumed.args.received.erase = .symbol subject := by simp [resumed,symbolicReturnArgs,Value.erase]
  obtain ⟨_,q,outgoing,required,issued,otherIssued,growth,leftUsed,rightUsed,same,supported,replay⟩ :=
    completed_generated_symbol_range_related (otherEnv := env) view object external base otherBase ground probes limits p live subject
      left right demand views rfl sameSpace parentDepth scopes leftNames rightNames caller outerKnown
      (fun _ seen => callKnown (call_range_demand_supported call seen)) rfl rfl exited
      here resumed available decodedActual rfl checked symbolic casts guarded remaining
  refine ⟨q,outgoing,required,issued,otherIssued,growth,leftUsed,rightUsed,same,supported,?_⟩
  intro depth enough
  obtain ⟨replies,rerun,agrees⟩ := replay depth enough
  exact ⟨replies,by simpa only [Value.rename_symbol,receiveProduced,TypedRangeFrame.receiver,Receiver.rename,List.map_nil]
    using rerun,agrees⟩

#print axioms call_range_demand_supported
#print axioms completed_installed_symbol_receiver_related

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
