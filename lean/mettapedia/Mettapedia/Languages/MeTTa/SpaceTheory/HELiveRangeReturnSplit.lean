module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeWithoutQuery

/-!
# The reached typed return distinguishes publication from re-entry

Read the saved scope and resume the template that the actual source
run reached. Stops, direct delivery, and stack overflow can replay
without a type service. Other completed branches must exhibit their
actual cast or interpreted continuation, not a purported empty word.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads)
open HERawFunctionFrames (Chain Cursor Finish)
open HERawRangeContinuation (Resumption ReturnLayout ReturnAction rangeInputNames allocateCheck reachedReadback_renamed
  reached_readback_exact resumeResumption layout_renamed shortcut_renamed shortcutWord_renamed
  shortcut_readback_supported resume_names_supported checked_readback_supported)
open HELiveRawPublicReports (RenamedAnswer RawWordSupported)
open IndexedSpaceQuery (NameExtension)
open RawBindingReconciliation (termSupport frameSupport)
open RawBindingScopeExit (Frame Schedule renameFrame)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (EvalWork)
open TypeReadSupply (Supply)

variable {Context Parent World : Type} [DecidableEq Parent]

theorem completed_check_kind {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {left : Site Context Parent} {demand : ReturnDemand}
    {range : PendingRange} {frame : Frame} {first firstEnd : Session World Parent} {reports : List Answer}
    (ran : EvalWork (machineInstruction env policy casts bounds) first
      (.ordinary (.rangeCheck left demand range frame)) reports firstEnd) :
    let action := HERawInvocationSyntax.mettaEntryAction policy.reentry range.args.received.status
      range.args.received.erase range.args.range.erase
    range.withoutQuery policy env.maxStackDepth ∨
      range.guard env.maxStackDepth = .enter ∧ (action = .cast ∨ action = .interpret) ∧
      EvalWork (machineInstruction env policy casts bounds) first (.ordinary (range.enter left demand frame)) reports firstEnd := by
  dsimp only
  cases guard : range.guard env.maxStackDepth with
  | enter =>
    cases choice : HERawInvocationSyntax.mettaEntryAction policy.reentry range.args.received.status
        range.args.received.erase range.args.range.erase with
    | deliver => exact .inl (.inr ⟨guard,choice⟩)
    | cast | interpret =>
      have selected : range.afterGuard env.maxStackDepth left demand frame = some (range.enter left demand frame) := by
        simp only [PendingRange.afterGuard,guard]
      exact .inr ⟨rfl,by simp,(completed_range_after_guard selected).mp ran⟩
  | overflow => exact .inl (.inl guard)
  | emptyHeadAbort | unlocated =>
    obtain ⟨_,selected,_⟩ := completed_range_guard_iff.mp ran
    rw [PendingRange.afterGuard,guard] at selected
    cases selected

/-- A remaining proof obligation is tied to the exact pending work in
the observed run. In particular it cannot be witnessed by a stopped
result, an overflow, or a guard that never reached its instruction. -/
def ReenteredRange (env : Environment Context World) (policy : Policy) (casts : Context → CastReads World)
    (bounds : Nat) (site : Site Context Parent) (demand : ReturnDemand) (cursor : Cursor) (saved : Chain) (address : Nat)
    (value : Value) (frame : Frame) (first firstEnd : Session World Parent) (reports : List Answer) : Prop :=
  ∃ (schedule : Schedule) (projected : Value) (kept : Frame) (range : PendingRange) (ready : Session World Parent),
    cursor.Exits first.sharedScopes frame schedule value projected kept ∧
    resumeRange env site demand saved address projected kept first = some (.rangeCheck site demand range kept,ready) ∧
    range.guard env.maxStackDepth = .enter ∧
    (let action := HERawInvocationSyntax.mettaEntryAction policy.reentry range.args.received.status
        range.args.received.erase range.args.range.erase
     action = .cast ∨ action = .interpret) ∧
    EvalWork (machineInstruction env policy casts bounds) ready (.ordinary (range.enter site demand kept)) reports firstEnd

/-- Invert a completed generated return at its actual shared address.
The non-query paths preserve the entire raw report and cost exactly
zero or one private check allocation on both sides. A branch needing
evaluation instead supplies the continuation of that very run. -/
theorem completed_range_return_split
    {env otherEnv : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds otherBounds : Nat} {left right : Site Context Parent} {demand otherDemand : ReturnDemand}
    {cursor : Cursor} {saved : Chain} {address : Nat} {value : Value} {frame : Frame}
    {first firstEnd second : Session World Parent} {reports : List Answer}
    (p : Equiv.Perm String) (live : List String)
    (maximum : otherEnv.maxStackDepth = env.maxStackDepth)
    (space : env.services.contextPayload left.typeContext = otherEnv.services.contextPayload right.typeContext)
    (depth : first.parentSourceDepth left.parent = second.parentSourceDepth right.parent)
    (scopes : second.sharedScopes = first.sharedScopes.map (List.map p))
    (caller : right.visible second = (left.visible first).map (List.map p))
    (callerKnown : (left.visible first).toList.flatten ⊆ live)
    (leftNames : live ⊆ first.names.used) (rightNames : live.map p ⊆ second.names.used)
    (knownScopes : first.sharedScopes.flatten ⊆ live)
    (template : termSupport saved.template ⊆ live) (savedScope : saved.scope ⊆ live)
    (input : termSupport value ⊆ live) (bindings : frameSupport frame ⊆ live)
    (generated : cursor.finish = .rangeResult saved address) (empty : cursor.chains = [])
    (ran : EvalWork (machineInstruction env policy casts bounds) first
      (.ordinary (.functionValue left demand cursor value frame)) reports firstEnd) :
    (∃ (q : Equiv.Perm String) (reached : List String) (issued otherIssued : Supply),
      NameExtension p live q reached ∧ reached ⊆ issued.used ∧ reached.map q ⊆ otherIssued.used ∧
      firstEnd = {first with names := issued} ∧ RawWordSupported reached reports ∧
      (∃ used : Nat, used ≤ 1 ∧ issued.next = first.names.next + used ∧ otherIssued.next = second.names.next + used) ∧
      ∃ replies, (∀ otherCasts, EvalWork (machineInstruction otherEnv policy otherCasts otherBounds) second
        (.ordinary (.functionValue right otherDemand (cursor.rename p) (value.rename p) (renameFrame p frame)))
        replies {second with names := otherIssued}) ∧ List.Forall₂ (RenamedAnswer q) reports replies) ∨
    ReenteredRange env policy casts bounds left demand cursor saved address value frame first firstEnd reports := by
  obtain ⟨schedule,projected,kept,next,started,exited,resume,continued⟩ :=
    (completed_range_arrival_iff generated empty).mp ran
  obtain ⟨resumed,_,reachedRead,named,opened⟩ := resume_range_exact.mp resume
  obtain ⟨here,available,decoded,rfl⟩ := reached_readback_exact.mp reachedRead
  let layout := resumed.layout saved.scope here
  let otherLayout := (resumed.rename p).layout (saved.scope.map p) (here.map p)
  have onLayout : otherLayout = layout.rename p := layout_renamed p resumed saved.scope here
  have keptNames := exited.support bindings input
  have decodedNames := resume_names_supported decoded keptNames.1 template
  have argNames : resumed.args.scope ⊆ live := fun _ h => decodedNames (List.mem_cons_of_mem _ h)
  have hereKnown : here ⊆ live := fun _ h => knownScopes (List.mem_flatten.mpr ⟨here,List.mem_of_getElem? available,h⟩)
  have incoming : rangeInputNames resumed saved.scope here kept ⊆ live := by
    intro name used
    simp only [rangeInputNames,List.mem_cons,List.mem_append] at used
    rcases used with returned | field | saved | reached | framed
    · exact decodedNames (List.mem_cons.mpr (.inl returned))
    · exact argNames field
    · exact savedScope saved
    · exact hereKnown reached
    · exact keptNames.2 framed
  have movedRead : HERawRangeContinuation.reachedReadback (saved.rename p) second.sharedScopes address (projected.rename p) =
      some (resumed.rename p,otherLayout) := by
    rw [scopes,reachedReadback_renamed,reachedRead,Option.map_some, onLayout]
  have availableRight : (resumed.rename p).args.space = otherEnv.services.contextPayload right.typeContext := named.trans space
  have finishRight : (cursor.rename p).finish = .rangeResult (saved.rename p) address := by
    simp only [Cursor.rename,generated,Finish.rename]
  have emptyRight : (cursor.rename p).chains = [] := by simp only [Cursor.rename,empty,List.map_nil]
  have exitRight := exited.renamed p
  rw [← scopes] at exitRight
  have startsRight {job : Work Context Parent} {b last : Session World Parent} {answers : List Answer}
      {otherCasts : Context → CastReads World}
      (prepared : prepareRange right otherDemand (resumed.rename p) otherLayout (renameFrame p kept) second = (job,b))
      (run : EvalWork (machineInstruction otherEnv policy otherCasts otherBounds) b (.ordinary job) answers last) :
      EvalWork (machineInstruction otherEnv policy otherCasts otherBounds) second
        (.ordinary (.functionValue right otherDemand (cursor.rename p) (value.rename p) (renameFrame p frame))) answers last :=
    (completed_range_arrival_iff finishRight emptyRight).mpr
      ⟨schedule.rename p,projected.rename p,renameFrame p kept,job,b,exitRight,
        resume_range_exact.mpr ⟨resumed.rename p,otherLayout,movedRead,availableRight,prepared⟩,run⟩
  cases shortcut : resumed.args.shortcut with
  | some result =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((prepare_stopped_range shortcut).symm.trans opened)
    obtain ⟨same,known,replies,returned,related⟩ := completed_readback_with_support
      (otherEnv := otherEnv) (otherBounds := otherBounds)
      (source := (result,kept)) p live caller
      (fun _ h => incoming (shortcut_readback_supported resumed saved.scope here kept h))
      (fun _ h => argNames (resumed.args.shortcut_supported shortcut h)) keptNames.2 continued
    have movedStop : (resumed.rename p).args.shortcut = some (result.rename p) := by
      simp only [Resumption.rename,shortcut_renamed,shortcut,Option.map_some]
    have prepared : prepareRange right otherDemand (resumed.rename p) otherLayout (renameFrame p kept) second =
        (Work.rangeReadback right (layout.shortcutWord.map (ReturnAction.rename p)) (result.rename p) (renameFrame p kept),second) := by
      rw [prepare_stopped_range movedStop,onLayout,shortcutWord_renamed]
    exact .inl ⟨p,live,first.names,second.names,.refl _ _,leftNames,rightNames,same.trans rfl,known,
      ⟨0,by decide,by simp,by simp⟩,replies,fun otherCasts => startsRight prepared (returned otherCasts),related⟩
  | none =>
    let a := prepareRangeCheck left resumed layout kept first
    let b := prepareRangeCheck right (resumed.rename p) otherLayout (renameFrame p kept) second
    have preparedCheck := prepare_checked_range (site := left) (demand := demand) (before := first)
      (layout := layout) (frame := kept) shortcut
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (preparedCheck.symm.trans opened)
    rcases completed_check_kind continued with direct | ⟨entered,action,runs⟩
    · obtain ⟨q,registered,armed,frameAgrees,leftUsed,rightUsed⟩ :=
        prepareRangeCheck_related p live first second leftNames rightNames left right depth resumed saved.scope here kept
      have growth := (NameExtension.expose p live (rangeInputNames resumed saved.scope here kept)).trans registered
      have nextCaller : right.visible b.2 = (left.visible a.2).map (List.map q) :=
        caller.trans (visible_word_renaming_agrees (left.visible first) callerKnown
          (fun name member => (growth.agrees name member).symm))
      have wordKnown : a.1.readback.flatMap ReturnAction.names ⊆
          (allocateCheck first.names layout kept).binder :: (live ++ rangeInputNames resumed saved.scope here kept) := by
        intro name member
        have supported := (checked_readback_supported resumed saved.scope here kept (allocateCheck first.names layout kept).binder)
          (List.mem_append_right _ member)
        exact (List.mem_cons.mp supported).elim (fun h => List.mem_cons.mpr (.inl h))
          (fun h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
      obtain ⟨same,known,replies,returned,related⟩ := completed_check_without_query_related
        (otherEnv := otherEnv) (otherBounds := otherBounds)
        (otherDemand := otherDemand) q _ maximum nextCaller wordKnown
        (fun _ h => growth.keeps (argNames h)) (fun _ h => growth.keeps (keptNames.2 h)) direct continued
      have checked : (resumed.rename p).args.shortcut = none := by
        simp only [Resumption.rename,shortcut_renamed,shortcut,Option.map_none]
      have prepared : prepareRange right otherDemand (resumed.rename p) otherLayout (renameFrame p kept) second =
          (.rangeCheck right otherDemand (a.1.rename q) (renameFrame q kept),b.2) := by
        rw [prepare_checked_range checked]
        change (Work.rangeCheck right otherDemand b.1 (renameFrame p kept),b.2) = _
        rw [armed,frameAgrees]
      exact .inl ⟨q,_,a.2.names,b.2.names,growth,leftUsed,rightUsed,same.trans rfl,known,
        ⟨1,by decide,rfl,rfl⟩,replies,fun otherCasts => startsRight prepared (returned otherCasts),related⟩
    · exact .inr ⟨schedule,projected,kept,a.1,a.2,exited,resume,entered,action,runs⟩

#print axioms completed_check_kind
#print axioms completed_range_return_split

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
