module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveInstalledRangeReturn
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls

/-!
# The installed receiver's no-query cases

One more frame of headroom preserves the delivered held value. Overflow
instead retains the marked instruction as its diagnostic subject. The
unmatched-call sentinel restores the reduced invocation without the
private check allocation, even at a more restrictive limit.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session)
open HELiveRawBodies
open HERawTypedPreparation (CastReads)
open HELiveRawPublicReports (RawWordSupported RenamedAnswer)
open HERawRangeContinuation (ReturnAction Resumption resumeResumption reached_readback_exact)
open IndexedSpaceQuery (NameExtension)
open RawBindingReconciliation (termSupport)
open RawBindingScopeExit (renameFrame)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (EvalWork)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (env casts bounds machine entered start reached saved cursor call demand emitted invocation resumed layout armed rangeWorld overflow stopped stoppedLayout payload range_cursor_is_reached empty_exit)

protected abbrev State := Session Unit Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (State)
protected def caller := (entered none).site
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (caller)
protected def anchor : Option Nat := some 4
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (anchor)
protected def first : State := reached anchor
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (first)
private def here := (armed anchor).1
private def checkState := rangeWorld anchor
protected def pending (value : Value) : Work Bool Nat := .functionValue caller demand cursor value []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (pending)
protected def result (value : Value) : List Answer := [.raw (value,[])]

private theorem publishes (maximum : Nat) (state : State) (readback : List ReturnAction) (value : Value)
    (visible : caller.visible state = some []) (unchanged : readback.all (fun action => action.fixes? value []) = true) :
    EvalWork (machine maximum) state (.ordinary (.rangeReadback caller readback value [])) (HELiveRangeReturnSplitControls.result value) state :=
  completed_range_publication_iff.mpr ⟨(value,[]),[],⟨[],[]⟩,value,[],
    HERawRangeContinuation.readback_of_fixed_word unchanged,visible,empty_exit _ _,rfl,rfl⟩

private theorem resume_checked (maximum : Nat) :
    resumeRange (env maximum) caller demand saved.saved 0 emitted [] first = some (.rangeCheck caller demand here [],checkState) :=
  resume_range_exact.mpr ⟨resumed,layout,by cbv,rfl,prepare_checked_range (by cbv)⟩

private theorem once_checked (maximum : Nat) (value : Value)
    (run : EvalWork (machine maximum) checkState (.ordinary (.rangeCheck caller demand here [])) (HELiveRangeReturnSplitControls.result value) checkState) :
    EvalWork (machine maximum) first (.ordinary (pending emitted)) (HELiveRangeReturnSplitControls.result value) checkState :=
  (completed_range_arrival_iff (saved := saved.saved) (address := 0) rfl rfl).mpr
    ⟨⟨[],[]⟩,emitted,[],_,checkState,range_cursor_is_reached anchor,resume_checked maximum,run⟩

private theorem delivered : EvalWork (machine 10) first (.ordinary (pending emitted)) (HELiveRangeReturnSplitControls.result emitted) checkState := by
  have enters : here.guard 10 = .enter := rfl
  have accepts : HERawInvocationSyntax.mettaEntryAction Policy.ready.reentry here.args.received.status here.args.received.erase
      here.args.range.erase = .deliver := by cbv
  exact once_checked 10 emitted ((completed_checked_delivery_iff enters accepts).mpr
    (publishes 10 checkState here.readback emitted rfl (by cbv)))

private theorem overflows : EvalWork (machine 9) first (.ordinary (pending emitted)) (HELiveRangeReturnSplitControls.result overflow) checkState := by
  have selects : here.afterGuard 9 caller demand [] = some (.rangeReadback caller here.readback overflow []) := by cbv
  exact once_checked 9 overflow ((completed_range_after_guard selects).mpr
    (publishes 9 checkState here.readback overflow rfl (by cbv)))

protected def sentinel : Value := .ofAtom Atom.notReducible
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (sentinel)
private theorem resume_stopped : resumeRange (env 1) caller demand saved.saved 0 sentinel [] first =
    some (.rangeReadback caller stoppedLayout.shortcutWord invocation [],first) :=
  resume_range_exact.mpr ⟨stopped,stoppedLayout,by cbv,rfl,prepare_stopped_range (by cbv)⟩

private theorem returns_original : EvalWork (machine 1) first (.ordinary (pending sentinel)) (HELiveRangeReturnSplitControls.result invocation) first :=
  (completed_range_arrival_iff (saved := saved.saved) (address := 0) rfl rfl).mpr
    ⟨⟨[],[]⟩,sentinel,[],_,first,empty_exit _ _,resume_stopped,
      publishes 1 first stoppedLayout.shortcutWord invocation rfl (by cbv)⟩

private def stopsWith (value : Value) : Resumption := {resumed with args := {resumed.args with received := value}}
private def stoppedWord (value : Value) := ((stopsWith value).layout saved.saved.scope saved.saved.scope).shortcutWord
protected def ordinaryError : Value := .expression .held [.symbol "Error",emitted,.symbol "BadValue"]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (ordinaryError)

private theorem returns_the_stopped_value (value : Value)
    (decodes : resumeResumption saved.saved value = some (stopsWith value))
    (stops : (stopsWith value).args.shortcut = some value)
    (fixed : (stoppedWord value).all (fun action => action.fixes? value []) = true) :
    EvalWork (machine 1) first (.ordinary (pending value)) (HELiveRangeReturnSplitControls.result value) first := by
  apply (completed_range_arrival_iff (saved := saved.saved) (address := 0) rfl rfl).mpr
  refine ⟨⟨[],[]⟩,value,[],.rangeReadback caller (stoppedWord value) value [],first,empty_exit _ _,?_,
    publishes 1 first (stoppedWord value) value rfl fixed⟩
  apply resume_range_exact.mpr
  exact ⟨stopsWith value,_,reached_readback_exact.mpr ⟨saved.saved.scope,rfl,decodes,rfl⟩,rfl,prepare_stopped_range stops⟩

theorem empty_and_error_return_their_own_values_without_a_new_check :
    EvalWork (machine 1) first (.ordinary (pending (.ofAtom Atom.empty))) (HELiveRangeReturnSplitControls.result (.ofAtom Atom.empty)) first ∧
      EvalWork (machine 1) first (.ordinary (pending ordinaryError)) (HELiveRangeReturnSplitControls.result ordinaryError) first :=
  ⟨returns_the_stopped_value _ (by cbv) (by cbv) (by cbv),returns_the_stopped_value _ (by cbv) (by cbv) (by cbv)⟩

private theorem not_reentered {maximum : Nat} {value : Value} {last : State} {answers : List Answer}
    {job : Work Bool Nat} {ready : State}
    (readyAt : resumeRange (env maximum) caller demand saved.saved 0 value [] first = some (job,ready))
    (excludes : ∀ {range}, job = .rangeCheck caller demand range [] → range.withoutQuery .ready maximum) :
    ¬ ReenteredRange (env maximum) .ready casts bounds caller demand cursor saved.saved 0 value [] first last answers := by
  rintro ⟨schedule,projected,kept,range,atCheck,exited,resume,enters,action,_⟩
  have localExit : RawBindingScopeExit.Exits [] saved.saved.scope.contains schedule value projected kept := exited
  obtain ⟨rfl,rfl⟩ := ((RawBindingScopeExit.exits_retaining_all_iff (fun _ absent => by cases absent)).mp localExit).2
  obtain ⟨same,_⟩ := Prod.mk.inj (Option.some.inj (readyAt.symm.trans resume))
  rcases excludes same with overflowed | ⟨_,delivers⟩
  · cases overflowed.symm.trans enters
  · rcases action with cast | interpret
    · cases delivers.symm.trans cast
    · cases delivers.symm.trans interpret

protected def entry : TypedReplyEntry := ⟨call,(start anchor).names,[],0⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (entry)
protected def live : List String := first.names.used
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (live)
protected def mapNames : Equiv.Perm String := Equiv.swap saved.allocation.names.result "other-result"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (mapNames)
protected def second : State :=
  { first with
    names := ⟨live.map mapNames,19⟩
    sharedScopes := first.sharedScopes.map (List.map mapNames) }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (second)
protected def otherReceiver := (entry.receiver (payload true) (env 0).rangeReturnToken).rename mapNames
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (otherReceiver)
protected def otherCasts (context : Bool) : CastReads Unit := {casts context with bounds := ⟨0,0⟩}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (otherCasts)
protected abbrev otherMachine (maximum : Nat) := machineInstruction (Parent := Nat) (env maximum) .ready otherCasts 0
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (otherMachine)

private theorem related (maximum : Nat) : TypedReplyWorlds caller caller () () anchor entry (payload true)
    (env maximum).rangeReturnToken (call.rename mapNames) otherReceiver mapNames live first second := by
  refine ⟨⟨rfl,rfl,rfl,?_,(fun _ h => h),fun _ h => h⟩,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
  · intro _ none
    cases none
  · rw [show first.sharedScopes.flatten = [] from by cbv]
    exact fun _ absent => by cases absent
  · rw [show entry.support (payload true) (env maximum).rangeReturnToken = live from by cbv]

protected def Compared (maximum count : Nat) (value output : Value) : Prop :=
  ∃ (q : Equiv.Perm String) (known : List String) (after : State) (replies : List Answer),
    NameExtension mapNames live q known ∧ RawWordSupported known (HELiveRangeReturnSplitControls.result output) ∧
    after.names.next = second.names.next + count ∧
    EvalWork (otherMachine maximum) second
      (.ordinary (receiveProduced caller demand (value.rename mapNames) (renameFrame mapNames []) otherReceiver)) replies after ∧
    List.Forall₂ (RenamedAnswer q) (HELiveRangeReturnSplitControls.result output) replies
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls (Compared)

private theorem compares {maximum count : Nat} {value output : Value} {after : State}
    (closed : termSupport value = []) (allocated : after.names.next = first.names.next + count)
    (ran : EvalWork (machine maximum) first (.ordinary (pending value)) (HELiveRangeReturnSplitControls.result output) after)
    (notReentered : ¬ ReenteredRange (env maximum) .ready casts bounds caller demand cursor saved.saved 0 value []
      first after (HELiveRangeReturnSplitControls.result output)) : Compared maximum count value output := by
  have input : termSupport value ⊆ live := by rw [closed]; exact fun _ absent => by cases absent
  have split := completed_installed_receiver_return_split (env := env maximum) (otherEnv := env maximum)
      (policy := .ready) (casts := casts) (bounds := bounds) (otherBounds := 0)
      (leftDemand := demand) (rightDemand := demand) (value := value) (frame := [])
      mapNames live rfl rfl (related maximum) input (fun _ absent => by cases absent) ran
  rcases split with ⟨q,known,otherAfter,growth,supported,_,⟨used,_,leftCount,rightCount⟩,replies,run,paired⟩ | continued
  · have equal : used = count := Nat.add_left_cancel (leftCount.symm.trans allocated)
    exact ⟨q,known,otherAfter,replies,growth,supported,equal ▸ rightCount,run otherCasts,paired⟩
  · exact (notReentered continued).elim

theorem delivery_and_overflow_each_replay_one_allocated_check :
    Compared 10 1 emitted emitted ∧ Compared 9 1 emitted overflow := by
  refine ⟨compares (by cbv) rfl delivered ?_,compares (by cbv) rfl overflows ?_⟩
  · apply not_reentered (resume_checked 10)
    intro range same
    cases same
    exact .inr ⟨rfl,by cbv⟩
  · apply not_reentered (resume_checked 9)
    intro range same
    cases same
    exact .inl rfl

theorem the_not_reducible_return_replays_without_allocating_or_reentering :
    Compared 1 0 sentinel invocation := by
  refine compares (by cbv) rfl returns_original ?_
  apply not_reentered resume_stopped
  intro range impossible
  cases impossible

theorem an_unlocated_check_has_no_completed_word {answers : List Answer} {after : State} :
    ¬ EvalWork (machine 9) (rangeWorld none)
      (.ordinary (.rangeCheck caller demand (armed none).1 [])) answers after := by
  intro ran
  obtain ⟨_,step,_⟩ := completed_range_guard_iff.mp ran
  have unavailable : (armed none).1.afterGuard 9 caller demand [] = none := by cbv
  change (armed none).1.afterGuard 9 caller demand [] = _ at step
  rw [unavailable] at step
  cases step

#print axioms an_unlocated_check_has_no_completed_word
#print axioms delivery_and_overflow_each_replay_one_allocated_check
#print axioms the_not_reducible_return_replays_without_allocating_or_reentering
#print axioms empty_and_error_return_their_own_values_without_a_new_check

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplitControls
