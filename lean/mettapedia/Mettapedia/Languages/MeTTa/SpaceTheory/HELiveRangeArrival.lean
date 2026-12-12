module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeResumeRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawCursorRenaming

/-!
# A range child arrives through its live scope

Arrival projects the returned value and bindings before filling the
saved range template. The same address serves both operations.
An unavailable handler is not a completed return with no answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads)
open HERawFunctionFrames (Chain Cursor Finish)
open HERawRangeContinuation (Resumption ReturnAction rangeInputNames)
open RawBindingScopeExit (Frame Schedule renameFrame)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open IndexedSpaceQuery (NameExtension)
open ScheduledAlternatives (Offer SourceStep EvalWork EvalAgenda)

def ReturnDemand.rename (p : Equiv.Perm String) (demand : ReturnDemand) : ReturnDemand :=
  ⟨renameTypeVars p demand.caller,demand.reduced.rename p,renameTypeVars p demand.expected,
    demand.live.map (renameTypeVars p),demand.savedParent.map (HERawFunctionFrames.SavedParent.rename p)⟩

/-- Entering a check changes the inner demand to the decoded range,
while the saved destination still names the outer site. -/
theorem PendingRange.enter_renamed {Context Parent : Type} (p : Equiv.Perm String)
    (range : PendingRange) (site : Site Context Parent) (demand : ReturnDemand) (frame : Frame) :
    (range.rename p).enter site (demand.rename p) (renameFrame p frame) =
      .entry (site.withSavedScope (range.scope.map p))
        (ReturnDemand.rename p {demand with
          caller := range.args.invocation.erase
          reduced := range.args.invocation
          expected := range.args.range.erase})
        (range.args.received.rename p) (renameFrame p frame)
        (.range site (range.readback.map (ReturnAction.rename p))) .primitiveMetta := by
  simp only [PendingRange.enter, PendingRange.rename, ReturnDemand.rename, HERawRangeContinuation.Args.rename,
    Value.rename_erase]

variable {Context Parent World : Type} [DecidableEq Parent]

theorem range_child_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : Cursor} {saved : Chain} {address : Nat} {before reached : Session World Parent}
    {value : Value} {frame : Frame} {offers : List (Offer (Work Context Parent) Answer)}
    (generated : cursor.finish = .rangeResult saved address) (empty : cursor.chains = []) :
    Instruction env policy casts bounds (.functionChild site demand cursor value frame) before offers reached ↔
      ∃ next, resumeRange env site demand saved address value frame before = some (next,reached) ∧ offers = [.pending next] := by
  constructor
  · intro step
    cases step with
    | chainNext pending _ => rw [empty] at pending; cases pending
    | frameDone direct _ _ => rw [generated] at direct; cases direct
    | rangeDone shape _ ready =>
      obtain ⟨rfl,rfl⟩ := Finish.rangeResult.inj (generated.symm.trans shape)
      exact ⟨_,ready,rfl⟩
    | functionAgain function _ _ _ => rw [generated] at function; cases function
    | operandDone operand _ => rw [generated] at operand; cases operand
  · rintro ⟨next,ready,rfl⟩
    exact .rangeDone generated empty ready

theorem completed_range_arrival_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : Cursor} {saved : Chain} {address : Nat} {before after : Session World Parent}
    {value : Value} {frame : Frame} {reports : List Answer}
    (generated : cursor.finish = .rangeResult saved address) (empty : cursor.chains = []) :
    EvalWork (machineInstruction env policy casts bounds) before
      (.ordinary (.functionValue site demand cursor value frame)) reports after ↔
      ∃ schedule projected kept next reached,
        cursor.Exits before.sharedScopes frame schedule value projected kept ∧
        resumeRange env site demand saved address projected kept before = some (next,reached) ∧
        EvalWork (machineInstruction env policy casts bounds) reached (.ordinary next) reports after := by
  constructor
  · intro ran
    cases ran with
    | fire starts pending =>
      cases starts with
      | enter impossible => cases impossible
      | ordinary step =>
        cases step with
        | functionValue exited =>
          cases EvalAgenda.singleton_iff.mp pending with
          | fire enters children =>
            cases enters with
            | enter impossible => cases impossible
            | ordinary arrived =>
              obtain ⟨next,ready,rfl⟩ := (range_child_step_iff generated empty).mp arrived
              exact ⟨_,_,_,next,_,exited,ready,EvalAgenda.singleton_iff.mp children⟩
  · rintro ⟨schedule,projected,kept,next,reached,exited,ready,remaining⟩
    have child : EvalWork (machineInstruction env policy casts bounds) before
        (.ordinary (.functionChild site demand cursor projected kept)) reports after :=
      EvalWork.fire (instruction := machineInstruction env policy casts bounds)
        (ExpressionCollection.Instruction.ordinary (Instruction.rangeDone generated empty ready))
        (EvalAgenda.singleton_iff.mpr remaining)
    exact EvalWork.fire (instruction := machineInstruction env policy casts bounds)
      (ExpressionCollection.Instruction.ordinary (Instruction.functionValue exited)) (EvalAgenda.singleton_iff.mpr child)

/-- Transport the two actual agenda steps at arrival. The waiting
alternatives and published prefix are not part of this firing. A
missing decoded handoff does not license a finished answer. -/
theorem range_arrival_related {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {cursor : Cursor} {saved : Chain} {address : Nat}
    {value projected : Value} {frame kept : Frame} {schedule : Schedule}
    (p : Equiv.Perm String) (live : List String) (first second : Session World Parent)
    (leftNames : live ⊆ first.names.used) (rightNames : live.map p ⊆ second.names.used)
    (scopes : second.sharedScopes = first.sharedScopes.map (List.map p))
    (leftSite rightSite : Site Context Parent) (firstDemand secondDemand : ReturnDemand)
    (space : env.services.contextPayload leftSite.typeContext = env.services.contextPayload rightSite.typeContext)
    (depth : first.parentSourceDepth leftSite.parent = second.parentSourceDepth rightSite.parent)
    (generated : cursor.finish = .rangeResult saved address) (empty : cursor.chains = [])
    (exited : cursor.Exits first.sharedScopes frame schedule value projected kept)
    (leftWaiting rightWaiting : List (ExpressionCollection.Job (Work Context Parent) Atom Answer))
    (leftReports rightReports : List Answer) :
    let left := resumeRange env leftSite firstDemand saved address projected kept first
    let right := resumeRange env rightSite secondDemand (saved.rename p) address (projected.rename p)
      (renameFrame p kept) second
    (left = none ∧ right = none) ∨
      ∃ (resumed : Resumption) (reached : List String) (next : Equiv.Perm String) (names : List String)
        (a b : Work Context Parent × Session World Parent),
        first.sharedScopes[address]? = some reached ∧
        left = some a ∧ right = some b ∧
        NameExtension p (live ++ rangeInputNames resumed saved.scope reached kept) next names ∧
        RelatedRangeWork next leftSite rightSite firstDemand secondDemand a.1 b.1 ∧
        (resumed.args.shortcut = none → names ⊆ a.2.names.used ∧ names.map next ⊆ b.2.names.used) ∧
        Relation.ReflTransGen (SourceStep (machineInstruction env policy casts bounds))
          ⟨first,leftWaiting ++ [.ordinary (.functionValue leftSite firstDemand cursor value frame)],leftReports⟩
          ⟨a.2,leftWaiting ++ [.ordinary a.1],leftReports⟩ ∧
        Relation.ReflTransGen (SourceStep (machineInstruction env policy casts bounds))
          ⟨second,rightWaiting ++ [.ordinary (.functionValue rightSite secondDemand (cursor.rename p)
            (value.rename p) (renameFrame p frame))],rightReports⟩
          ⟨b.2,rightWaiting ++ [.ordinary b.1],rightReports⟩ := by
  dsimp only
  have moved := exited.renamed p
  rw [← scopes] at moved
  have movedFinish : (cursor.rename p).finish = .rangeResult (saved.rename p) address := by
    simp only [Cursor.rename, generated, Finish.rename]
  have movedEmpty : (cursor.rename p).chains = [] := by simp only [Cursor.rename, empty, List.map_nil]
  rcases resumeRange_related p live env first second leftNames rightNames scopes leftSite rightSite firstDemand secondDemand
    space depth saved address projected kept with unavailable | ⟨resumed,reached,next,names,a,b,here,_,atLeft,atRight,growth,
      related,protectedNames⟩
  · exact .inl unavailable
  · exact .inr ⟨resumed,reached,next,names,a,b,here,atLeft,atRight,growth,related,protectedNames,
      range_receives_at_suffix leftWaiting leftReports generated empty exited atLeft,
      range_receives_at_suffix rightWaiting rightReports movedFinish movedEmpty moved atRight⟩

#print axioms PendingRange.enter_renamed
#print axioms range_child_step_iff
#print axioms completed_range_arrival_iff
#print axioms range_arrival_related

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
