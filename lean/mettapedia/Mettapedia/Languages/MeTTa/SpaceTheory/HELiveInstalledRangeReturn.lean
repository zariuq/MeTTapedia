module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeReturnSplit
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgenda

/-!
# A completed installed receiver either publishes or reaches evaluation

The saved template and original scope already belong to the typed call.
They use the names protected at dispatch, not a reconstruction from the
current supply. At return we read the current shared scope at its address.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawTypedPreparation (CastReads)
open HERawRangeContinuation (Args template returnAtom)
open HELiveRawPublicReports (RawWordSupported RenamedAnswer)
open IndexedSpaceQuery (NameExtension)
open RawBindingReconciliation (termSupport frameSupport)
open RawBindingScopeExit (Frame renameFrame)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (EvalWork)
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation (rangeTemplate)

theorem TypedReplyEntry.template_supported (entry : TypedReplyEntry) (space token : GroundedValue) :
    termSupport (prepareTypedRange space token entry.supply entry.visible entry.call).saved.template ⊆ entry.support space token := by
  let names := (prepareTypedRange space token entry.supply entry.visible entry.call).allocation.names
  intro name used
  change name ∈ termSupport (template names entry.call space token) at used
  simp only [template,rangeTemplate,Args.returnNativeInstruction,Args.nativeArguments,returnAtom,termSupport,
    Value.erase,Value.erase_ofAtom,atomVariables,atomListVariables,List.map_cons,List.map_nil,
    List.nil_append,List.append_nil,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at used
  have fromInput (h : name ∈ termSupport entry.call.reduced) :=
    entry.call_supported space token (entry.call.reduced_supported h)
  have fromRange (h : name ∈ atomVariables entry.call.range) :=
    entry.call_supported space token (entry.call.range_supported h)
  change name ∈ names.returned :: names.result :: (entry.visible ++ entry.call.support)
  unfold TypedReplyEntry.support at fromInput fromRange
  simp only [List.mem_cons] at fromInput fromRange ⊢
  tauto

theorem TypedReplyEntry.scope_supported (entry : TypedReplyEntry) (space token : GroundedValue) :
    (prepareTypedRange space token entry.supply entry.visible entry.call).saved.scope ⊆ entry.support space token := by
  intro name used
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (prepared_scope_uses_call_names space token
    entry.supply entry.visible entry.call used))

theorem completed_installed_receiver_return_split {Context Parent World : Type} [DecidableEq Parent]
    {env otherEnv : Environment Context World} {policy : Policy} {casts : Context → CastReads World}
    {bounds otherBounds : Nat} {left right : Site Context Parent} {leftWorld rightWorld : World} {parentDepth : Option Nat}
    {entry : TypedReplyEntry} {otherCall : Call} {otherReceiver : Receiver} {leftDemand rightDemand : ReturnDemand}
    {first firstEnd second : Session World Parent} {reports : List Answer} {value : Value} {frame : Frame}
    (p : Equiv.Perm String) (live : List String) (maximum : otherEnv.maxStackDepth = env.maxStackDepth)
    (space : env.services.contextPayload left.typeContext = otherEnv.services.contextPayload right.typeContext)
    (state : TypedReplyWorlds left right leftWorld rightWorld parentDepth entry (env.services.contextPayload left.typeContext)
      env.rangeReturnToken otherCall otherReceiver p live first second)
    (input : termSupport value ⊆ live) (bindings : frameSupport frame ⊆ live) :
    let payload := env.services.contextPayload left.typeContext
    let prepared := prepareTypedRange payload env.rangeReturnToken entry.supply entry.visible entry.call
    let cursor := prepared.cursor entry.call payload entry.address
    EvalWork (machineInstruction env policy casts bounds) first
      (.ordinary (receiveProduced left leftDemand value frame (entry.receiver payload env.rangeReturnToken))) reports firstEnd →
    (∃ (q : Equiv.Perm String) (reached : List String) (otherLast : Session World Parent),
      NameExtension p live q reached ∧ RawWordSupported reached reports ∧
      TypedReplyWorlds left right leftWorld rightWorld parentDepth entry payload env.rangeReturnToken
        otherCall otherReceiver q reached firstEnd otherLast ∧
      (∃ used : Nat, used ≤ 1 ∧ firstEnd.names.next = first.names.next + used ∧ otherLast.names.next = second.names.next + used) ∧
      ∃ replies, (∀ otherCasts, EvalWork (machineInstruction otherEnv policy otherCasts otherBounds) second
        (.ordinary (receiveProduced right rightDemand (value.rename p) (renameFrame p frame) otherReceiver)) replies otherLast) ∧
      List.Forall₂ (RenamedAnswer q) reports replies) ∨
    ReenteredRange env policy casts bounds left (ReturnDemand.ofCall entry.call entry.call.range) cursor prepared.saved
      entry.address value frame first firstEnd reports := by
  dsimp only
  intro ran
  let payload := env.services.contextPayload left.typeContext
  let prepared := prepareTypedRange payload env.rangeReturnToken entry.supply entry.visible entry.call
  have split := completed_range_return_split (otherEnv := otherEnv) (otherBounds := otherBounds)
      (otherDemand := (ReturnDemand.ofCall entry.call entry.call.range).rename p) (saved := prepared.saved)
      (address := entry.address) (cursor := prepared.cursor entry.call payload entry.address) p live maximum space
      (state.leftDepth.trans state.rightDepth.symm) state.scopes state.worlds.caller state.worlds.callerKnown
      state.worlds.leftNames state.worlds.rightNames state.scopeKnown
      (fun _ known => state.entryKnown (entry.template_supported payload env.rangeReturnToken known))
      (fun _ known => state.entryKnown (entry.scope_supported payload env.rangeReturnToken known)) input bindings rfl rfl ran
  rcases split with ⟨q,reached,issued,otherIssued,growth,leftUsed,rightUsed,final,supported,allocations,replies,run,paired⟩ | reentered
  ·
    rw [final]
    refine .inl ⟨q,reached,{second with names := otherIssued},growth,supported,state.with_names growth leftUsed rightUsed,
      allocations,replies,?_,paired⟩
    intro otherCasts
    simpa only [state.receiverAligned,TypedReplyEntry.receiver,TypedRangeFrame.receiver,Receiver.rename,List.map_nil,receiveProduced]
      using run otherCasts
  · exact .inr reentered

#print axioms TypedReplyEntry.template_supported
#print axioms TypedReplyEntry.scope_supported
#print axioms completed_installed_receiver_return_split

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
