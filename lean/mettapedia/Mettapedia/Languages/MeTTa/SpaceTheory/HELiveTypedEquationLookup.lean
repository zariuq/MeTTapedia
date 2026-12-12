module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEntryCoordinates
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationDispatchRenaming

/-!
# A typed equation lookup keeps its generated receiver

The entered invocation allocates its receiver before the ordinary
equation query. The query can then extend the name map again. Its
ordered results, including the distinction between an unfinished
lookup and a completed empty lookup, use the same reached map as
the waiting receiver and the earlier shared scopes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open HELiveRawReturns (Session Site)
open HERawEquationEntry (Call)
open HERawRangeContinuation (Names enclosingNames evalOperand evalOperand_renamed enclosingNames_renamed chain_renamed names_map_agrees)
open HERawFunctionFrames (Chain Cursor Finish shared)
open IndexedSpaceQuery (NameExtension ProfileRenamingOn RelatedQueryWord)
open OrderedSpaceReads (ReaderRenamingOn)
open HERawSpaceQuery (dispatchFrom dispatchFrom_related dispatchCoordinates)
open Spec.Eval.Entry (Value)
open RawBindingReconciliation (termSupport)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)

/-- Later freshening is irrelevant to a generated receiver as long as
its two allocated names and its reached input support keep their images. -/
theorem prepared_receiver_agrees (space token : GroundedValue) (before : Supply) (visible : List String) (call : Call)
    (address : Nat) (p q : Equiv.Perm String) :
    let a := prepareTypedRange space token before visible call
    (∀ name ∈ a.allocation.names.returned :: a.allocation.names.result :: (visible ++ call.support), p name = q name) →
    (a.receiver call space address).rename p = (a.receiver call space address).rename q := by
  dsimp only
  intro same
  let a := prepareTypedRange space token before visible call
  let allocated := a.allocation.names
  let image := fun (rename : Equiv.Perm String) => (⟨rename allocated.result,rename allocated.returned⟩ : Names)
  let outside := enclosingNames visible call space
  have onCall : call.rename p = call.rename q :=
    call.rename_agrees (fun _ member => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ member))) same
  have onVisible : visible.map p = visible.map q :=
    names_map_agrees (fun _ member => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ member))) same
  have onOutside : outside.map p = outside.map q := by
    rw [← enclosingNames_renamed p visible call space, ← enclosingNames_renamed q visible call space,onVisible,onCall]
  have onPrivate : image p = image q := by
    dsimp only [image]
    rw [same allocated.result (List.mem_cons_of_mem _ List.mem_cons_self),same allocated.returned List.mem_cons_self]
  have onSaved : a.saved.rename p = a.saved.rename q := by
    change (HERawRangeContinuation.chain allocated call space token outside).rename p =
      (HERawRangeContinuation.chain allocated call space token outside).rename q
    rw [← chain_renamed p allocated (image p) outside call space token rfl rfl,
      ← chain_renamed q allocated (image q) outside call space token rfl rfl,onPrivate,onOutside,onCall]
  have onScope : a.saved.scope.map p = a.saved.scope.map q :=
    congrArg Chain.scope onSaved
  change (a.receiver call space address).rename p = (a.receiver call space address).rename q
  simp only [TypedRangeFrame.receiver,TypedRangeFrame.cursor,Receiver.rename,Cursor.rename,Finish.rename,List.map_nil]
  rw [onSaved,onScope,← evalOperand_renamed p,← evalOperand_renamed q,
    ← ReturnDemand.ofCall_renamed p,← ReturnDemand.ofCall_renamed q,onCall]

theorem paired_typed_equation_lookup {Context Parent World : Type} (env : Environment Context World)
    (site otherSite : Site Context Parent) (label otherLabel : Context) (first second : Session World Parent)
    (p : Equiv.Perm String) (live visible : List String) (call : Call) (bounds : Nat)
    (space : env.services.contextPayload label = env.services.contextPayload otherLabel)
    (leftNames : live ⊆ first.names.used) (rightNames : live.map p ⊆ second.names.used)
    (scopes : second.sharedScopes = first.sharedScopes.map (List.map p)) (known : first.sharedScopes.flatten ⊆ live)
    (profiles : ProfileRenamingOn p live (env.bindingProfile first label) (env.bindingProfile second otherLabel))
    (readers : ReaderRenamingOn p live (env.bindingProfile first label) (env.bindingProfile second otherLabel) bounds
      (env.equations first.ambient label) (env.equations second.ambient otherLabel)) :
    let a := enterTypedEvalc env site label first visible call
    let b := enterTypedEvalc env otherSite otherLabel second (visible.map p) (call.rename p)
    ∃ (next : Equiv.Perm String) (reached : List String),
      NameExtension p (live ++ (visible ++ call.support)) next reached ∧ b.receiver = a.receiver.rename next ∧
      b.state.sharedScopes = a.state.sharedScopes.map (List.map next) ∧
      (TypedReplyEntry.atInvocation first visible call).support (env.services.contextPayload label) env.rangeReturnToken ⊆ reached ∧
      a.state.sharedScopes.flatten ⊆ reached ∧
      RelatedQueryWord dispatchCoordinates next reached
        (env.readEquation a.state a.lookup bounds call) (env.readEquation b.state b.lookup bounds (call.rename p)) := by
  dsimp only
  let a := enterTypedEvalc env site label first visible call
  let b := enterTypedEvalc env otherSite otherLabel second (visible.map p) (call.rename p)
  let saved := prepareTypedRange (env.services.contextPayload label) env.rangeReturnToken first.names visible call
  let carried := live ++ (visible ++ call.support)
  let held := saved.allocation.names.returned :: saved.allocation.names.result :: carried
  obtain ⟨mid,registered,paired,shared,leftUsed,rightUsed⟩ :=
    enterTypedEvalc_related env site otherSite label otherLabel first second p live visible call space leftNames rightNames scopes known
  have keepsLive : NameExtension p live mid held := (NameExtension.expose p live (visible ++ call.support)).trans registered
  have nextProfiles : ProfileRenamingOn mid held (env.bindingProfile first label) (env.bindingProfile second otherLabel) :=
    fun next agrees => profiles next (fun name member => (agrees name (keepsLive.keeps member)).trans (keepsLive.agrees name member))
  have nextReaders : ReaderRenamingOn mid held (env.bindingProfile first label) (env.bindingProfile second otherLabel) bounds
      (env.equations first.ambient label) (env.equations second.ambient otherLabel) :=
    fun next reached growth => readers next reached (keepsLive.trans growth)
  obtain ⟨next,reached,queried,word⟩ :=
    dispatchFrom_related nextProfiles nextReaders call a.state.names b.state.names leftUsed rightUsed
  have growth : NameExtension mid held next reached := (NameExtension.expose mid held call.support).trans queried
  have onCall : call.rename mid = call.rename p :=
    call.rename_agrees (fun _ seen => List.mem_append_right _ (List.mem_append_right _ seen)) registered.agrees
  rw [onCall] at word
  have protectedNames := typed_invocation_protected env site label first call live visible known
  refine ⟨next,reached,registered.trans growth,?_,?_,(fun _ name => growth.keeps (protectedNames.1 name)),
    (fun _ name => growth.keeps (protectedNames.2 name)),word⟩
  · refine paired.trans (prepared_receiver_agrees (env.services.contextPayload label) env.rangeReturnToken first.names visible call
      first.sharedScopes.length mid next ?_)
    intro name seen
    apply (growth.agrees name _).symm
    change name ∈ saved.allocation.names.returned :: saved.allocation.names.result :: (visible ++ call.support) at seen
    change name ∈ saved.allocation.names.returned :: saved.allocation.names.result :: (live ++ (visible ++ call.support))
    simp only [List.mem_cons,List.mem_append] at seen ⊢
    tauto
  · refine shared.trans ?_
    apply List.map_congr_left
    intro scope seen
    apply names_map_agrees (live := held) _ (fun name member => (growth.agrees name member).symm)
    intro name member
    change scope ∈ first.sharedScopes ++ [saved.saved.scope] at seen
    rcases List.mem_append.mp seen with old | new
    · have kept := known (List.mem_flatten.mpr ⟨scope,old,member⟩)
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ kept))
    · obtain rfl := List.mem_singleton.mp new
      have kept := prepared_scope_uses_call_names (env.services.contextPayload label) env.rangeReturnToken first.names visible call member
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ kept))

#print axioms prepared_scope_uses_call_names
#print axioms prepared_receiver_agrees
#print axioms paired_typed_equation_lookup

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
