module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeInstalledScope
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawCallNameSupport
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeAllocationRenaming

/-!
# Names and scopes of an entered typed invocation

Equation and emitted grounded replies use the same generated `evalc`
receiver. Pair both private names at that allocation, before selecting
either producer. The new shared address and all earlier waiting scopes
are preserved by the same map.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Spec.Eval.Entry (Value)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open RawBindingReconciliation (termSupport termSupport_renamed)
open RawBindingNarrowing (payloadNames)
open HERawEquationEntry (Call)
open HERawFunctionFrames (Chain shared_renamed)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (variables_rename)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeFreshReadEquivalence (atom_rename_presentation)

theorem protected_names_include_call (outside : List String) (call : Call) :
    outside ++ call.support ⊆ protectedNames outside call := by
  intro name member
  rw [protectedNames,mem_protectRepresentatives]
  have inTypes (atom : Atom) (listed : atom ∈ call.reduced.erase :: call.range :: call.live)
      (occurs : name ∈ atomVariables atom) :
      name ∈ atomListVariables (call.reduced.erase :: call.range :: call.live) := by
    rw [atomListVariables_eq_flatMap]
    exact List.mem_flatMap.mpr ⟨atom,listed,occurs⟩
  simp only [Call.support,List.mem_append] at member ⊢
  rcases member with outer | scope | input | range | demand | frame
  · tauto
  · tauto
  · have found := inTypes call.reduced.erase List.mem_cons_self input
    tauto
  · have found := inTypes call.range (List.mem_cons_of_mem _ List.mem_cons_self) range
    tauto
  · obtain ⟨atom,listed,occurs⟩ := List.mem_flatMap.mp demand
    have found := inTypes atom (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ listed)) occurs
    tauto
  · obtain ⟨group,present,mentioned⟩ := List.mem_flatMap.mp frame
    rcases List.mem_append.mp mentioned with bound | representativeOrPayload
    · have kept : name ∈ RawBindingScopeExit.names call.frame := List.mem_flatMap.mpr ⟨group,present,bound⟩
      tauto
    · rcases List.mem_cons.mp representativeOrPayload with representative | payload
      · exact .inr (List.mem_map.mpr ⟨group,present,representative.symm⟩)
      · have kept : name ∈ group.payload.toList.flatMap (fun value => atomVariables value.erase) := by
          cases stored : group.payload with
          | none => simp [payloadNames,stored] at payload
          | some value => simpa [payloadNames,stored,termSupport] using payload
        have found : name ∈ call.frame.flatMap (fun group => group.payload.toList.flatMap
            (fun value => atomVariables value.erase)) := List.mem_flatMap.mpr ⟨group,present,kept⟩
        tauto

theorem evalOperand_renamed (p : Equiv.Perm String) (call : Call) (space : GroundedValue) :
    evalOperand (call.rename p) space = (evalOperand call space).rename p := by
  simp only [evalOperand,Call.rename,Value.rename_expression,List.map_cons,List.map_nil,Value.rename_symbol,Value.rename_grounded]

theorem enclosingNames_renamed (p : Equiv.Perm String) (outside : List String) (call : Call) (space : GroundedValue) :
    enclosingNames (outside.map p) (call.rename p) space = (enclosingNames outside call space).map p := by
  have shape (names : List String) (c : Call) :
      enclosingNames names c space = names ++ c.scope ++ (termSupport c.reduced ++ atomVariables c.range) := by
    simp [enclosingNames,termSupport,Value.erase,Value.erase_ofAtom,atomVariables,atomListVariables]
  have range : atomVariables (renameTypeVars p call.range) = (atomVariables call.range).map p := by
    rw [← atom_rename_presentation,variables_rename]
  simp only [shape,Call.rename,termSupport_renamed,range,List.map_append]

theorem chain_renamed (p : Equiv.Perm String) (first second : Names) (outside : List String) (call : Call)
    (space token : GroundedValue) (result : p first.result = second.result) (returned : p first.returned = second.returned) :
    chain second (call.rename p) space token (outside.map p) = (chain first call space token outside).rename p := by
  simp only [chain,Chain.rename,template_renamed p first second call space token result returned,evalOperand_renamed,
    shared_renamed,List.map_append,result]

#print axioms protected_names_include_call
#print axioms chain_renamed

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawRangeContinuation

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open HERawEquationEntry (Call)
open HERawRangeContinuation (allocate_related protectedNames protected_names_include_call enclosingNames_renamed evalOperand_renamed
  names_map_agrees chain_renamed enclosingNames evalOperand)
open HERawFunctionFrames (Chain Cursor Finish shared)
open HELiveRawReturns (Session Site)
open RawBindingReconciliation (termSupport)
open RawBindingScopeExit (renameFrame)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Eval.Entry (Value)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open IndexedSpaceQuery (NameExtension)

/-- The data used to install the receiver, rather than the supply or
scope reached when an arbitrary one of its replies is popped. -/
structure TypedReplyEntry where
  call : Call
  supply : Supply
  visible : List String
  address : Nat

def TypedReplyEntry.atInvocation {World Parent : Type} (before : Session World Parent)
    (visible : List String) (call : Call) : TypedReplyEntry :=
  ⟨call,before.names,visible,before.sharedScopes.length⟩

def TypedReplyEntry.receiver (entry : TypedReplyEntry) (space token : GroundedValue) : Receiver :=
  (prepareTypedRange space token entry.supply entry.visible entry.call).receiver entry.call space entry.address

def TypedReplyEntry.support (entry : TypedReplyEntry) (space token : GroundedValue) : List String :=
  let names := (prepareTypedRange space token entry.supply entry.visible entry.call).allocation.names
  names.returned :: names.result :: (entry.visible ++ entry.call.support)

theorem TypedReplyEntry.call_supported (entry : TypedReplyEntry) (space token : GroundedValue) :
    entry.call.support ⊆ entry.support space token := by
  intro _ used
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ used))

theorem prepared_scope_uses_call_names (space token : GroundedValue) (before : Supply) (visible : List String) (call : Call) :
    (prepareTypedRange space token before visible call).saved.scope ⊆ visible ++ call.support := by
  intro name member
  change name ∈ enclosingNames visible call space ++
    shared (evalOperand call space)
      (HERawRangeContinuation.template (prepareTypedRange space token before visible call).allocation.names call space token) at member
  rcases List.mem_append.mp member with outside | common
  · have all : enclosingNames visible call space = visible ++ call.scope ++ (termSupport call.reduced ++ atomVariables call.range) := by
      simp [enclosingNames,termSupport,Value.erase,Value.erase_ofAtom,atomVariables,atomListVariables]
    rw [all] at outside
    simp only [Call.support,List.mem_append] at outside ⊢
    tauto
  · have seen := (List.mem_filter.mp common).1
    apply List.mem_append_right
    apply call.reduced_supported
    simpa [evalOperand,termSupport,Value.erase,atomVariables,atomListVariables] using seen

/-- Both producer paths keep the prepared receiver and all shared scope
names in the same fence as the names protected before invocation. -/
theorem typed_invocation_protected {Context Parent World : Type} (env : Environment Context World)
    (site : Site Context Parent) (label : Context) (before : Session World Parent) (call : Call)
    (live visible : List String) (known : before.sharedScopes.flatten ⊆ live) :
    let payload := env.services.contextPayload label
    let saved := prepareTypedRange payload env.rangeReturnToken before.names visible call
    let registered := saved.allocation.names.returned :: saved.allocation.names.result :: (live ++ (visible ++ call.support))
    (TypedReplyEntry.atInvocation before visible call).support payload env.rangeReturnToken ⊆ registered ∧
      (enterTypedEvalc env site label before visible call).state.sharedScopes.flatten ⊆ registered := by
  dsimp only
  let payload := env.services.contextPayload label
  let saved := prepareTypedRange payload env.rangeReturnToken before.names visible call
  refine ⟨?_,?_⟩
  · intro name found
    change name ∈ saved.allocation.names.returned :: saved.allocation.names.result :: (visible ++ call.support) at found
    simp only [List.mem_cons,List.mem_append] at found ⊢
    tauto
  · intro name found
    change name ∈ (before.sharedScopes ++ [saved.saved.scope]).flatten at found
    obtain ⟨scope,seen,member⟩ := List.mem_flatten.mp found
    apply List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
    rcases List.mem_append.mp seen with prior | new
    · exact List.mem_append_left _ (known (List.mem_flatten.mpr ⟨scope,prior,member⟩))
    · obtain rfl := List.mem_singleton.mp new
      exact List.mem_append_right _ (prepared_scope_uses_call_names payload env.rangeReturnToken before.names visible call member)

theorem prepareTypedRange_related (p : Equiv.Perm String) (live visible : List String) (call : Call)
    (first second : Supply) (left : live ⊆ first.used) (right : live.map p ⊆ second.used) (space token : GroundedValue) :
    let a := prepareTypedRange space token first visible call
    let b := prepareTypedRange space token second (visible.map p) (call.rename p)
    let carried := live ++ (visible ++ call.support)
    let reached := a.allocation.names.returned :: a.allocation.names.result :: carried
    ∃ next, NameExtension p carried next reached ∧ b.saved = a.saved.rename next ∧
      call.rename next = call.rename p ∧ reached ⊆ a.allocation.supply.used ∧ reached.map next ⊆ b.allocation.supply.used := by
  dsimp only
  let carried := live ++ (visible ++ call.support)
  let outside := HERawRangeContinuation.enclosingNames visible call space
  let leftFence := protectedNames visible call
  let rightFence := protectedNames (visible.map p) (call.rename p)
  have leftKeeps : carried ⊆ leftFence ++ first.used := by
    intro name member
    exact (List.mem_append.mp member).elim (fun old => List.mem_append_right _ (left old))
      (fun input => List.mem_append_left _ (protected_names_include_call visible call input))
  have rightKeeps : carried.map p ⊆ rightFence ++ second.used := by
    intro name member
    change name ∈ (live ++ (visible ++ call.support)).map p at member
    rw [List.map_append,List.map_append,← Call.support_renamed] at member
    exact (List.mem_append.mp member).elim (fun old => List.mem_append_right _ (right old))
      (fun input => List.mem_append_left _ (protected_names_include_call (visible.map p) (call.rename p) input))
  obtain ⟨next,registered,result,returned,leftSupply,rightSupply⟩ :=
    allocate_related p carried first second leftFence rightFence leftKeeps rightKeeps
  have callSame : call.rename next = call.rename p :=
    call.rename_agrees (fun _ member => List.mem_append_right _ (List.mem_append_right _ member)) registered.agrees
  have visibleSame : visible.map next = visible.map p :=
    names_map_agrees (fun _ member => List.mem_append_right _ (List.mem_append_left _ member)) registered.agrees
  refine ⟨next,registered,?_,callSame,leftSupply,rightSupply⟩
  change HERawRangeContinuation.chain (HERawRangeContinuation.allocate second rightFence).names (call.rename p) space token
      (HERawRangeContinuation.enclosingNames (visible.map p) (call.rename p) space) =
    (HERawRangeContinuation.chain (HERawRangeContinuation.allocate first leftFence).names call space token outside).rename next
  have outsideSame : HERawRangeContinuation.enclosingNames (visible.map p) (call.rename p) space = outside.map next := by
    rw [← visibleSame,← callSame,enclosingNames_renamed]
  rw [outsideSame,← callSame]
  exact chain_renamed next _ _ outside call space token result returned

def Receiver.rename (p : Equiv.Perm String) : Receiver → Receiver
  | .typed => .typed
  | .minimal demand cursor parents => .minimal (demand.rename p) (cursor.rename p)
      (parents.map fun (outer,saved) => (outer.rename p,saved.rename p))

theorem ReturnDemand.ofCall_renamed (p : Equiv.Perm String) (call : Call) :
    ReturnDemand.ofCall (call.rename p) (call.rename p).range = (ReturnDemand.ofCall call call.range).rename p := by
  simp only [ReturnDemand.ofCall,ReturnDemand.rename,Call.input_renamed,Value.rename_erase,Option.map_some,
    HERawFunctionFrames.SavedParent.rename]
  rfl

/-- Choose the same continuation address in the two reached histories.
Only the selected context used by `evalc` is changed; a later return
still has the original site on its own side. -/
theorem enterTypedEvalc_related {Context Parent World : Type} (env : Environment Context World)
    (left right : Site Context Parent) (label otherLabel : Context) (first second : Session World Parent)
    (p : Equiv.Perm String) (live visible : List String) (call : Call)
    (space : env.services.contextPayload label = env.services.contextPayload otherLabel)
    (leftKeeps : live ⊆ first.names.used) (rightKeeps : live.map p ⊆ second.names.used)
    (scopes : second.sharedScopes = first.sharedScopes.map (List.map p)) (known : first.sharedScopes.flatten ⊆ live) :
    let saved := prepareTypedRange (env.services.contextPayload label) env.rangeReturnToken first.names visible call
    let a := enterTypedEvalc env left label first visible call
    let b := enterTypedEvalc env right otherLabel second (visible.map p) (call.rename p)
    let carried := live ++ (visible ++ call.support)
    let reached := saved.allocation.names.returned :: saved.allocation.names.result :: carried
    ∃ next, NameExtension p carried next reached ∧ b.receiver = a.receiver.rename next ∧
      b.state.sharedScopes = a.state.sharedScopes.map (List.map next) ∧
      reached ⊆ a.state.names.used ∧ reached.map next ⊆ b.state.names.used := by
  dsimp only
  let payload := env.services.contextPayload label
  let a := prepareTypedRange payload env.rangeReturnToken first.names visible call
  let b := prepareTypedRange payload env.rangeReturnToken second.names (visible.map p) (call.rename p)
  obtain ⟨next,registered,paired,callSame,leftSupply,rightSupply⟩ :=
    prepareTypedRange_related p live visible call first.names second.names leftKeeps rightKeeps payload env.rangeReturnToken
  change b.saved = a.saved.rename next at paired
  have addresses : second.sharedScopes.length = first.sharedScopes.length := by rw [scopes,List.length_map]
  have earlier : second.sharedScopes = first.sharedScopes.map (List.map next) := by
    rw [scopes]
    apply List.map_congr_left
    intro scope seen
    exact names_map_agrees (fun _ member => List.mem_append_left _ (known (List.mem_flatten.mpr ⟨scope,seen,member⟩)))
      (fun name member => (registered.agrees name member).symm)
  simp only [enterTypedEvalc,← space]
  refine ⟨next,registered,?_,?_,leftSupply,rightSupply⟩
  · change b.receiver (call.rename p) payload second.sharedScopes.length = (a.receiver call payload first.sharedScopes.length).rename next
    rw [addresses,← callSame]
    simp only [TypedRangeFrame.receiver,TypedRangeFrame.cursor,Receiver.rename,ReturnDemand.ofCall_renamed,Cursor.rename,
      Finish.rename,paired,Chain.rename,evalOperand_renamed,List.map_nil]
  · change second.sharedScopes ++ [b.saved.scope] = (first.sharedScopes ++ [a.saved.scope]).map (List.map next)
    rw [earlier,paired,List.map_append,List.map_cons,List.map_nil]
    rfl

#print axioms prepareTypedRange_related
#print axioms ReturnDemand.ofCall_renamed
#print axioms enterTypedEvalc_related
#print axioms typed_invocation_protected

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
