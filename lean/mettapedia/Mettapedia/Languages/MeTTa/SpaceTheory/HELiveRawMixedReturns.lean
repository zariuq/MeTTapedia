module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEvaluation
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawWrapperSections

@[expose] public section

/-!
# Exact launch of a mixed HE function body

An emitted function installs the entire body before exposing its active
leaf. The restored continuation of an inner function keeps the declared
call demand, but its `NoReturn` subject is its actual saved source parent.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Entry (Value Status)
open Spec.Eval.Completed (Policy)
open HELiveRawReturns (Session Site)
open HERawTypedPreparation (CastReads)
open HERawFunctionFrames (Sections WrapperFrame wrapperScope Finish SavedParent Chain Cursor)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open ScheduledAlternatives (Offer EvalAgenda)

private theorem function_activation_cases {outside : List String} {finish : Finish} {demand : ReturnDemand}
    {parents : LocalParents} {entry : BodyEntry} {chains : List Chain} {status : Status}
    {scope : List String} {outer : Sections} {activation : BodyActivation}
    (started : activateSections outside finish demand parents entry (.function chains status scope outer) = some activation) :
    ∃ calling parent,
      activateSections outside finish demand parents (.pending (WrapperFrame.function status scope).savedAtom) outer = some calling ∧
      outer.savedParent finish.savedParent = some parent ∧
      activation = ⟨entry,{demand with savedParent := some parent},⟨entry.subject,scope,chains,.functionResult status⟩,
        (calling.demand,calling.cursor) :: calling.parents⟩ := by
  rw [activateSections] at started
  split at started
  · rename_i calling parent entered found
    exact ⟨calling,parent,entered,found,(Option.some.inj started).symm⟩
  · cases started

theorem activateSections_scope_exact {outside : List String} {finish : Finish} {demand : ReturnDemand}
    {parents : LocalParents} {entry : BodyEntry} {sections : Sections} {activation : BodyActivation}
    (started : activateSections outside finish demand parents entry sections = some activation) :
    activation.cursor.scope = wrapperScope outside sections.frames := by
  cases sections with
  | outside chains =>
    simp only [activateSections,Option.some.injEq] at started
    cases started
    cases chains <;> rfl
  | function chains status scope outer =>
    obtain ⟨_,_,_,_,rfl⟩ := function_activation_cases started
    cases chains <;> rfl

theorem activation_of_installed_frames_reads_their_visible_scope {outside : List String} {finish : Finish}
    {demand : ReturnDemand} {parents : LocalParents} {entry : BodyEntry} {frames : List WrapperFrame}
    {activation : BodyActivation} (started : activateSections outside finish demand parents entry (.split frames) = some activation) :
    activation.cursor.scope = wrapperScope outside frames := by
  simpa only [Sections.frames_split] using activateSections_scope_exact started

theorem nested_activation_uses_the_nearest_saved_parent {outside : List String} {finish : Finish}
    {demand : ReturnDemand} {parents : LocalParents} {entry : BodyEntry} {chains : List Chain}
    {status : Status} {scope : List String} {outer : Sections} {activation : BodyActivation}
    (started : activateSections outside finish demand parents entry (.function chains status scope outer) = some activation) :
    activation.demand.savedParent =
      (outer.frames.head?.map fun frame => SavedParent.fixed frame.savedAtom).or finish.savedParent := by
  obtain ⟨_,_,_,found,rfl⟩ := function_activation_cases started
  rw [← Sections.first_frame_exact]
  exact found.symm

/-- The nearest function's diagnostic subject may change; its caller's
expected type, protected call, and live syntax do not. -/
theorem activation_keeps_the_call_demand {outside : List String} {finish : Finish} {demand : ReturnDemand}
    {parents : LocalParents} {entry : BodyEntry} {sections : Sections} {activation : BodyActivation}
    (started : activateSections outside finish demand parents entry sections = some activation) :
    activation.demand.expected = demand.expected ∧ activation.demand.reduced = demand.reduced ∧
      activation.demand.caller = demand.caller ∧ activation.demand.live = demand.live := by
  cases sections with
  | outside _ =>
    simp only [activateSections,Option.some.injEq] at started
    cases started
    exact ⟨rfl,rfl,rfl,rfl⟩
  | function _ _ _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := function_activation_cases started
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem activateSections_total_with_saved_parent (outside : List String) (finish : Finish) (demand : ReturnDemand)
    (parents : LocalParents) (entry : BodyEntry) (sections : Sections)
    {saved : SavedParent} (known : finish.savedParent = some saved) :
    ∃ activation, activateSections outside finish demand parents entry sections = some activation := by
  induction sections generalizing entry with
  | outside _ => exact ⟨_,rfl⟩
  | function chains status scope outer ih =>
    obtain ⟨calling,entered⟩ := ih (.pending (WrapperFrame.function status scope).savedAtom)
    cases nearest : outer.firstFrame with
    | none =>
      refine ⟨⟨entry,{demand with savedParent := some saved},⟨entry.subject,scope,chains,.functionResult status⟩,
        (calling.demand,calling.cursor) :: calling.parents⟩,?_⟩
      simp [activateSections,entered,Sections.savedParent,nearest,known]
    | some parent =>
      refine ⟨⟨entry,{demand with savedParent := some (.fixed parent.savedAtom)},⟨entry.subject,scope,chains,.functionResult status⟩,
        (calling.demand,calling.cursor) :: calling.parents⟩,?_⟩
      simp [activateSections,entered,Sections.savedParent,nearest]

/-- Each suspended section represents one function delimiter and its
saved chains, independently of the number of scheduler transitions. -/
def savedWrapperWeight : LocalParents → Nat
  | [] => 0
  | (_,cursor) :: older => cursor.chains.length + 1 + savedWrapperWeight older

theorem activation_counts_each_installed_wrapper_once {outside : List String} {finish : Finish}
    {demand : ReturnDemand} {parents : LocalParents} {entry : BodyEntry} {sections : Sections}
    {activation : BodyActivation} (started : activateSections outside finish demand parents entry sections = some activation) :
    activation.cursor.chains.length + savedWrapperWeight activation.parents =
      sections.frames.length + savedWrapperWeight parents := by
  induction sections generalizing entry activation with
  | outside chains =>
    simp only [activateSections,Option.some.injEq] at started
    cases started
    simp [Sections.frames]
  | function chains status scope outer ih =>
    obtain ⟨calling,_,entered,_,rfl⟩ := function_activation_cases started
    have previous := ih entered
    change chains.length + (calling.cursor.chains.length + 1 + savedWrapperWeight calling.parents) =
      (chains.map WrapperFrame.chain ++ WrapperFrame.function status scope :: outer.frames).length +
        savedWrapperWeight parents
    simp only [List.length_map,List.length_append,List.length_cons]
    omega

theorem installed_activation_uses_sections {render : Value → Option String} {outside : List String} {finish : Finish}
    {demand : ReturnDemand} {parents : LocalParents} {installed : HERawFunctionFrames.Installation}
    {activation : BodyActivation}
    (started : activateInstallation render outside finish demand parents installed = some activation) :
    ∃ entry, activateSections outside finish demand parents entry (.split installed.frames) = some activation := by
  cases phase : installed.leaf with
  | pending atom => exact ⟨.pending atom,by simpa only [activateInstallation,phase] using started⟩
  | rejected kind subject =>
    cases shown : render subject with
    | none => simp [activateInstallation,phase,shown] at started
    | some display =>
      exact ⟨.finished subject (kind.diagnostic subject display),
        by simpa only [activateInstallation,phase,shown,Option.bind_some] using started⟩

theorem activateInstallation_scope_exact {render : Value → Option String} {outside : List String} {finish : Finish}
    {demand : ReturnDemand} {parents : LocalParents} {installed : HERawFunctionFrames.Installation}
    {activation : BodyActivation}
    (started : activateInstallation render outside finish demand parents installed = some activation) :
    activation.cursor.scope = wrapperScope outside installed.frames := by
  obtain ⟨_,sections⟩ := installed_activation_uses_sections started
  exact activation_of_installed_frames_reads_their_visible_scope sections

theorem activateInstallation_counts_wrappers {render : Value → Option String} {outside : List String} {finish : Finish}
    {demand : ReturnDemand} {parents : LocalParents} {installed : HERawFunctionFrames.Installation}
    {activation : BodyActivation}
    (started : activateInstallation render outside finish demand parents installed = some activation) :
    activation.cursor.chains.length + savedWrapperWeight activation.parents =
      installed.frames.length + savedWrapperWeight parents := by
  obtain ⟨_,sections⟩ := installed_activation_uses_sections started
  simpa only [Sections.frames_split] using activation_counts_each_installed_wrapper_once sections

private theorem chain_reinstallation_installs {render : Value → Option String} {cursor : Cursor}
    {chain : Chain} {remaining : List Chain} {value : Value} {demand : ReturnDemand} {parents : LocalParents}
    {shared reachedShared : HERawFunctionFrames.SharedScopes} {activation : BodyActivation}
    (started : reinstallChain render shared cursor chain remaining value demand parents = some (activation,reachedShared)) :
    ∃ outside, cursor.reachedOutside shared = some outside ∧
      let planned := HERawFunctionFrames.plan .throughFunctions outside
        (HERawFunctionFrames.fill chain.binder value chain.template) (HERawFunctionFrames.asChainFrames remaining)
      let after := planned.inheritAtReturn cursor.finish outside chain.scope
      activateInstallation render after.1 cursor.finish demand parents after.2 = some activation ∧
        reachedShared = planned.inheritShared cursor.finish shared chain.scope := by
  unfold reinstallChain at started
  obtain ⟨outside,visible,prepared⟩ := Option.bind_eq_some_iff.mp started
  obtain ⟨active,installation,finished⟩ := Option.bind_eq_some_iff.mp prepared
  cases Option.some.inj finished
  exact ⟨outside,visible,installation,rfl⟩

theorem chain_reinstallation_inherits_at_the_nearest_frame {render : Value → Option String} {cursor : Cursor}
    {chain : Chain} {remaining : List Chain} {value : Value} {demand : ReturnDemand} {parents : LocalParents}
    {shared reachedShared : HERawFunctionFrames.SharedScopes} {activation : BodyActivation}
    (started : reinstallChain render shared cursor chain remaining value demand parents = some (activation,reachedShared)) :
    ∃ outside, cursor.reachedOutside shared = some outside ∧
      let planned := HERawFunctionFrames.plan .throughFunctions outside
        (HERawFunctionFrames.fill chain.binder value chain.template) (HERawFunctionFrames.asChainFrames remaining)
      activation.cursor.scope =
        (if (cursor.finish.isRoot || cursor.finish.sharedScope.isSome) && planned.frames.isEmpty then
          wrapperScope outside planned.frames else wrapperScope outside planned.frames ++ chain.scope) ∧
      reachedShared = planned.inheritShared cursor.finish shared chain.scope := by
  obtain ⟨outside,visible,installed,sharedScope⟩ := chain_reinstallation_installs started
  refine ⟨outside,visible,?_,sharedScope⟩
  exact (activateInstallation_scope_exact installed).trans
    (HERawFunctionFrames.Installation.inherit_at_return_scope _ _ _ _)

theorem chain_reinstallation_counts_new_and_retained_wrappers {render : Value → Option String} {cursor : Cursor}
    {chain : Chain} {remaining : List Chain} {value : Value} {demand : ReturnDemand} {parents : LocalParents}
    {shared reachedShared : HERawFunctionFrames.SharedScopes} {activation : BodyActivation}
    (started : reinstallChain render shared cursor chain remaining value demand parents = some (activation,reachedShared)) :
    ∃ outside, cursor.reachedOutside shared = some outside ∧
      let planned := HERawFunctionFrames.plan .throughFunctions outside
        (HERawFunctionFrames.fill chain.binder value chain.template) (HERawFunctionFrames.asChainFrames remaining)
      ∃ added, planned.frames = added ++ HERawFunctionFrames.asChainFrames remaining ∧
        activation.cursor.chains.length + savedWrapperWeight activation.parents =
          added.length + remaining.length + savedWrapperWeight parents := by
  obtain ⟨outside,visible,installed,_⟩ := chain_reinstallation_installs started
  let input := HERawFunctionFrames.fill chain.binder value chain.template
  let saved := HERawFunctionFrames.asChainFrames remaining
  let planned := HERawFunctionFrames.plan .throughFunctions outside input saved
  let after := planned.inheritAtReturn cursor.finish outside chain.scope
  obtain ⟨added,layout⟩ := (HERawFunctionFrames.plan_installs .throughFunctions outside input saved).keeps_original_parents
  have counted := activateInstallation_counts_wrappers
    (show activateInstallation render after.1 cursor.finish demand parents after.2 = some activation from installed)
  have preserved : after.2.frames.length = planned.frames.length :=
    planned.inherit_at_return_preserves_frames cursor.finish outside chain.scope
  refine ⟨outside,visible,added,layout,?_⟩
  rw [preserved,show planned.frames = added ++ saved from layout,List.length_append] at counted
  simpa only [saved,HERawFunctionFrames.asChainFrames,List.length_map] using counted

variable {Context World Parent : Type} [DecidableEq Parent]

theorem chain_reinstallation_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : Cursor} {chain : Chain} {remaining : List Chain} {value : Value} {frame : RawBindingScopeExit.Frame}
    {parents : LocalParents} {before reached : Session World Parent} {offers : List (Offer (Work Context Parent) Answer)}
    (atChain : cursor.chains = chain :: remaining) :
    Instruction env policy casts bounds (.functionChild site demand cursor value frame parents) before offers reached ↔
      ∃ activation shared, reinstallChain (env.diagnostics.display before.ambient) before.sharedScopes
          cursor chain remaining value demand parents = some (activation,shared) ∧
        reached = {before with sharedScopes := shared} ∧ offers = [.pending (activation.enqueue site activation.entry.value frame)] := by
  constructor
  · intro fired
    cases fired with
    | chainNext selected prepared =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj (atChain.symm.trans selected)
      exact ⟨_,_,prepared,rfl,rfl⟩
    | frameDone _ empty _ | frameDoneInside _ empty _ | functionAgain _ empty _ _ | rangeDone _ empty _ | operandDone _ empty =>
      cases atChain.symm.trans empty
  · rintro ⟨_,_,prepared,rfl,rfl⟩
    exact .chainNext atChain prepared

theorem embedded_reinstallation_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : Cursor} {value operand : Value} {frame : RawBindingScopeExit.Frame} {parents : LocalParents}
    {before reached : Session World Parent} {offers : List (Offer (Work Context Parent) Answer)}
    (delimiter : cursor.finish.isFunction = true) (noChains : cursor.chains = [])
    (continuing : demand.complete value = .runAgain operand) :
    Instruction env policy casts bounds (.functionChild site demand cursor value frame parents) before offers reached ↔
      ∃ activation, reinstallEmbedded (env.diagnostics.display before.ambient) before.sharedScopes
          cursor operand demand parents = some activation ∧
        reached = before ∧ offers = [.pending (activation.enqueue site activation.entry.value frame)] := by
  constructor
  · intro fired
    cases fired with
    | chainNext selected _ => cases noChains.symm.trans selected
    | frameDone _ _ returned | frameDoneInside _ _ returned =>
      rw [demand.complete_at_function delimiter] at returned
      cases continuing.symm.trans returned
    | operandDone operand _ => cases (HERawFunctionFrames.Finish.function_not_operand delimiter).symm.trans operand
    | rangeDone finish _ _ => rw [finish] at delimiter; cases delimiter
    | functionAgain _ _ executing prepared =>
      cases continuing.symm.trans executing
      exact ⟨_,prepared,rfl,rfl⟩
  · rintro ⟨_,prepared,rfl,rfl⟩
    exact .functionAgain delimiter noChains continuing prepared

theorem chain_reinstallation_completion_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : Cursor} {chain : Chain} {remaining : List Chain} {value : Value} {frame : RawBindingScopeExit.Frame}
    {parents : LocalParents} {before reached : Session World Parent} {reports : List Answer}
    (atChain : cursor.chains = chain :: remaining) :
    ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression (Opens policy env.dispatch)
      before (.functionChild site demand cursor value frame parents) reports reached ↔
    ∃ activation shared, reinstallChain (env.diagnostics.display before.ambient) before.sharedScopes
        cursor chain remaining value demand parents = some (activation,shared) ∧
      EvalAgenda (machineInstruction env policy casts bounds) {before with sharedScopes := shared}
        [.ordinary (activation.enqueue site activation.entry.value frame)] reports reached := by
  constructor
  · intro completed
    cases completed with
    | direct entered rest =>
      obtain ⟨_,_,prepared,rfl,rfl⟩ := (chain_reinstallation_step_iff atChain).mp entered
      exact ⟨_,_,prepared,rest⟩
    | delimited opened _ _ => cases opened
  · rintro ⟨_,_,prepared,rest⟩
    exact .direct (Instruction.chainNext atChain prepared) rest

theorem embedded_reinstallation_completion_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {cursor : Cursor} {value operand : Value} {frame : RawBindingScopeExit.Frame} {parents : LocalParents}
    {before reached : Session World Parent} {reports : List Answer}
    (delimiter : cursor.finish.isFunction = true) (noChains : cursor.chains = [])
    (continuing : demand.complete value = .runAgain operand) :
    ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression (Opens policy env.dispatch)
      before (.functionChild site demand cursor value frame parents) reports reached ↔
    ∃ activation, reinstallEmbedded (env.diagnostics.display before.ambient) before.sharedScopes
        cursor operand demand parents = some activation ∧
      EvalAgenda (machineInstruction env policy casts bounds) before
        [.ordinary (activation.enqueue site activation.entry.value frame)] reports reached := by
  constructor
  · intro completed
    cases completed with
    | direct entered rest =>
      obtain ⟨_,prepared,rfl,rfl⟩ := (embedded_reinstallation_step_iff delimiter noChains continuing).mp entered
      exact ⟨_,prepared,rest⟩
    | delimited opened _ _ => cases opened
  · rintro ⟨_,prepared,rest⟩
    exact .direct (Instruction.functionAgain delimiter noChains continuing prepared) rest

theorem valid_function_emission_step_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {receiver : Receiver} {status bodyStatus : Status} {children : List Value} {frame : RawBindingScopeExit.Frame}
    {before reached : Session World Parent} {offers : List (Offer (Work Context Parent) Answer)} :
    Instruction env policy casts bounds (.produced site receiver demand .emitted
      (.expression status [.symbol "function",.expression bodyStatus children]) frame) before offers reached ↔
    ∃ (visible : List String) (activation : BodyActivation) (schedule : RawBindingScopeExit.Schedule)
      (leaf : Value) (kept : RawBindingScopeExit.Frame),
      receiver.outerNames site before = some visible ∧
      installFunctionBody (env.diagnostics.display before.ambient)
        (visible ++ receiver.localScope ++ atomVariables demand.caller) status (.expression bodyStatus children)
        demand receiver.parents = some activation ∧
      RawBindingScopeExit.Exits frame (visible ++ receiver.localScope ++ atomVariables demand.caller).contains schedule
        activation.entry.value leaf kept ∧ reached = before ∧ offers = [.pending (activation.enqueue site leaf kept)] := by
  constructor
  · intro ran
    cases ran with
    | emittedValue declined => exact (declined (by simp [functionHead,Value.erase])).elim
    | emittedFunction source visible installed exposed =>
      cases source
      exact ⟨_,_,_,_,_,visible,installed,exposed,rfl,rfl⟩
    | rejectedFunction malformed _ _ _ => cases malformed
  · rintro ⟨_,_,_,_,_,visible,installed,exposed,rfl,rfl⟩
    exact .emittedFunction rfl visible installed exposed

theorem valid_function_emission_completion_iff {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {demand : ReturnDemand}
    {receiver : Receiver} {status bodyStatus : Status} {children : List Value} {frame : RawBindingScopeExit.Frame}
    {before reached : Session World Parent} {reports : List Answer} :
    ExpressionCollection.CompletedCall (Instruction env policy casts bounds) expression (Opens policy env.dispatch)
      before (.produced site receiver demand .emitted
        (.expression status [.symbol "function",.expression bodyStatus children]) frame) reports reached ↔
    ∃ (visible : List String) (activation : BodyActivation) (schedule : RawBindingScopeExit.Schedule)
      (leaf : Value) (kept : RawBindingScopeExit.Frame),
      receiver.outerNames site before = some visible ∧
      installFunctionBody (env.diagnostics.display before.ambient)
        (visible ++ receiver.localScope ++ atomVariables demand.caller) status (.expression bodyStatus children)
        demand receiver.parents = some activation ∧
      RawBindingScopeExit.Exits frame (visible ++ receiver.localScope ++ atomVariables demand.caller).contains schedule
        activation.entry.value leaf kept ∧
      EvalAgenda (machineInstruction env policy casts bounds) before
        [.ordinary (activation.enqueue site leaf kept)] reports reached := by
  constructor
  · intro completed
    cases completed with
    | direct started tail =>
      obtain ⟨_,_,_,_,_,visible,installed,exposed,rfl,rfl⟩ := valid_function_emission_step_iff.mp started
      exact ⟨_,_,_,_,_,visible,installed,exposed,tail⟩
    | delimited opened _ _ => cases opened
  · rintro ⟨_,_,_,_,_,visible,installed,exposed,tail⟩
    exact .direct (Instruction.emittedFunction rfl visible installed exposed) tail

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

end
