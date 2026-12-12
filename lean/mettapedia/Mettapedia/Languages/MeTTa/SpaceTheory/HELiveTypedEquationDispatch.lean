module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationLookup
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmissionDispatch
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection.Completed

/-!
# Ordinary equation dispatch below the generated typed range

An ordinary query supplies the actual ordered word at the entered
space. Below the generated receiver all replies stay pending. A
completed empty query queues the source's `NotReducible` return;
an unfinished query has no reply to queue.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawInvocationSyntax

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type.RuntimeRefinement (renameTypeVars)

theorem variable_at_head_renamed (rename : String → String) (atom : Atom) :
    variableAtHead (renameTypeVars rename atom) = variableAtHead atom := by
  cases atom with
  | symbol | var | grounded => simp [renameTypeVars,variableAtHead]
  | expression children =>
    cases children with
    | nil => simp [renameTypeVars,variableAtHead]
    | cons head rest =>
      simp only [renameTypeVars,List.map_cons,variableAtHead]
      exact variable_at_head_renamed rename head
termination_by sizeOf atom

theorem refuses_query_renamed (rename : String → String) (atom : Atom) :
    refusesQuery (renameTypeVars rename atom) = refusesQuery atom := by
  cases atom with
  | symbol | var | grounded => simp [renameTypeVars,refusesQuery]
  | expression children =>
    cases children with
    | nil => simp [renameTypeVars,refusesQuery]
    | cons head rest => simp [renameTypeVars,refusesQuery,variable_at_head_renamed]

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawInvocationSyntax

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HERawEquationEntry (Call)
open HERawTypedPreparation (CastReads)
open HERawSpaceQuery (Dispatch Hit)
open HELiveRawReturns (Session Site)
open HERawInvocationSyntax (Target refusesQuery refuses_query_renamed)
open IndexedSpaceQuery (NameExtension ProfileRenamingOn)
open OrderedSpaceReads (ReaderRenamingOn)
open Spec.Eval (IsErrorRel NonGroundedCallRel)
open Spec.Eval.Entry (Value isErrorAtom_renameTypeVars)
open Spec.Eval.Completed (Policy)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open ScheduledAlternatives (Offer SourceStep EvalWork EvalAgenda)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.ExpressionCollection (embedded_results embedded_tasks)

private theorem host_call_unchanged (p : Equiv.Perm String) (dispatch : Spec.Eval.GroundedDispatch)
    (enabled : ∀ atom, dispatch.executable (renameTypeVars p atom) ↔ dispatch.executable atom) (atom : Atom) :
    Spec.Eval.Minimal.HostCall dispatch (renameTypeVars p atom) ↔ Spec.Eval.Minimal.HostCall dispatch atom := by
  cases atom with
  | symbol | var | grounded => simp [Spec.Eval.Minimal.HostCall]
  | expression args =>
    cases args with
    | nil => simp [Spec.Eval.Minimal.HostCall]
    | cons first rest => simp [Spec.Eval.Minimal.HostCall,enabled]

private theorem equation_offers_have_no_ready_answers {Context Parent : Type} (site : Site Context Parent)
    (call : Call) (recv : Receiver) (decision : Dispatch) (nested : recv.atRoot = false) :
    (opened site call recv decision).filterMap Offer.answer? = [] := by
  cases decision with
  | unchanged pair => cases pair; simp [opened,nested,Offer.answer?]
  | bodies range hit tail => simp [opened,nested,Offer.answer?]

protected theorem opened_function_flag {Context Parent : Type} (site : Site Context Parent) (call : Call)
    (recv : Receiver) (decision : Dispatch) (nested : recv.atRoot = false) :
    hasOfferedFunction (opened site call recv decision) =
      (match decision with
      | .unchanged _ => false
      | .bodies _ first rest => (first :: rest).any (fun hit => startsFunction hit.result)) := by
  cases decision with
  | unchanged pair => cases pair; cases recv <;> simp [opened,nested,hasOfferedFunction,offeredFunction]
  | bodies range first rest =>
    have seen (hit : Hit) :
        (offeredFunction (.pending (.equationResult site (ReturnDemand.ofCall call range) hit recv))).isSome =
          startsFunction hit.result := by
      cases good : startsFunction hit.result <;> simp [offeredFunction,good]
    simp [opened,nested,hasOfferedFunction,List.any_map,Function.comp_def,seen]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies (opened_function_flag)

theorem equation_plain_under_renaming {Context Parent : Type} (p : Equiv.Perm String) (decision : Dispatch)
    (site otherSite : Site Context Parent) (call otherCall : Call) (recv otherRecv : Receiver)
    (nested : recv.atRoot = false) (otherNested : otherRecv.atRoot = false) :
    hasOfferedFunction (opened otherSite otherCall otherRecv (decision.rename p)) = hasOfferedFunction (opened site call recv decision) := by
  rw [opened_function_flag _ _ _ _ otherNested,opened_function_flag _ _ _ _ nested]
  cases decision with
  | unchanged _ => rfl
  | bodies _ first rest =>
    simp [Dispatch.rename,Hit.rename,List.any_map,Function.comp_def,startsFunction_renamed]

abbrev equationPendingWord {Context Parent : Type} (site : Site Context Parent) (call : Call)
    (receiver : Receiver) (decision : Dispatch) : List (ExpressionCollection.Job (Work Context Parent) Atom Answer) :=
  ((opened site call receiver decision).filterMap Offer.work?).map ExpressionCollection.Job.ordinary

variable {Context Parent World : Type} [DecidableEq Parent]

theorem typed_plain_equation_word_step (env : Environment Context World) (policy : Policy)
    (casts : Context → CastReads World) (bounds : Nat) (site : Site Context Parent) (target : Target Context)
    (before : Session World Parent) (visible : List String) (call : Call) (decision : Dispatch) (reached : Supply)
    (waiting : List (ExpressionCollection.Job (Work Context Parent) Atom Answer)) (past : List Answer)
    (clean : ¬IsErrorRel call.reduced.erase) (ordinary : NonGroundedCallRel env.dispatch call.input.erase)
    (queries : refusesQuery call.input.erase = false) (hasScope : site.visible before = some visible)
    (read : let a := enterTypedEvalc env site (target.read site.typeContext) before visible call
      env.readEquation a.state a.lookup bounds call = some (decision,reached))
    (plain : let a := enterTypedEvalc env site (target.read site.typeContext) before visible call
      hasOfferedFunction (opened a.site call a.receiver decision) = false) :
    let a := enterTypedEvalc env site (target.read site.typeContext) before visible call
    SourceStep (machineInstruction env policy casts bounds)
      ⟨before,waiting ++ [.ordinary (.invoke site call .typed target)],past⟩
      ⟨{a.state with names := reached},waiting ++ equationPendingWord a.site call a.receiver decision,past⟩ := by
  let a := enterTypedEvalc env site (target.read site.typeContext) before visible call
  have installed : enterEvalc env site .typed target before call = some a := by
    simp only [enterEvalc,Receiver.lookupContext,hasScope,Option.map_some,a]
  have step := Instruction.queryPlain (env := env) (policy := policy) (casts := casts) (bounds := bounds)
    (site := site) (receiver := .typed) (targetSpace := target) (call := call) (before := before) (entered := a)
    clean ordinary queries installed read plain
  have source := SourceStep.pop (waiting := waiting) (past := past)
    (ExpressionCollection.Instruction.ordinary (policy := expression) (opening := Opens policy env.dispatch) step)
  simpa only [ScheduledAlternatives.pushes_exact, embedded_tasks, embedded_results,
    equation_offers_have_no_ready_answers a.site call a.receiver decision rfl,List.append_nil,a] using source

/-- Unlike a native occurrence, an equation hit already carries its
raw body and frame. Both routes meet at the same emitted receiver. -/
theorem equation_occurrence_runs_receiver {env : Environment Context World} {policy : Policy}
    {casts : Context → CastReads World} {bounds : Nat} {site : Site Context Parent} {receiver : Receiver}
    {demand : ReturnDemand} {hit : Hit} {before after : Session World Parent} {reports : List Answer}
    (plain : startsFunction hit.result = false)
    (ran : EvalWork (machineInstruction env policy casts bounds) before
      (.ordinary (receiveProduced site demand hit.result hit.frame receiver)) reports after) :
    EvalWork (machineInstruction env policy casts bounds) before
      (.ordinary (.equationResult site demand hit receiver)) reports after := by
  have ordinary : ¬functionHead hit.result := by
    intro starts
    have wrong := (starts_function_exact _).mpr starts
    rw [plain] at wrong
    cases wrong
  have continued := EvalWork.fire (instruction := machineInstruction env policy casts bounds)
    (ExpressionCollection.Instruction.ordinary (Instruction.emittedValue ordinary)) (EvalAgenda.singleton_iff.mpr ran)
  exact EvalWork.fire (instruction := machineInstruction env policy casts bounds)
    (ExpressionCollection.Instruction.ordinary Instruction.equationResult) (EvalAgenda.singleton_iff.mpr continued)

/-- Replay the actual completed ordered equation query at both scoped
entries. The full word is queued without immediate publication. The
same final map relates the opened bodies and the waiting receiver. -/
theorem paired_typed_equation_dispatch (env : Environment Context World) (policy : Policy)
    (casts : Context → CastReads World) (bounds : Nat) (site otherSite : Site Context Parent)
    (target otherTarget : Target Context) (first second : Session World Parent) (call : Call)
    (p : Equiv.Perm String) (live visible : List String) (decision : Dispatch) (issued : Supply)
    (waiting otherWaiting : List (ExpressionCollection.Job (Work Context Parent) Atom Answer)) (past otherPast : List Answer)
    (clean : ¬IsErrorRel call.reduced.erase) (ordinary : NonGroundedCallRel env.dispatch call.input.erase)
    (queries : refusesQuery call.input.erase = false)
    (enabled : ∀ atom, env.dispatch.executable (renameTypeVars p atom) ↔ env.dispatch.executable atom)
    (beforeScope : site.visible first = some visible) (otherScope : otherSite.visible second = some (visible.map p))
    (space : env.services.contextPayload (target.read site.typeContext) = env.services.contextPayload (otherTarget.read otherSite.typeContext))
    (leftNames : live ⊆ first.names.used) (rightNames : live.map p ⊆ second.names.used)
    (scopes : second.sharedScopes = first.sharedScopes.map (List.map p)) (known : first.sharedScopes.flatten ⊆ live)
    (profiles : ProfileRenamingOn p live (env.bindingProfile first (target.read site.typeContext))
      (env.bindingProfile second (otherTarget.read otherSite.typeContext)))
    (readers : ReaderRenamingOn p live (env.bindingProfile first (target.read site.typeContext))
      (env.bindingProfile second (otherTarget.read otherSite.typeContext)) bounds
      (env.equations first.ambient (target.read site.typeContext)) (env.equations second.ambient (otherTarget.read otherSite.typeContext)))
    (read : let a := enterTypedEvalc env site (target.read site.typeContext) first visible call
      env.readEquation a.state a.lookup bounds call = some (decision,issued))
    (plain : let a := enterTypedEvalc env site (target.read site.typeContext) first visible call
      hasOfferedFunction (opened a.site call a.receiver decision) = false) :
    let a := enterTypedEvalc env site (target.read site.typeContext) first visible call
    let b := enterTypedEvalc env otherSite (otherTarget.read otherSite.typeContext) second (visible.map p) (call.rename p)
    ∃ (next : Equiv.Perm String) (names : List String) (otherIssued : Supply),
      NameExtension p (live ++ (visible ++ call.support)) next names ∧ b.receiver = a.receiver.rename next ∧
      b.state.sharedScopes = a.state.sharedScopes.map (List.map next) ∧
      (TypedReplyEntry.atInvocation first visible call).support (env.services.contextPayload a.lookup) env.rangeReturnToken ⊆ names ∧
      a.state.sharedScopes.flatten ⊆ names ∧ decision.support ⊆ names ∧
      names ⊆ issued.used ∧ names.map next ⊆ otherIssued.used ∧
      SourceStep (machineInstruction env policy casts bounds)
        ⟨first,waiting ++ [.ordinary (.invoke site call .typed target)],past⟩
        ⟨{a.state with names := issued},waiting ++ equationPendingWord a.site call a.receiver decision,past⟩ ∧
      (∀ otherCasts, SourceStep (machineInstruction env policy otherCasts bounds)
        ⟨second,otherWaiting ++ [.ordinary (.invoke otherSite (call.rename p) .typed otherTarget)],otherPast⟩
        ⟨{b.state with names := otherIssued},otherWaiting ++
          equationPendingWord b.site (call.rename p) b.receiver (decision.rename next),otherPast⟩) := by
  dsimp only
  let a := enterTypedEvalc env site (target.read site.typeContext) first visible call
  let b := enterTypedEvalc env otherSite (otherTarget.read otherSite.typeContext) second (visible.map p) (call.rename p)
  obtain ⟨next,names,growth,receiver,shared,entryNames,scopeNames,answers⟩ := paired_typed_equation_lookup env site otherSite
    (target.read site.typeContext) (otherTarget.read otherSite.typeContext) first second p live visible call bounds
      space leftNames rightNames scopes known profiles readers
  rw [read] at answers
  generalize readOther : env.readEquation b.state b.lookup bounds (call.rename p) = obtained at answers
  cases answers with
  | @completed _ _ otherIssued covered leftUsed rightUsed =>
    have cleanOther : ¬IsErrorRel (call.rename p).reduced.erase := by
      intro bad
      apply clean
      have yes := (Spec.Type.Conformance.isErrorRel_iff_isErrorAtom _).mp bad
      simp only [Call.rename,Value.rename_erase,isErrorAtom_renameTypeVars] at yes
      exact (Spec.Type.Conformance.isErrorRel_iff_isErrorAtom _).mpr yes
    have renamedInput : (call.rename p).input.erase = renameTypeVars p call.input.erase := by
      rw [Call.input_renamed,Value.rename_erase]
    have ordinaryOther : NonGroundedCallRel env.dispatch (call.rename p).input.erase := by
      rw [renamedInput]
      exact ⟨fun blocked => ordinary.1 ((host_call_unchanged p env.dispatch enabled _).mp blocked),
        (Spec.Eval.Minimal.embeddedInstruction_renameTypeVars _ _).trans ordinary.2⟩
    have queriesOther : refusesQuery (call.rename p).input.erase = false := by
      rwa [renamedInput,refuses_query_renamed]
    have plainOther : hasOfferedFunction (opened b.site (call.rename p) b.receiver (decision.rename next)) = false :=
      (equation_plain_under_renaming next decision a.site b.site call (call.rename p) a.receiver b.receiver rfl rfl).trans plain
    exact ⟨next,names,otherIssued,growth,receiver,shared,entryNames,scopeNames,covered,leftUsed,rightUsed,
      typed_plain_equation_word_step env policy casts bounds site target first visible call decision issued waiting past
        clean ordinary queries beforeScope read plain,
      fun otherCasts => typed_plain_equation_word_step env policy otherCasts bounds otherSite otherTarget second (visible.map p) (call.rename p)
        (decision.rename next) otherIssued otherWaiting otherPast cleanOther ordinaryOther queriesOther otherScope readOther plainOther⟩

#print axioms HERawInvocationSyntax.refuses_query_renamed
#print axioms equation_plain_under_renaming
#print axioms typed_plain_equation_word_step
#print axioms equation_occurrence_runs_receiver
#print axioms paired_typed_equation_dispatch

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawBodies
