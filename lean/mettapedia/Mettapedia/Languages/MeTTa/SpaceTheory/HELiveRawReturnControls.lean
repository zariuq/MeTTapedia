module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturns
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEReachedRawTypeReturnOnTransform
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEImportedPullControls

/-!
# HE live return schedule controls

An imported cast offers two distinct failures. These are pending child
returns, so the most recently issued one reaches the saved continuation
first. An independent scope transfer makes an older queued child keep a
binding that a premature scope exit would have lost.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1600
set_option maxHeartbeats 1200000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Machines.ReadOnlyQuery (run)
open Mettapedia.Machines.ProgressObservation (observePath)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HEImportedPullControls (a b c x upper signature snapshot source thread addLocal)
open Spec.Eval (IsErrorRel IsEmptyOrErrorRel)
open Spec.Eval.Entry (Rel Value)
open Spec.Eval.Completed (Result Frame Policy WorldEnvironment argumentPrepend argumentPrepend_error scopedLookup)
open Spec.Type.Presentation (TypeSubst)
open RecursiveTasks.Contextual (Control Continuation)
open HELiveRawReturns
open HERawTypedPreparation (ReturnTo CastReads Returned Presents)
open ScheduledAlternatives (Offer)

protected def visible := snapshot c 1 [upper a b]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (visible)
protected def label := visible.visible.node.toSpace visible.visible.source
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (label)
protected def env := HEReachedRawTypeReturnOnTransform.environment
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (env)
protected def limits : HEPullRawCast.Limits := ⟨16,20⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (limits)
protected def reads : CastReads Unit := ⟨TypeSubst,source,limits,fun _ => visible.read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (reads)
protected def operator : Value := .symbol "f"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (operator)
protected def saved : Value := .symbol "earlier"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (saved)
protected def target : ReturnTo := .operand
  ⟨⟨[], [], .active, operator, [.ofAtom x], Atom.undefinedType⟩, signature c⟩
  operator [saved] ⟨.ofAtom x, .ofAtom c⟩ []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (target)
protected def site : Site Space Nat := ⟨0,target,label,[.argumentTail saved],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (site)
protected def start : Session Unit Nat := { ambient := (), names := thread, parentScope := fun _ => some [] }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (start)
protected def reached := (run visible.read (HEPullRawCast.plan source limits (target.requestAt Bindings.empty []) 40 thread)).answer.2
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (reached)
protected def resumed := {start with names := reached}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (resumed)

protected def diagnostic (actual : Atom) : Value := .ofAtom (mkError x (.badType c actual))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (diagnostic)
protected def raw (actual : Atom) : HEPullRawCast.Result := (diagnostic actual, Bindings.empty)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (raw)
protected def result (actual : Atom) : Result := (diagnostic actual, Frame.empty)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (result)

protected abbrev Task := Work Space Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (Task)
protected abbrev State := Session Unit Nat
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (State)
protected abbrev Source := ScheduledAlternatives.Source State Task Result
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (Source)
protected def instruction : ScheduledAlternatives.Instruction State Task Result := Instruction env .ready (fun _ => reads)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (instruction)
protected abbrev Path := Relation.ReflTransGen (ScheduledAlternatives.SourceStep instruction)

private theorem pop {before after : State} {work : Task} {offers : List (Offer Task Result)}
    (ran : instruction work before offers after) (older : List Task) (history : List Result) :
    ScheduledAlternatives.SourceStep instruction ⟨before, older ++ [work], history⟩
      ⟨after, older ++ offers.filterMap Offer.work?, history ++ offers.filterMap Offer.answer?⟩ := by
  simpa only [ScheduledAlternatives.pushes_exact] using
    (ScheduledAlternatives.SourceStep.pop (waiting := older) (past := history) ran)

private theorem entered : Rel Policy.ready.reentry (target.requestAt Bindings.empty []).original.status
    (target.requestAt Bindings.empty []).original.erase (target.requestAt Bindings.empty []).expected .cast := by
  simp only [target, HERawTypedPreparation.ReturnTo.requestAt, HERawTypedPreparation.ReturnTo.request,
    x, c, Value.ofAtom, Value.status, Value.erase, Policy.ready]
  refine .cast (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) (.symbol "x") (by decide)
    (.inl ⟨_,rfl⟩) ?_
  intro impossible
  cases impossible

private theorem observed : reads.ReadAt () target [] Bindings.empty thread reached [raw a,raw b] := by
  apply (HEPullRawCast.read_exact _ _ _ _ _ _ _).mpr
  refine ⟨40, .exhausted [a,b], ?_, ?_⟩ <;> cbv

private theorem empty_exit (value : Value) (scope : List String) :
    target.ExitsAt scope (value, Bindings.empty) (target.deliver value []) := by
  refine ⟨[], ⟨[],[]⟩, value, [], ⟨by decide, fun _ absent => False.elim (List.not_mem_nil absent), fun _ => rfl⟩, ?_, rfl⟩
  apply (RawBindingScopeExit.exit_exact ..).mpr
  simp [RawBindingScopeExit.exit,RawBindingScopeExit.complete,RawBindingScopeExit.names,RawBindingScopeExit.retire,
    RawBindingScopeExit.expose,RawBindingScopeExit.departing,Value.substitute_identity]

private theorem saved_argument_preserves_diagnostic (actual : Atom) (history : List Result) :
    (ordinary env .ready label).Step ⟨(), .returning [result actual], [.argumentTail saved], history⟩
      ⟨(), .returning [result actual], [], history⟩ := by
  have isBad : IsEmptyOrErrorRel (result actual).1.erase :=
    .inr ⟨[x,(ErrorCode.badType c actual).toAtom], by simp [result, diagnostic, mkError, Atom.error]⟩
  have unchanged := argumentPrepend_error saved (result actual) isBad
  apply FramedMachine.Step.internal
  refine RecursiveMachine.Contextual.WorldLocalStepWith.core (.returning _) rfl ?_ (.returning _)
  have one := RecursiveMachine.Contextual.LocalStepWith.argumentTail (admission := env.arguments)
    (space := env.view () label) (dispatch := env.dispatch) (lookup := env.lookup) (policy := .ready)
    (head := saved) (results := [result actual]) (stack := [])
  simpa only [List.map_cons, List.map_nil, unchanged] using one

private theorem branch (actual : Atom) (older : List Task) (history : List Result) :
    HELiveRawReturnControls.Path ⟨resumed, older ++ [.returnToParent site (raw actual)], history⟩
      ⟨resumed, older, history ++ [result actual]⟩ := by
  let returned := target.deliver (diagnostic actual) []
  have first := pop (work := .returnToParent site (raw actual)) (after := resumed)
    (Instruction.scopeExit (visible := []) (after := returned) rfl (empty_exit (diagnostic actual) [])) older history
  have second := pop (work := .resumeParent site returned) (before := resumed)
    (Instruction.resumeEmpty rfl rfl) older history
  have continuation : Relation.ReflTransGen (ordinary env .ready label).Step
      ⟨(), .returning [result actual], [.argumentTail saved], history⟩
      ⟨(), .returning [], [], history ++ [result actual]⟩ :=
    (Relation.ReflTransGen.single (saved_argument_preserves_diagnostic actual history)).tail (.publish rfl)
  have third := ordinary_run_lifts (reads := fun _ => reads) older label resumed continuation
  have last := pop (work := .ordinary label (.returning []) []) (before := resumed) Instruction.ordinaryDone older
    (history ++ [result actual])
  simp only [Offer.work?, Offer.answer?, List.filterMap_cons, List.filterMap_nil, List.append_nil] at first second last
  exact (Relation.ReflTransGen.single first).trans ((Relation.ReflTransGen.single second).trans
    (third.tail last))

protected def beforeCast : Source := ⟨start,[.cast site Bindings.empty],[]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (beforeCast)
protected def afterCast : Source := ⟨resumed,[],[result b,result a]⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (afterCast)

theorem imported_diagnostics_run_newest_pending_first : HELiveRawReturnControls.Path beforeCast afterCast := by
  have ready := pop (work := .cast site Bindings.empty)
    (Instruction.cast (before := start) rfl entered observed) [] []
  have tail := (branch b [.returnToParent site (raw a)] []).trans (branch a [] [result b])
  exact (Relation.ReflTransGen.single ready).trans tail

theorem the_cast_runs_through_scope_and_ordinary_HE_to_publication :
    ∃ (first last : Fired (ScheduledAlternatives.machine Continuation instruction)) (path : Quiver.Path first last),
      Represents first (ScheduledAlternatives.quiescent Continuation beforeCast) ∧
      Represents last (ScheduledAlternatives.quiescent Continuation afterCast) ∧
      (observePath (publication (ScheduledAlternatives.machine Continuation instruction)) path).map (fun item => item.1.erase) =
        [mkError x (.badType c b),mkError x (.badType c a)] := by
  obtain ⟨first,last,path,started,finished,seen⟩ :=
    ScheduledAlternatives.source_run_fires Continuation imported_diagnostics_run_newest_pending_first
  exact ⟨first,last,path,started,finished,by rw [seen]; simp [afterCast, beforeCast, result, diagnostic]⟩

/-! A younger chain transfer updates the parent of an older pending raw
return. The logical record in the raw occurrence is not changed. -/

protected def key : String := "inherited"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (key)
protected def payload : Value := .symbol "Known"
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (payload)
protected def value : Value := .expression .held [.var key]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (value)
protected def aliases : RawBindingScopeExit.Frame := [⟨[key],key,some payload⟩]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (aliases)
protected def bound : HEPullRawCast.Result := (value, Bindings.empty.assign key payload.erase)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (bound)
protected def retained : Returned := target.deliver value aliases
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (retained)
protected def tooEarly : Returned := target.deliver (.expression .held [payload]) []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (tooEarly)
protected def inherited : State := start.inherit site.parent [key]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (inherited)
protected def done : Task := .ordinary label (.returning []) []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (done)

private theorem bound_presents : Presents bound.2 aliases := by
  have graph : RawBindingReadout.ofRecord bound.2 = RawBindingScopeExit.graph aliases := by cbv
  refine ⟨by decide +kernel, ?_, fun name => congrArg (List.lookup name) graph⟩
  intro group present
  rcases List.mem_singleton.mp present with rfl
  exact ⟨by decide +kernel,by decide +kernel⟩

private theorem exit_late : target.ExitsAt [key] bound retained :=
  ⟨aliases, ⟨[key],[]⟩, value, aliases, bound_presents, (RawBindingScopeExit.exit_exact ..).mpr (by cbv), rfl⟩

theorem static_parent_would_expose_the_name : target.ExitsAt [] bound tooEarly :=
  ⟨aliases, ⟨[key],[⟨key,[key]⟩]⟩, .expression .held [payload], [], bound_presents,
    (RawBindingScopeExit.exit_exact ..).mpr (by cbv), rfl⟩

theorem sibling_transfer_is_seen_by_the_older_return :
    HELiveRawReturnControls.Path ⟨start,[.returnToParent site bound,.installedChain site.parent [key] done],[]⟩
      ⟨inherited,[.resumeParent site retained],[]⟩ := by
  have lookup : inherited.parentScope site.parent = some [key] := rfl
  have first := pop (Instruction.inherit (env := env) (policy := .ready) (reads := fun _ => reads) (before := start)
    (parent := site.parent) (retained := [key]) (installed := done) rfl) [.returnToParent site bound] []
  have done := pop (work := done) (before := inherited) Instruction.ordinaryDone [.returnToParent site bound] []
  have last := pop (Instruction.scopeExit (site := site) (before := inherited) lookup exit_late) [] []
  exact ((Relation.ReflTransGen.single first).tail done).tail last

theorem a_frozen_parent_would_drop_a_live_binding :
    ¬ instruction (.returnToParent site bound) inherited [.pending (.resumeParent site tooEarly)] inherited := by
  intro assumed
  obtain ⟨_, _, after, seen, returned, installed⟩ := scope_exit_exact.mp assumed
  have now : site.visible inherited = some [key] := rfl
  rw [now, Option.some.injEq] at seen
  subst_vars
  cases installed
  have found : (RawBindingReadout.ofRecord bound.2).lookup key = some (.assigned payload) := by cbv
  have kept := visible_binding_survives found (by simp) returned
  simp [tooEarly, HERawTypedPreparation.ReturnTo.deliver, RawBindingScopeExit.names] at kept

/-! A native operation updates the actual space used by the imported
type cursor. An older cast that has not yet opened must see that edit. -/

protected abbrev Store := HEImportedSymbolTypes.Snapshot
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (Store)
protected def assignment : Atom := .expression [.symbol ":",x,c]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (assignment)
protected def edited := addLocal visible assignment
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (edited)
protected def editEnv : WorldEnvironment Space Store where
  view world _ := world.visible.node.toSpace world.visible.source
  services := {
    contextPayload := fun _ => .int 0
    nativeCall := fun _ before name handler arg _ outcomes after =>
      name = .symbol "type-space" ∧ handler = .symbol "declare" ∧ arg = assignment ∧
        outcomes = [] ∧ after = addLocal before arg }
  dispatch := env.dispatch
  lookup := scopedLookup
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (editEnv)

protected def editReads : CastReads Store := ⟨TypeSubst,source,limits,HEImportedSymbolTypes.Snapshot.read,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (editReads)
protected def editor : Task := .ordinary label
  (.work (.minimal [] [] none (.expression .active [.symbol "call-native", .symbol "type-space", .symbol "declare",
    .ofAtom assignment]) Frame.empty)) []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (editor)
protected def cold : Session Store Nat := { ambient := visible, names := thread, parentScope := start.parentScope }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (cold)
protected def warm : Session Store Nat := { cold with ambient := edited }
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (warm)
protected def advanced := (run edited.read (HEPullRawCast.plan source limits (target.requestAt Bindings.empty []) 40 thread)).answer.2
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (advanced)
protected def accepted : HEPullRawCast.Result := (.ofAtom x, Bindings.empty)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls (accepted)

private theorem edited_read : editReads.ReadAt edited target [] Bindings.empty thread advanced [accepted] := by
  apply (HEPullRawCast.read_exact _ _ _ _ _ _ _).mpr
  refine ⟨40,.selected (.matched c Bindings.empty []),?_,?_⟩ <;> cbv

private theorem edits_the_type_space : Instruction editEnv .ready (fun _ => editReads) editor cold [.pending done] warm := by
  apply Instruction.ordinaryMove
  apply RecursiveMachine.Contextual.WorldLocalStepWith.native
  simp [editEnv, Value.erase, cold, edited]

theorem a_pending_cast_reads_the_space_after_a_native_write :
    Relation.ReflTransGen (ScheduledAlternatives.SourceStep (Instruction editEnv .ready (fun _ => editReads)))
      ⟨cold,[.cast site Bindings.empty,editor],[]⟩
      ⟨{warm with names := advanced},[.returnToParent site accepted],[]⟩ := by
  have write := ScheduledAlternatives.SourceStep.pop (waiting := [.cast site Bindings.empty]) (past := []) edits_the_type_space
  have close := ScheduledAlternatives.SourceStep.pop (waiting := [.cast site Bindings.empty]) (past := [])
    (Instruction.ordinaryDone (env := editEnv) (policy := .ready) (reads := fun _ => editReads) (before := warm) (label := label))
  have read := ScheduledAlternatives.SourceStep.pop (waiting := []) (past := [])
    (Instruction.cast (env := editEnv) (policy := .ready) (reads := fun _ => editReads) (site := site)
      (before := warm) (record := Bindings.empty) rfl entered edited_read)
  exact ((Relation.ReflTransGen.single write).tail close).tail read

theorem that_cast_cannot_use_the_old_failure_word (final : TypeReadSupply.Supply) :
    ¬editReads.ReadAt edited target [] Bindings.empty thread final [raw a,raw b] := by
  intro stale
  have same := (HEPullRawCast.read_unique edited_read stale).1
  have count := congrArg List.length same
  simp at count

#print axioms imported_diagnostics_run_newest_pending_first
#print axioms the_cast_runs_through_scope_and_ordinary_HE_to_publication
#print axioms static_parent_would_expose_the_name
#print axioms sibling_transfer_is_seen_by_the_older_return
#print axioms a_frozen_parent_would_drop_a_live_binding
#print axioms a_pending_cast_reads_the_space_after_a_native_write
#print axioms that_cast_cannot_use_the_old_failure_word

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawReturnControls
