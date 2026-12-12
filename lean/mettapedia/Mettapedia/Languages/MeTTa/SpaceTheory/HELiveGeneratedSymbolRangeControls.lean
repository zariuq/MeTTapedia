module

-- Decimal names unfolded when `cbv` decides the fixtures
import all Init.Data.Repr
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveGeneratedSymbolRange
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls

/-!
# A function value decodes, installs, and completes its range check

A name gained at the live address belongs to the saved function
readback, not to the check's inner scope. The indexed casts then run
from the supplies produced by the actual private allocation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 1800

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveGeneratedSymbolRangeControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Mettapedia.Machines.ReadOnlyQuery (run)
open HELiveRawReturns (Session)
open HELiveRawBodies
open HERawRangeContinuation (Resumption ReturnAction chain evalOperand resumeResumption allocateCheck reached_readback_exact)
open HERawFunctionFrames (Chain Cursor)
open HERawTypedPreparation (CastReads)
open HELiveRawPublicReports (RenamedAnswer RawWordSupported canonicalWord canonical_word_append_after_extension)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open RawBindingScopeExit (renameFrame)
open IndexedSpaceQuery (NameExtension)
open MachineReports.UpToRenaming (Fixes)
open TypeReadSupply (Supply)
open ScheduledAlternatives (EvalWork EvalAgenda SourceStep)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls (base payload)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls (view views subject ground external p live keep_first keep_second)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls (limits)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls (before other caller atContext reads scheduled demand empty_record empty_exit earlierRaw earlier otherEarlier authored requestedKeys diagnosticType)

abbrev State := Session Unit Nat
protected abbrev machine := scheduled limits.sourceDepth
def call : HERawEquationEntry.Call := ⟨.var "authored",.symbol "NoCompatibleType",[],["old"],[]⟩
def token := (base 0).rangeReturnToken
def saved : Chain := chain ⟨"delivery","returned"⟩ call (payload true) token ["old"]
def reached := saved.scope ++ ["arrived"]
def left : State := {before with sharedScopes := [reached]}
def right : State := {other with sharedScopes := left.sharedScopes.map (List.map p)}
protected def cursor : Cursor := ⟨evalOperand call (payload true),saved.scope,[],.rangeResult saved 0⟩
def value : Value := .ofAtom subject
def resumed : Resumption := ⟨⟨call.reduced,value,.ofAtom call.range,payload true⟩,"returned",token⟩
protected def layout := resumed.layout saved.scope reached
protected def armed := prepareRangeCheck caller resumed HELiveGeneratedSymbolRangeControls.layout [] left

theorem the_live_scope_name_is_protected_even_outside_the_inner_check_scope :
    HELiveGeneratedSymbolRangeControls.armed.1.scope.contains "arrived" = false ∧
    HELiveGeneratedSymbolRangeControls.armed.1.readback.any (fun instruction => instruction.names.contains "arrived") = true ∧
    HELiveGeneratedSymbolRangeControls.armed.2.names.used.contains "arrived" = true :=
  ⟨by cbv,by cbv,by cbv⟩

theorem the_two_real_installations_allocate_different_private_names :
    let a := allocateCheck left.names HELiveGeneratedSymbolRangeControls.layout []
    let b := allocateCheck right.names
      ((resumed.rename p).layout (saved.scope.map p) (reached.map p)) []
    (a.binder == b.binder) = false := by cbv

def request := rangeCastRequest HELiveGeneratedSymbolRangeControls.armed.1 demand Bindings.empty
def service := HERawInferenceFamilies.indexedAt view ⟨"type-match"⟩ external "result-type" ground 6
def observed := (run view.read (HEPullRawCast.plan service limits request 30 HELiveGeneratedSymbolRangeControls.armed.2.names)).answer
def rejected : List Atom := match observed.1 with
  | .decided (.exhausted types) => types
  | _ => []
def castWord := HEPullRawCast.reports request (.exhausted rejected)
def report (raw : HEPullRawCast.Result) : Answer := .raw (raw.1,[])
def reports := castWord.reverse.map report
def final : State := {HELiveGeneratedSymbolRangeControls.armed.2 with names := observed.2}

private theorem exhausted : observed.1 = .decided (.exhausted rejected) := by cbv

private theorem read : (reads limits.sourceDepth caller.typeContext).Casts HELiveGeneratedSymbolRangeControls.armed.2.ambient request HELiveGeneratedSymbolRangeControls.armed.2.names observed.2 castWord := by
  apply (CastReads.casts_exact ..).mpr
  exact (HEPullRawCast.read_exact view.read service limits request HELiveGeneratedSymbolRangeControls.armed.2.names observed.2 castWord).mpr
    ⟨30,.exhausted rejected,Prod.ext exhausted rfl,rfl⟩

private theorem record_empty (raw : HEPullRawCast.Result) (mem : raw ∈ castWord) : raw.2 = Bindings.empty := by
  change raw ∈ rejected.map (fun actual =>
    (Value.ofAtom (mkError request.original.erase (.badType request.expected actual)),request.before)) at mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  rfl

private theorem generated_instructions_are_fresh_for_the_observed_word :
    castWord.all (fun raw => HELiveGeneratedSymbolRangeControls.armed.1.readback.all (fun action => action.fixes? raw.1 [])) = true := by cbv

private theorem returns_word (raw : HEPullRawCast.Result) (offered : raw ∈ castWord) :
    EvalWork HELiveGeneratedSymbolRangeControls.machine final (.ordinary (.castReturn (caller.withSavedScope HELiveGeneratedSymbolRangeControls.armed.1.scope) raw (.range caller HELiveGeneratedSymbolRangeControls.armed.1.readback)))
      [report raw] final := by
  have shape := record_empty raw offered ▸ empty_record
  have readback := HERawRangeContinuation.readback_of_fixed_word
    (List.all_eq_true.mp generated_instructions_are_fresh_for_the_observed_word raw offered)
  apply (completed_range_cast_reply_iff (range := HELiveGeneratedSymbolRangeControls.armed.1) (site := caller)).mpr
  refine ⟨[],⟨[],[]⟩,raw.1,[],shape,empty_exit _ _,?_⟩
  exact (completed_range_publication_iff (site := caller) (word := HELiveGeneratedSymbolRangeControls.armed.1.readback) (source := (raw.1,[]))).mpr
    ⟨(raw.1,[]),["old"],⟨[],[]⟩,raw.1,[],readback,rfl,empty_exit _ _,rfl,rfl⟩

private theorem runs_order (order : List HEPullRawCast.Result) (all : order ⊆ castWord) :
    EvalAgenda HELiveGeneratedSymbolRangeControls.machine final (castReplyAgenda caller HELiveGeneratedSymbolRangeControls.armed.1 order) (order.map report) final := by
  induction order with
  | nil => exact .empty _
  | cons raw tail ih =>
    exact .cons (returns_word raw (all List.mem_cons_self)) (ih fun _ mem => all (List.mem_cons_of_mem _ mem))

private theorem chooses : HERawInvocationSyntax.mettaEntryAction Policy.ready.reentry resumed.args.received.status
    resumed.args.received.erase resumed.args.range.erase = .cast := by cbv

private theorem checked_run : EvalWork HELiveGeneratedSymbolRangeControls.machine HELiveGeneratedSymbolRangeControls.armed.2 (.ordinary (.rangeCheck caller demand HELiveGeneratedSymbolRangeControls.armed.1 [])) reports final := by
  have enter : HELiveGeneratedSymbolRangeControls.armed.1.afterGuard (base 0).maxStackDepth caller demand [] = some (HELiveGeneratedSymbolRangeControls.armed.1.enter caller demand []) :=
    pending_range_unbounded ..
  apply (completed_range_after_guard enter).mpr
  exact (completed_range_cast_iff chooses).mpr
    ⟨Bindings.empty,observed.2,castWord,empty_record,read,runs_order castWord.reverse (fun _ mem => List.mem_reverse.mp mem)⟩

private theorem outer_known : (caller.visible left).toList.flatten ⊆ live := by
  have names : (caller.visible left).toList.flatten = ["old"] := by cbv
  rw [names]
  exact fun _ seen => List.mem_cons_of_mem "authored" seen

private theorem demand_known : demand.names ⊆ live := by
  have names : demand.names = ["authored","authored"] := by cbv
  rw [names]
  intro name mem
  have same : name = "authored" := by simpa using mem
  subst name
  exact List.mem_cons_self

private theorem exit_at_address : HELiveGeneratedSymbolRangeControls.cursor.Exits left.sharedScopes [] ⟨[],[]⟩ value value [] := empty_exit reached value

theorem the_generated_range_appends_canonical_reports_under_both_name_extensions :
    EvalWork HELiveGeneratedSymbolRangeControls.machine left (.ordinary (.functionValue caller demand HELiveGeneratedSymbolRangeControls.cursor value [])) reports final ∧
    reports.map diagnosticType = [some "Imported",some "Local",some "Root"] ∧
    ∃ (q : Equiv.Perm String) (outgoing : List String) (required : Nat) (otherIssued : Supply),
      NameExtension p live q outgoing ∧ outgoing.map q ⊆ otherIssued.used ∧ RawWordSupported outgoing reports ∧
      ∀ depth, required ≤ depth → ∃ replies, List.Forall₂ (RenamedAnswer q) reports replies ∧
        Relation.ReflTransGen (SourceStep (scheduled depth))
          ⟨right,[.ordinary (.functionValue caller (demand.rename p) (HELiveGeneratedSymbolRangeControls.cursor.rename p) (value.rename p) (renameFrame p []))],
            otherEarlier⟩
          ⟨{right with names := otherIssued},[],otherEarlier ++ replies⟩ ∧
        canonicalWord .ready authored (requestedKeys.map p) (otherEarlier ++ replies) =
          canonicalWord .ready authored requestedKeys (earlier ++ reports) := by
  obtain ⟨ran,q,outgoing,required,_,otherIssued,extension,_,supplied,_,supported,rightRun⟩ :=
    completed_generated_symbol_range_related (env := base 0) (otherEnv := base 0) (policy := .ready) (bounds := 0)
      (cursor := HELiveGeneratedSymbolRangeControls.cursor) (saved := saved) (address := 0) (value := value) (projected := value)
      (frame := []) (kept := []) (schedule := ⟨[],[]⟩) (first := left) (firstEnd := final) (second := right) (reports := reports)
      atContext ⟨"type-match"⟩ external "result-type" "result-type" ground 6 limits p live "task" caller caller demand
      views rfl rfl rfl rfl keep_first keep_second (by cbv) outer_known demand_known rfl rfl exit_at_address
      reached resumed rfl (by cbv) rfl (by cbv) (by cbv) chooses (by cbv) checked_run
  refine ⟨ran,by cbv,q,outgoing,required,otherIssued,extension,supplied,supported,?_⟩
  intro depth enough
  obtain ⟨replies,ranRight,related⟩ := rightRun depth enough
  refine ⟨replies,related,ranRight.to_source_run [] otherEarlier,?_⟩
  have fixed : Fixes (↑authored.toFinset : Set String) p := by
    intro name member
    have same : name = "authored" := by simpa [authored] using member
    subst name
    cbv
  have authoredLive : authored ⊆ live := fun _ member => List.mem_append_left ["old"] member
  have keysLive : requestedKeys ⊆ live := fun _ member => List.mem_cons_of_mem "authored" member
  have readout : HECanonicalReports.traceNames
      ((HELiveRawPublicReports.word .ready requestedKeys earlier).map fun prior => [prior]) ⊆ live := by
    have mentions : HECanonicalReports.traceNames
        ((HELiveRawPublicReports.word .ready requestedKeys earlier).map fun prior => [prior]) = ["old","old","old"] := by cbv
    rw [mentions]
    intro name member
    have same : name = "old" := by simpa using member
    subst name
    exact List.mem_cons_of_mem "authored" List.mem_cons_self
  have previous : List.Forall₂ (RenamedAnswer p) earlier otherEarlier :=
    .cons (.raw ⟨rfl,RawBindingScopeExit.graph_reads_renamed p earlierRaw.2⟩) .nil
  exact canonical_word_append_after_extension .ready authored requestedKeys extension fixed authoredLive keysLive readout previous related

def lost : State := {left with sharedScopes := []}

theorem a_saved_template_does_not_replace_the_missing_live_address {answers : List Answer} {after : State} :
    ¬ EvalWork HELiveGeneratedSymbolRangeControls.machine lost (.ordinary (.functionValue caller demand HELiveGeneratedSymbolRangeControls.cursor value [])) answers after := by
  intro ran
  obtain ⟨_,_,_,_,_,_,opened,_⟩ := (completed_range_arrival_iff (saved := saved) (address := 0) rfl rfl).mp ran
  obtain ⟨_,_,readback,_,_⟩ := resume_range_exact.mp opened
  obtain ⟨seen,available,_,_⟩ := reached_readback_exact.mp readback
  have missing : lost.sharedScopes[0]? = none := rfl
  rw [missing] at available
  cases available

#print axioms the_live_scope_name_is_protected_even_outside_the_inner_check_scope
#print axioms the_two_real_installations_allocate_different_private_names
#print axioms the_generated_range_appends_canonical_reports_under_both_name_extensions
#print axioms a_saved_template_does_not_replace_the_missing_live_address

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveGeneratedSymbolRangeControls
