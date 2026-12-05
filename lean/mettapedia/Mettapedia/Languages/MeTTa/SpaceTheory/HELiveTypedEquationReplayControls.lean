import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationReplay
import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEmptyEquationReplay
import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls

/-!
# Actual indexed equations, with and without a match

Two equal local bodies and one dependency body complete through the
receiver installed by the ordinary typed query. The empty index instead
issues one stopped return, whose readback preserves the invocation.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 1800

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationReplayControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session)
open HELiveRawBodies
open HERawEquationEntry (Call)
open HERawSpaceQuery (Dispatch Hit)
open HERawTypedPreparation (CastReads)
open HERawRangeContinuation (Args Resumption reached_readback_exact)
open HELiveRawPublicReports (word)
open IndexedSpaceQuery (ProfileRenamingOn)
open OrderedSpaceReads (Reader ReaderRenamingOn moduleReader readSources_related)
open RawBindingReconciliation (structural structural_renaming)
open RawBindingScopeExit (Schedule names)
open Spec.Eval (IsErrorRel NonGroundedCallRel)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (Policy)
open ScheduledAlternatives (EvalWork EvalAgenda SourceStep)
open TypeReadSupply (Supply)
open private base payload from Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawRangeDepthControls
open private before other caller earlier otherEarlier empty_exit requestedKeys
  from Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRangeCastScopeControls
open private reader related_reader p live keep_first keep_second external ground
  from Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls
open private view views from Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedSymbolReplyAgendaControls
open private limits from Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedRawCastControls
open private decode_installed_symbol from Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedReceiverSymbolRange

private abbrev State := Session Unit Nat
private def visible := ["old"]
private def call : Call := ⟨.expression .active [.symbol "closed-f"],Atom.atomType,[],[],[]⟩
private def rule (body : String) : Atom := .expression [.symbol "=",call.reduced.erase,.symbol body]
private def localRules := [rule "local",rule "local"]
private def dependencyRules := [rule "imported"]
private def selected (bodies : Bool) : Reader := if bodies then moduleReader (reader localRules) [reader dependencyRules]
  else moduleReader (reader []) []
private def env (bodies : Bool) : Environment Bool Unit :=
  { (base 0) with
    dispatch := { executable := fun _ => False, outcome := fun _ _ _ => False }
    equations := fun _ named => if named then selected bodies else selected false }
private def entered (bodies : Bool) := enterTypedEvalc (env bodies) caller true before visible call
private def entry := TypedReplyEntry.atInvocation before visible call
private def saved (bodies : Bool) := prepareTypedRange (payload true) (env bodies).rangeReturnToken before.names visible call
private def cursor (bodies : Bool) := (saved bodies).cursor call (payload true) entry.address
private def demand := ReturnDemand.ofCall call call.range
private def casts (depth : Nat) (context : Bool) : CastReads Unit :=
  CastReads.indexedAt (view context) () ⟨"type-match"⟩ external "result-type" ground 6 ⟨limits.orderedDepth,depth⟩
private abbrev machine (bodies : Bool) (depth : Nat) := machineInstruction (Parent := Nat) (env bodies) .ready (casts depth) 24

private theorem related (bodies : Bool) : ReaderRenamingOn p live structural structural 24 (selected bodies) (selected bodies) := by
  cases bodies with
  | false => exact fun _ _ growth _ _ request => readSources_related (.cons (related_reader [] p live) .nil) growth request
  | true => exact fun _ _ growth _ _ request =>
      readSources_related (.cons (related_reader localRules p live) (.cons (related_reader dependencyRules p live) .nil)) growth request

private theorem profile : ProfileRenamingOn p live structural structural := fun next _ => structural_renaming next
private theorem clean : ¬ IsErrorRel call.reduced.erase := by simp [call,Value.erase,IsErrorRel]
private theorem ordinary (bodies : Bool) : NonGroundedCallRel (env bodies).dispatch call.input.erase := by
  constructor
  · rintro ⟨_,_,_,unavailable⟩
    exact unavailable
  · cbv
private theorem keyKnown : requestedKeys ⊆ live := fun _ member => List.mem_cons_of_mem "authored" member

private def observed (bodies : Bool) := (env bodies).readEquation (entered bodies).state true 24 call
private def issued (bodies : Bool) : Supply := ((observed bodies).map Prod.snd).getD (entered bodies).state.names
private def reached (bodies : Bool) : State := {(entered bodies).state with names := issued bodies}
private def bodies : List Hit := match observed true with
  | some (.bodies _ first rest,_) => first :: rest
  | _ => []
private def localFirst : Hit := bodies[0]?.getD ⟨0,.symbol "unavailable",[]⟩
private def localSecond : Hit := bodies[1]?.getD ⟨0,.symbol "unavailable",[]⟩
private def imported : Hit := bodies[2]?.getD ⟨0,.symbol "unavailable",[]⟩
private def picked : Dispatch := .bodies call.range localFirst [localSecond,imported]
private theorem body_read : observed true = some (picked,issued true) := by cbv
private theorem empty_read : observed false = some (.unchanged (call.reduced,call.frame),issued false) := by cbv

private def resumption (present : Bool) (label : String) : Resumption :=
  ⟨symbolicReturnArgs call (payload true) label,(saved present).allocation.names.returned,(env present).rangeReturnToken⟩
private def armed (state : State) (label : String) :=
  let resumed := resumption true label
  let scope := (saved true).saved.scope
  prepareRangeCheck (entered true).site resumed (resumed.layout scope scope) [] state
private def retirement (hit : Hit) : Schedule :=
  let used := names hit.frame
  { exposeOrder := used, removals := used.map (fun name => ⟨name,used⟩) }
private def report (label : String) : Answer := .raw (.symbol label,[])

private theorem run_body (state : State) (hit : Hit) (label : String) (isSymbol : hit.result = .symbol label)
    (atScope : state.sharedScopes[entry.address]? = some (saved true).saved.scope)
    (atCaller : (entered true).site.visible state = some visible)
    (projects : (cursor true).Exits state.sharedScopes hit.frame (retirement hit) (.symbol label) (.symbol label) [])
    (continues : (resumption true label).args.shortcut = none)
    (fixed : (armed state label).1.readback.all (fun action => action.fixes? (.symbol label) []) = true) :
    EvalWork (machine true limits.sourceDepth) state
      (EmittedReply.job (entered true).site call (entered true).receiver (.inr hit)) [report label] (armed state label).2 := by
  have symbol : (EmittedReply.value (.inr hit)) = .symbol label := isSymbol
  apply (EmittedReply.symbol_job_iff symbol).mpr
  apply (completed_range_arrival_iff (cursor := cursor true) (saved := (saved true).saved) (address := entry.address) rfl rfl).mpr
  refine ⟨retirement hit,.symbol label,[],.rangeCheck (entered true).site demand (armed state label).1 [],
    (armed state label).2,projects,?_,?_⟩
  · refine resume_range_exact.mpr ⟨resumption true label,_,reached_readback_exact.mpr ⟨_,atScope,?_,rfl⟩,rfl,?_⟩
    · exact decode_installed_symbol call (payload true) (env true).rangeReturnToken before.names visible label
    · exact prepare_checked_range continues
  · have guard : (armed state label).1.guard (env true).maxStackDepth = .enter := rfl
    have deliver : HERawInvocationSyntax.mettaEntryAction Policy.ready.reentry (armed state label).1.args.received.status
        (armed state label).1.args.received.erase (armed state label).1.args.range.erase = .deliver := by
      change HERawInvocationSyntax.mettaEntryAction _ _ _ (Value.ofAtom Atom.atomType).erase = .deliver
      rw [Value.erase_ofAtom]
      exact HERawInvocationSyntax.metta_atom_demand ..
    apply (completed_checked_delivery_iff guard deliver).mpr
    exact (completed_range_publication_iff (source := (.symbol label,[]))).mpr
      ⟨(.symbol label,[]),visible,⟨[],[]⟩,.symbol label,[],HERawRangeContinuation.readback_of_fixed_word fixed,
        atCaller,empty_exit _ _,rfl,rfl⟩

private def once := (armed (reached true) "imported").2
private def twice := (armed once "local").2
private def final := (armed twice "local").2
private def orderedReports : List Answer := [report "imported",report "local",report "local"]

private theorem run_imported : EvalWork (machine true limits.sourceDepth) (reached true)
    (EmittedReply.job (entered true).site call (entered true).receiver (.inr imported)) [report "imported"] once :=
  run_body (reached true) imported "imported" (by cbv) rfl rfl
  ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)) (by cbv) (by cbv)
private theorem run_second_local : EvalWork (machine true limits.sourceDepth) once
    (EmittedReply.job (entered true).site call (entered true).receiver (.inr localSecond)) [report "local"] twice :=
  run_body once localSecond "local" (by cbv) rfl rfl
  ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)) (by cbv) (by cbv)
private theorem run_first_local : EvalWork (machine true limits.sourceDepth) twice
    (EmittedReply.job (entered true).site call (entered true).receiver (.inr localFirst)) [report "local"] final :=
  run_body twice localFirst "local" (by cbv) rfl rfl
  ((RawBindingScopeExit.exit_exact ..).mpr (by cbv)) (by cbv) (by cbv)

private theorem finish_bodies : EvalAgenda (machine true limits.sourceDepth) (reached true)
    (equationPendingWord (entered true).site call (entered true).receiver picked).reverse orderedReports final :=
  .cons run_imported (.cons run_second_local (.cons run_first_local (.empty final)))

private theorem admitted (hit : Hit) (issuedHit : hit ∈ localFirst :: [localSecond,imported]) :
    startsFunction hit.result = false ∧ entry.symbolicReentry (env true) .ready (entered true).site (.inr hit) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at issuedHit
  rcases issuedHit with rfl | rfl | rfl
  · exact ⟨by cbv,entry.symbolicReentry_of_symbol (env true) .ready (entered true).site (.inr localFirst) (subject := "local") (by cbv)⟩
  · exact ⟨by cbv,entry.symbolicReentry_of_symbol (env true) .ready (entered true).site (.inr localSecond) (subject := "local") (by cbv)⟩
  · exact ⟨by cbv,entry.symbolicReentry_of_symbol (env true) .ready (entered true).site (.inr imported) (subject := "imported") (by cbv)⟩

theorem the_local_duplicates_and_imported_body_replay_from_dispatch :
    Relation.ReflTransGen (SourceStep (machine true limits.sourceDepth))
      ⟨before,[.ordinary (.invoke caller call .typed (.named true))],earlier⟩ ⟨final,[],earlier ++ orderedReports⟩ ∧
    ∃ (q : Equiv.Perm String) (required : Nat) (otherLast : State),
      ∀ depth, required ≤ depth → ∃ replies, Relation.ReflTransGen (SourceStep (machine true depth))
        ⟨other,[.ordinary (.invoke caller (call.rename p) .typed (.named true))],otherEarlier⟩
        ⟨otherLast,[],otherEarlier ++ replies⟩ ∧
        word .ready (requestedKeys.map p) replies = (word .ready requestedKeys orderedReports).map (HECanonicalReports.renameReport q) := by
  obtain ⟨q,_,required,otherLast,_,_,left,right⟩ :=
    paired_typed_equation_replay (env true) .ready 24 view ⟨"type-match"⟩ external "result-type" "result-type" ground 6 limits
      caller caller (.named true) (.named true) before other call localFirst [localSecond,imported] (issued true)
      p live visible requestedKeys [] [] earlier otherEarlier clean (ordinary true) (by cbv) (fun _ => Iff.rfl) rfl (by cbv) rfl rfl
      keep_first keep_second rfl (fun _ absent => by cases absent) keyKnown views profile (related true) body_read admitted finish_bodies
  exact ⟨left,q,required,otherLast,right⟩

private def sentinel : Value := .ofAtom Atom.notReducible
private def emptyReports : List Answer := [.raw (call.reduced,[])]
private def stoppedResumption := resumption false "NotReducible"
private def stoppedWord := let scope := (saved false).saved.scope
  (stoppedResumption.layout scope scope).shortcutWord

private theorem finish_empty : EvalWork (machine false 0) (reached false)
    (.ordinary (receiveProduced (entered false).site demand sentinel [] (entered false).receiver)) emptyReports (reached false) := by
  apply (completed_range_arrival_iff (cursor := cursor false) (saved := (saved false).saved) (address := entry.address) rfl rfl).mpr
  refine ⟨⟨[],[]⟩,sentinel,[],.rangeReadback (entered false).site stoppedWord call.reduced [],
    reached false,empty_exit _ _,?_,?_⟩
  · exact resume_range_exact.mpr
      ⟨stoppedResumption,_,reached_readback_exact.mpr ⟨(saved false).saved.scope,rfl,by cbv,rfl⟩,rfl,prepare_stopped_range (by cbv)⟩
  · exact (completed_range_publication_iff (source := (call.reduced,[]))).mpr
      ⟨(call.reduced,[]),visible,⟨[],[]⟩,call.reduced,[],HERawRangeContinuation.readback_of_fixed_word (by cbv),
        rfl,empty_exit _ _,rfl,rfl⟩

theorem a_completed_empty_lookup_returns_the_invocation_without_changing_the_issued_supply :
    Relation.ReflTransGen (SourceStep (machine false 0))
      ⟨before,[.ordinary (.invoke caller call .typed (.named true))],earlier⟩ ⟨reached false,[],earlier ++ emptyReports⟩ ∧
    ∃ (q : Equiv.Perm String) (otherIssued : Supply) (replies : List Answer),
      (∀ depth, Relation.ReflTransGen (SourceStep (machine false depth))
        ⟨other,[.ordinary (.invoke caller (call.rename p) .typed (.named true))],otherEarlier⟩
        ⟨{(enterTypedEvalc (env false) caller true other (visible.map p) (call.rename p)).state with names := otherIssued},
          [],otherEarlier ++ replies⟩) ∧
      word .ready (requestedKeys.map p) replies = (word .ready requestedKeys emptyReports).map (HECanonicalReports.renameReport q) := by
  obtain ⟨q,_,otherIssued,replies,_,_,_,_,left,right,readout⟩ :=
    paired_typed_empty_equation_replay (env false) .ready (casts 0) 24 caller caller (.named true) (.named true) before other
      call (issued false) p live visible requestedKeys [] [] earlier otherEarlier clean (ordinary false) (by cbv) (fun _ => Iff.rfl)
      rfl (by cbv) rfl rfl keep_first keep_second rfl (fun _ absent => by cases absent) keyKnown profile (related false)
      empty_read finish_empty
  exact ⟨left,q,otherIssued,replies,(fun depth => right (casts depth)),readout⟩

#print axioms the_local_duplicates_and_imported_body_replay_from_dispatch
#print axioms a_completed_empty_lookup_returns_the_invocation_without_changing_the_issued_supply

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationReplayControls
