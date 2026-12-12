module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatch
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationDispatchRenamingControls
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls

/-!
# Local and imported equations below a typed receiver

The named space supplies two indistinguishable local bodies and one
imported body. Both local occurrences must remain in the queue. An
unavailable dependency is separate from the completed empty reader.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 1800

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawTypedPreparation (CastReads)
open HERawSpaceQuery (Dispatch)
open OrderedSpaceReads (Reader ReaderRenamingOn editedReader editedReader_renaming moduleReader readSources_related supportOrder_renaming)
open IndexedSpaceQuery (NameExtension ProfileRenamingOn RelatedQueryWord)
open RawBindingReconciliation (structural structural_renaming)
open RawBindingNarrowing (supportOrder)
open Spec.Eval (SelectedTypePolicy IsErrorRel NonGroundedCallRel)
open Spec.Eval.Entry (Value)
open Spec.Eval.Completed (scopedLookup)
open HERawInvocationSyntax (refusesQuery)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open ScheduledAlternatives (SourceStep)
open Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery.DispatchRenamingControls (capabilities localSpace importedSpace own imported call visible expected reportDecision comparisonDepth firstSupply)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEIndexedSubtypeCursorControls (view ground external)

inductive LookupMode where
  | ordered
  | blocked
  | empty

protected def emptyReader : Reader := editedReader capabilities .empty supportOrder
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (emptyReader)
protected def unavailable : Reader := fun _ _ _ => none
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (unavailable)
protected def selectedReader : LookupMode → Reader
  | .ordered => moduleReader own [imported]
  | .blocked => moduleReader own [unavailable]
  | .empty => moduleReader emptyReader []
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (selectedReader)

protected def env (mode : LookupMode) : Environment Bool Unit where
  view := fun _ _ => Space.empty
  services := {
    contextPayload := fun named => .custom "Space" (if named then "named" else "current")
    nativeCall := fun _ _ _ _ _ _ _ _ => False }
  dispatch := { executable := fun _ => False, outcome := fun _ _ _ => False }
  lookup := scopedLookup
  equations := fun _ named => if named then selectedReader mode else emptyReader
  classes := fun _ _ => structural
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (env)

protected def casts (_ : Bool) : CastReads Unit := CastReads.indexedAt (fun _ => view) ()
  ⟨"type-match"⟩ external "annotation" ground 8 ⟨8,8⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (casts)
protected def signature : SelectedTypePolicy := ⟨.expression [.symbol "->",call.range],[],call.range,rfl⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (signature)
protected def site : Site Bool Nat :=
  ⟨0,.head ⟨⟨[],[],.active,.symbol "f",[],call.range⟩,signature⟩,false,[],[],none,none⟩
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (site)
protected def p : Equiv.Perm String := Equiv.swap "visible" "moved-visible"
protected def first : Session Unit Nat :=
  {ambient := (), names := firstSupply, parentScope := fun _ => some visible, sharedScopes := [visible]}
protected def second : Session Unit Nat :=
  {ambient := (), names := ⟨visible.map HELiveTypedEquationDispatchControls.p,19⟩, parentScope := fun _ => some (visible.map HELiveTypedEquationDispatchControls.p), sharedScopes := [visible.map HELiveTypedEquationDispatchControls.p]}
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (second)
protected def a (mode : LookupMode) := enterTypedEvalc (env mode) site true HELiveTypedEquationDispatchControls.first visible call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (a)
protected def b (mode : LookupMode) := enterTypedEvalc (env mode) site true second (visible.map HELiveTypedEquationDispatchControls.p) (call.rename HELiveTypedEquationDispatchControls.p)
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (b)
protected def earlier : List Answer := [.raw (.var "visible",[])]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (earlier)
protected def otherEarlier : List Answer := [.raw (.var "moved-visible",[])]
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (otherEarlier)
protected abbrev machine (mode : LookupMode) := machineInstruction (Parent := Nat) (env mode) .ready casts comparisonDepth
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (machine)

private theorem coherent_profile : ProfileRenamingOn HELiveTypedEquationDispatchControls.p visible structural structural := fun rename _ => structural_renaming rename
private theorem coherent_index (snapshot : IndexedSpaceEdits.Snapshot) :
    ReaderRenamingOn HELiveTypedEquationDispatchControls.p visible structural structural comparisonDepth
      (editedReader capabilities snapshot supportOrder) (editedReader capabilities snapshot supportOrder) :=
  editedReader_renaming coherent_profile comparisonDepth capabilities snapshot (supportOrder_renaming _ _)
private theorem coherent_unavailable : ReaderRenamingOn HELiveTypedEquationDispatchControls.p visible structural structural comparisonDepth unavailable unavailable :=
  fun rename names _ _ _ _ => ⟨rename,names,.refl _ _,.unfinished⟩

private theorem readers (mode : LookupMode) : ReaderRenamingOn HELiveTypedEquationDispatchControls.p visible structural structural comparisonDepth
    (selectedReader mode) (selectedReader mode) := by
  cases mode with
  | ordered => exact fun _ _ growth _ _ request =>
      readSources_related (.cons (coherent_index localSpace) (.cons (coherent_index importedSpace) .nil)) growth request
  | blocked => exact fun _ _ growth _ _ request =>
      readSources_related (.cons (coherent_index localSpace) (.cons coherent_unavailable .nil)) growth request
  | empty => exact fun _ _ growth _ _ request =>
      readSources_related (.cons (coherent_index .empty) .nil) growth request

private theorem clean : ¬IsErrorRel call.reduced.erase := by simp [call,Value.erase,IsErrorRel]
private theorem ordinary (mode : LookupMode) : NonGroundedCallRel (env mode).dispatch call.input.erase := by
  constructor
  · rintro ⟨operator,arguments,shaped,executable⟩
    exact executable
  · cbv
private theorem permits_query : refusesQuery call.input.erase = false := by cbv
private theorem covered : visible ⊆ HELiveTypedEquationDispatchControls.first.names.used := fun _ seen => List.mem_cons_of_mem _ seen
private theorem old_scopes : HELiveTypedEquationDispatchControls.first.sharedScopes.flatten ⊆ visible := by simp [HELiveTypedEquationDispatchControls.first]

protected def observed := (env .ordered).readEquation (a .ordered).state true comparisonDepth call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (observed)
protected def decision : Dispatch := (observed.map Prod.fst).getD (.unchanged (call.reduced,call.frame))
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (decision)
protected def issued : Supply := (observed.map Prod.snd).getD firstSupply
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (issued)
private theorem actual : observed = some (decision,issued) := by cbv
private theorem plain : hasOfferedFunction (opened (a .ordered).site call (a .ordered).receiver decision) = false := by cbv

theorem the_ordinary_typed_query_keeps_local_duplicates_before_the_import :
    reportDecision decision = some expected ∧ ∃ (next : Equiv.Perm String) (otherIssued : Supply),
      next "visible" = "moved-visible" ∧ (b .ordered).receiver = (a .ordered).receiver.rename next ∧
      SourceStep (machine .ordered)
        ⟨HELiveTypedEquationDispatchControls.first,[.ordinary (.invoke site call .typed (.named true))],earlier⟩
        ⟨{(a .ordered).state with names := issued},equationPendingWord (a .ordered).site call (a .ordered).receiver decision,earlier⟩ ∧
      SourceStep (machine .ordered)
        ⟨second,[.ordinary (.invoke site (call.rename HELiveTypedEquationDispatchControls.p) .typed (.named true))],otherEarlier⟩
        ⟨{(b .ordered).state with names := otherIssued},equationPendingWord (b .ordered).site (call.rename HELiveTypedEquationDispatchControls.p)
          (b .ordered).receiver (decision.rename next),otherEarlier⟩ := by
  refine ⟨by cbv,?_⟩
  obtain ⟨next,names,otherIssued,growth,receiver,_,_,_,_,_,_,left,right⟩ :=
    paired_typed_equation_dispatch (Parent := Nat) (env .ordered) .ready casts comparisonDepth site site
      (.named true) (.named true) HELiveTypedEquationDispatchControls.first second call HELiveTypedEquationDispatchControls.p visible visible decision issued [] [] earlier otherEarlier
      clean (ordinary .ordered) permits_query (fun _ => Iff.rfl) rfl rfl rfl covered (fun _ seen => seen) rfl old_scopes
      coherent_profile (readers .ordered) actual plain
  exact ⟨next,otherIssued,(growth.agrees "visible" (List.mem_append_left _ List.mem_cons_self)).trans (by cbv),receiver,left,right casts⟩

theorem a_missing_dependency_stays_unfinished_after_both_typed_entries :
    (env .blocked).readEquation (a .blocked).state true comparisonDepth call = none ∧
    (env .blocked).readEquation (b .blocked).state true comparisonDepth (call.rename HELiveTypedEquationDispatchControls.p) = none := by
  have missing : (env .blocked).readEquation (a .blocked).state true comparisonDepth call = none := by cbv
  obtain ⟨next,names,growth,receiver,shared,_,_,answer⟩ := paired_typed_equation_lookup (env .blocked) site site true true
    HELiveTypedEquationDispatchControls.first second HELiveTypedEquationDispatchControls.p visible visible call comparisonDepth rfl covered (fun _ seen => seen) rfl old_scopes coherent_profile (readers .blocked)
  change RelatedQueryWord HERawSpaceQuery.dispatchCoordinates next names
    ((env .blocked).readEquation (a .blocked).state true comparisonDepth call)
    ((env .blocked).readEquation (b .blocked).state true comparisonDepth (call.rename HELiveTypedEquationDispatchControls.p)) at answer
  rw [missing] at answer
  generalize reached : (env .blocked).readEquation (b .blocked).state true comparisonDepth (call.rename HELiveTypedEquationDispatchControls.p) = out at answer
  cases answer with
  | unfinished => exact ⟨missing,rfl⟩

private def rejected : Dispatch := .unchanged (call.reduced,call.frame)
protected def emptyRead := (env .empty).readEquation (a .empty).state true comparisonDepth call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (emptyRead)
protected def emptyIssued : Supply := (emptyRead.map Prod.snd).getD firstSupply
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (emptyIssued)
protected def emptyFrame := prepareTypedRange ((env .empty).services.contextPayload true) (env .empty).rangeReturnToken
  HELiveTypedEquationDispatchControls.first.names visible call
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (emptyFrame)
protected def emptyCursor := emptyFrame.cursor call ((env .empty).services.contextPayload true) HELiveTypedEquationDispatchControls.first.sharedScopes.length
open Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls (emptyCursor)

theorem a_completed_empty_query_queues_the_generated_not_reducible_return :
    SourceStep (machine .empty) ⟨HELiveTypedEquationDispatchControls.first,[.ordinary (.invoke site call .typed (.named true))],earlier⟩
      ⟨{(a .empty).state with names := emptyIssued},
        [.ordinary (.functionValue (a .empty).site (ReturnDemand.ofCall call call.range) emptyCursor
          (.ofAtom Atom.notReducible) call.frame)],earlier⟩ :=
  typed_plain_equation_word_step (env .empty) .ready casts comparisonDepth site (.named true) HELiveTypedEquationDispatchControls.first visible call
    rejected emptyIssued [] earlier clean (ordinary .empty) permits_query rfl (by cbv) (by cbv)

#print axioms the_ordinary_typed_query_keeps_local_duplicates_before_the_import
#print axioms a_missing_dependency_stays_unfinished_after_both_typed_entries
#print axioms a_completed_empty_query_queues_the_generated_not_reducible_return

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveTypedEquationDispatchControls
