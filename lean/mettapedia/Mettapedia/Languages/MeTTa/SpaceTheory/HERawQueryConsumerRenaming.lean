module

public import Mettapedia.Languages.MeTTa.HE.RawBindingTransitionRenaming
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawUnify
public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawPublicReports

@[expose] public section

/-!
# Coherent renaming through indexed offers and their consumers

The suffix merge of the space query and the caller's merge are
separate operations. Both transport actual occurrence words, not
sets of frames. The equation caller also transports the output read
and its own rejection of looping merges.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

open RawBindingScopeExit (renameFrame)
open RawBindingReconciliation

def renameCandidate (p : Equiv.Perm String) (candidate : Candidate) : Candidate :=
  (candidate.1,renameFrame p candidate.2)

theorem tagMatches_renamed (p : Equiv.Perm String) (position : Nat) (word : List RawBindingScopeExit.Frame) :
    tagMatches position (renameWord p word) = (tagMatches position word).map (renameCandidate p) := by
  change (nonLooping (renameWord p word)).map (position, ·) =
    ((nonLooping word).map (position, ·)).map (renameCandidate p)
  rw [nonLooping_renamed]
  simp only [renameWord,List.map_map,Function.comp_def,renameCandidate]

theorem mergeSuffix_transports {p : Equiv.Perm String} {readFirst readSecond : Request → Reply}
    (reads : ReadRenaming p readFirst readSecond) (front : List RawBindingScopeExit.Frame)
    (suffix : List Candidate) :
    Transports p readFirst readSecond (Option.map (List.map (renameCandidate p)))
      (mergeSuffix front suffix) (mergeSuffix (renameWord p front) (suffix.map (renameCandidate p))) := by
  unfold mergeSuffix
  apply traverse_transports suffix (renameCandidate p) (renameCandidate p)
  intro candidate
  rcases candidate with ⟨position,later⟩
  apply traverse_transports front (renameFrame p) (renameCandidate p)
  intro prior
  apply (ask_transports reads (.merge prior later)).map
  intro reply
  cases reply with
  | none => rfl
  | some word => exact congrArg some (tagMatches_renamed p position word).symm

#print axioms mergeSuffix_transports

end Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry

open Mettapedia.Languages.MeTTa.HE
open Spec.Type.RuntimeRefinement (renameTypeVars)
open RawBindingScopeExit (renameFrame graph_reads_renamed)

def Call.rename (p : Equiv.Perm String) (call : Call) : Call :=
  ⟨call.reduced.rename p,renameTypeVars p call.range,call.live.map (renameTypeVars p),
    call.scope.map p,renameFrame p call.frame⟩

theorem Call.input_renamed (p : Equiv.Perm String) (call : Call) :
    (call.rename p).input = call.input.rename p :=
  RawBindingReadout.materialize_renames_value p (graph_reads_renamed p call.frame) call.reduced

#print axioms Call.input_renamed

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery

open Mettapedia.Languages.MeTTa.HE
open Spec.Type.RuntimeRefinement (renameTypeVars)
open RawBindingReconciliation
open RawBindingScopeExit (Frame graph renameFrame graph_reads_renamed)
open OrderedSpaceReads (Offer QueryTarget)
open HERawEquationEntry (Call)

def renameOffer (p : Equiv.Perm String) (offered : Offer) : Offer :=
  ⟨offered.position,renameFrame p offered.frame⟩

def Hit.rename (p : Equiv.Perm String) (hit : Hit) : Hit :=
  ⟨hit.position,hit.result.rename p,renameFrame p hit.frame⟩

theorem finish_renamed (p : Equiv.Perm String) (output : String) (position : Nat) (frame : Frame) :
    finish (p output) position (renameFrame p frame) = (finish output position frame).map (Hit.rename p) := by
  have read := RawBindingReadout.resolve_renames_reply p (graph_reads_renamed p frame) ⟨[],output⟩
  change RawBindingReadout.resolve (graph (renameFrame p frame)) ⟨[],p output⟩ =
    (RawBindingReadout.resolve (graph frame) ⟨[],output⟩).rename p at read
  simp only [finish,read,looping_renamed]
  cases RawBindingReadout.resolve (graph frame) ⟨[],output⟩ with
  | missing | cycle => rfl
  | value _ => cases looping frame <;> rfl

private theorem filtered_hits_renamed (p : Equiv.Perm String) (output : String) (position : Nat) (word : List Frame) :
    (renameWord p word).filterMap (finish (p output) position) =
      (word.filterMap (finish output position)).map (Hit.rename p) := by
  induction word with
  | nil => rfl
  | cons frame rest ih =>
    simp only [renameWord,List.map_cons,List.filterMap_cons,finish_renamed]
    cases finish output position frame with
    | none => exact ih
    | some hit => exact congrArg (List.cons (hit.rename p)) ih

theorem prepare_transports {p : Equiv.Perm String} {readFirst readSecond : Request → Reply}
    (reads : ReadRenaming p readFirst readSecond)
    (caller : Frame) (output : String) (offers : List Offer) :
    Transports p readFirst readSecond (Option.map (List.map (Hit.rename p)))
      (prepare caller output offers) (prepare (renameFrame p caller) (p output) (offers.map (renameOffer p))) := by
  unfold prepare
  apply traverse_transports offers (renameOffer p) (Hit.rename p)
  intro offer
  apply (ask_transports reads (.merge offer.frame caller)).map
  intro reply
  cases reply with
  | none => rfl
  | some word => exact congrArg some (filtered_hits_renamed p output offer.position word).symm

theorem capture_renamed {p : Equiv.Perm String} {first second : Profile}
    (profiles : ProfileRenaming p first second) (depth : Nat) (caller : Frame) (output : String)
    (offers : Option (List Offer)) :
    capture second depth (renameFrame p caller) (p output) (offers.map (List.map (renameOffer p))) =
      (capture first depth caller output offers).map (List.map (Hit.rename p)) := by
  cases offers with
  | none => rfl
  | some word =>
    exact (prepare_transports (evaluate_renamed profiles depth) caller output word).result.symm

def Dispatch.rename (p : Equiv.Perm String) : Dispatch → Dispatch
  | .unchanged (value,frame) => .unchanged (value.rename p,renameFrame p frame)
  | .bodies range head tail => .bodies (renameTypeVars p range) (head.rename p) (tail.map (Hit.rename p))

theorem receive_renamed {p : Equiv.Perm String} {first second : Profile}
    (profiles : ProfileRenaming p first second) (depth : Nat) (call : Call) (target renamedTarget : QueryTarget)
    (wanted : renamedTarget.output = p target.output) (offers : Option (List Offer)) :
    receive second depth (call.rename p) renamedTarget (offers.map (List.map (renameOffer p))) =
      (receive first depth call target offers).map (Dispatch.rename p) := by
  unfold receive
  rw [wanted]
  change (capture second depth (renameFrame p call.frame) (p target.output) _).map _ = _
  rw [capture_renamed profiles depth call.frame target.output offers]
  cases capture first depth call.frame target.output offers with
  | none => rfl
  | some word => cases word <;> rfl

open Spec.Eval.Completed (Policy)
open HELiveRawBodies (Answer)
open HELiveRawPublicReports (RenamedAnswer canonicalWord coherent_word_gets_the_same_ordinals)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep

def hitAnswers (word : List Hit) : List Answer :=
  word.map fun hit => .raw (hit.result,hit.frame)

theorem hitAnswers_renamed (p : Equiv.Perm String) (word : List Hit) :
    List.Forall₂ (RenamedAnswer p) (hitAnswers word) (hitAnswers (word.map (Hit.rename p))) := by
  induction word with
  | nil => exact .nil
  | cons hit rest ih =>
    exact .cons (.raw ⟨rfl,graph_reads_renamed p hit.frame⟩) ih

/-- If the captured occurrences are read out, one ordinal book covers their
entire ordered word. This does not publish a private lookup on its own. -/
def captureReadouts (profile : Profile) (depth : Nat) (caller : Frame) (output : String)
    (offers : Option (List Offer)) (policy : Policy) (authored keys : List String) :
    Option (List (List HECanonicalReports.Report)) :=
  (capture profile depth caller output offers).map fun word => canonicalWord policy authored keys (hitAnswers word)

theorem captureReadouts_renamed {p : Equiv.Perm String} {first second : Profile}
    (profiles : ProfileRenaming p first second) (depth : Nat) (caller : Frame) (output : String)
    (offers : Option (List Offer)) (policy : Policy) (authored keys : List String)
    (fixed : MachineReports.UpToRenaming.Fixes (↑authored.toFinset : Set String) p) :
    captureReadouts second depth (renameFrame p caller) (p output) (offers.map (List.map (renameOffer p)))
      policy authored (keys.map p) =
      captureReadouts first depth caller output offers policy authored keys := by
  unfold captureReadouts
  rw [capture_renamed profiles depth caller output offers]
  cases capture first depth caller output offers with
  | none => rfl
  | some word =>
    exact congrArg some (coherent_word_gets_the_same_ordinals policy authored keys p fixed (hitAnswers_renamed p word))

#print axioms finish_renamed
#print axioms prepare_transports
#print axioms receive_renamed
#print axioms captureReadouts_renamed

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawUnify

open Mettapedia.Languages.MeTTa.HE
open Spec.Eval.Entry (Value)
open RawBindingReconciliation
open RawBindingScopeExit (Frame renameFrame)

theorem capture_renamed {p : Equiv.Perm String} {first second : Profile}
    (profiles : ProfileRenaming p first second) (caller : Frame) (left right : Value) (depth : Nat) :
    capture second (renameFrame p caller) (left.rename p) (right.rename p) depth =
      renameReply p (capture first caller left right depth) :=
  guarded_run_renamed profiles depth (checked_merge_word_renamed profiles depth caller left right)

#print axioms capture_renamed

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawUnify

end
