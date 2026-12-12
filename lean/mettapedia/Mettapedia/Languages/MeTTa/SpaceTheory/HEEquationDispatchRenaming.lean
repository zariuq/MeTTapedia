module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawDispatchNameSupport

/-!
# One name map from an HE equation request to its dispatch

The result coordinate is chosen before the space read. The space can
extend its map, but keeps the caller on the same coordinates. The
consumer then performs the actual merge and result readback. New
reply names are protected without allocating a new coordinate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Mettapedia.Machines.ReadOnlyQuery
open Spec.Eval.Entry (Value)
open Spec.Type.Presentation.ScopeObservation (renameTypeVars_congr_on_typeVars)
open HERawEquationEntry (Call prior_names_protected)
open OrderedSpaceReads (Offer QueryTarget Reader RelatedRequest ReaderRenamingOn offerCoordinates)
open IndexedSpaceQuery (NameExtension RelatedOpening RelatedReads OutputCoordinates RelatedQueryWord ProfileRenamingOn
  reserveReads run_reserveReads reserveReads_related)
open RawBindingScopeExit (Frame renameFrame)
open RawBindingReconciliation (Profile ProfileRenaming Transports evaluate evaluate_renamed termSupport frameSupport readSupport
  term_rename_agrees frame_rename_agrees)
open Mettapedia.Languages.MeTTa.HE.EquationFreshening (atomVariables_eq_typeVars)

theorem Hit.rename_agrees {p q : Equiv.Perm String} {live : List String}
    (hit : Hit) (covered : hit.support ⊆ live) (same : ∀ name ∈ live, p name = q name) :
    hit.rename p = hit.rename q := by
  have term := term_rename_agrees hit.result (fun _ member => covered (List.mem_append_left _ member)) same
  have frame := frame_rename_agrees hit.frame (fun _ member => covered (List.mem_append_right _ member)) same
  simp only [Hit.rename, term, frame]

theorem Dispatch.rename_agrees {p q : Equiv.Perm String} {live : List String}
    (dispatch : Dispatch) (covered : dispatch.support ⊆ live) (same : ∀ name ∈ live, p name = q name) :
    dispatch.rename p = dispatch.rename q := by
  cases dispatch with
  | unchanged item =>
    obtain ⟨value,frame⟩ := item
    have term := term_rename_agrees value (fun _ member => covered (List.mem_append_left _ member)) same
    have bindings := frame_rename_agrees frame (fun _ member => covered (List.mem_append_right _ member)) same
    simp only [Dispatch.rename, term, bindings]
  | bodies range head rest =>
    have type := renameTypeVars_congr_on_typeVars range (fun name present =>
      same name (covered (List.mem_append_left _ ((atomVariables_eq_typeVars range).symm ▸ present))))
    have hit (body : Hit) (present : body ∈ head :: rest) : body.rename p = body.rename q :=
      body.rename_agrees (fun _ member => covered (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨body,present,member⟩))) same
    have later : rest.map (Hit.rename p) = rest.map (Hit.rename q) :=
      List.map_congr_left fun value member => hit value (List.mem_cons_of_mem _ member)
    simp only [Dispatch.rename, type, hit head List.mem_cons_self, later]

def dispatchCoordinates : OutputCoordinates Dispatch :=
  ⟨Dispatch.support, Dispatch.rename, fun _ _ _ decision covered same => decision.rename_agrees covered same⟩

theorem afterQuery_renamed (p : Equiv.Perm String) (call : Call) (hits : List Hit) :
    afterQuery (call.rename p) (hits.map (Hit.rename p)) = (afterQuery call hits).rename p := by
  cases hits <;> rfl

theorem receiveAfter_related {p : Equiv.Perm String} {live : List String} {leftProfile rightProfile : Profile}
    (profiles : ProfileRenaming p leftProfile rightProfile) (depth : Nat) (call : Call)
    (caller : call.support ⊆ live) (target moved : QueryTarget) (output : moved.output = p target.output)
    (offers : List Offer) {first second : Supply} (left : live ⊆ first.used) (right : live.map p ⊆ second.used) :
    ∃ reached, NameExtension p live p reached ∧
      RelatedReads p reached
        (run (evaluate leftProfile depth) (prepare call.frame target.output offers)).reads
        (run (evaluate rightProfile depth)
          (prepare (call.rename p).frame moved.output (offers.map (renameOffer p)))).reads ∧
      RelatedQueryWord dispatchCoordinates p reached (receiveAfter leftProfile depth call target offers first)
        (receiveAfter rightProfile depth (call.rename p) moved (offers.map (renameOffer p)) second) := by
  let source := prepare call.frame target.output offers
  let renamed := prepare (renameFrame p call.frame) (p target.output) (offers.map (renameOffer p))
  let leftRead := evaluate leftProfile depth
  let rightRead := evaluate rightProfile depth
  let startLeft : IndexedSpaceQuery.Opening := ⟨[],first⟩
  let startRight : IndexedSpaceQuery.Opening := ⟨[],second⟩
  have transported : Transports p leftRead rightRead (Option.map (List.map (Hit.rename p))) source renamed :=
    prepare_transports (evaluate_renamed profiles depth) call.frame target.output offers
  let exposed := (run leftRead source).reads.flatMap readSupport
  have reserved : RelatedOpening p live startLeft startRight :=
    ⟨left,right,(fun _ member => by cases member),rfl⟩
  rw [output]
  refine ⟨live ++ exposed,.expose p live exposed,
    ⟨fun _ mentioned => List.mem_append_right _ mentioned, transported.trace.symm⟩,?_⟩
  unfold receiveAfter
  rw [output]
  change RelatedQueryWord dispatchCoordinates p (live ++ exposed)
    ((run leftRead (reserveReads source startLeft)).answer.map
      (fun (hits,reached) => (afterQuery call hits,reached.supply)))
    ((run rightRead (reserveReads renamed startRight)).answer.map
      (fun (hits,reached) => (afterQuery (call.rename p) hits,reached.supply)))
  cases done : (run leftRead source).answer with
  | none =>
    have also : (run rightRead renamed).answer = none := by
      simpa only [done, Option.map_none] using transported.result.symm
    simp only [run_reserveReads, done, also, Option.map_none]
    exact .unfinished
  | some hits =>
    obtain ⟨a,b,l,r,states⟩ :=
      reserveReads_related reserved (List.map (Hit.rename p)) transported done
    simp only [l, r, Option.map_some, afterQuery_renamed]
    apply RelatedQueryWord.completed _ states.firstProtected states.secondProtected
    exact afterQuery_support call hits (fun _ member => List.mem_append_left _ (caller member))
      (fun _ member => List.mem_append_right _
        (prepared_hits_support leftProfile depth call.frame target.output offers done member))

/-- Includes the actual fresh result selection, the ordered reader,
and the caller merge. No independent map is chosen for the output of
the merge. -/
theorem dispatchFrom_related {p : Equiv.Perm String} {live : List String}
    {leftProfile rightProfile : Profile} {depth : Nat} {leftReader rightReader : Reader}
    (profiles : ProfileRenamingOn p live leftProfile rightProfile)
    (readers : ReaderRenamingOn p live leftProfile rightProfile depth leftReader rightReader)
    (call : Call) (first second : Supply)
    (left : live ⊆ first.used) (right : live.map p ⊆ second.used) :
    ∃ next reached, NameExtension p (live ++ call.support) next reached ∧
      RelatedQueryWord dispatchCoordinates next reached (dispatchFrom leftReader leftProfile depth call first)
        (dispatchFrom rightReader rightProfile depth (call.rename p) second) := by
  let target := queryTarget call first
  let moved := queryTarget (call.rename p) second
  let carried := live ++ call.support
  have includeCall : call.support ⊆ carried := fun _ member => List.mem_append_right _ member
  have leftFence : carried ⊆ protectedNames call first := by
    intro name member
    exact (List.mem_append.mp member).elim (fun known => prior_names_protected call first (left known))
      (fun kept => call.support_protected first kept)
  have rightFence : carried.map p ⊆ protectedNames (call.rename p) second := by
    intro name member
    change name ∈ (live ++ call.support).map p at member
    rw [List.map_append, ← Call.support_renamed p call] at member
    exact (List.mem_append.mp member).elim (fun known => prior_names_protected (call.rename p) second (right known))
      (fun kept => (call.rename p).support_protected second kept)
  obtain ⟨before,issued,request⟩ := call.query_request_related p carried first second leftFence rightFence includeCall
  have included : NameExtension p live p carried := .expose p live call.support
  obtain ⟨after,names,lookedUp,answers⟩ := readers before (target.output :: carried)
    (included.trans issued) target moved request
  have grows := issued.trans lookedUp
  have callerStable : call.rename after = call.rename p := call.rename_agrees includeCall grows.agrees
  have outputStable := request.output.trans (lookedUp.agrees target.output request.outputKnown).symm
  change ∃ next reached, NameExtension p carried next reached ∧
    RelatedQueryWord dispatchCoordinates next reached
      ((leftReader leftProfile depth target).bind fun (offers,reached) =>
        receiveAfter leftProfile depth call target offers reached)
      ((rightReader rightProfile depth moved).bind fun (offers,reached) =>
        receiveAfter rightProfile depth (call.rename p) moved offers reached)
  generalize leftReader leftProfile depth target = a at answers ⊢
  generalize rightReader rightProfile depth moved = b at answers ⊢
  cases answers with
  | unfinished => exact ⟨after,names,grows,.unfinished⟩
  | @completed offers firstSupply secondSupply _ retained movedRetained =>
    obtain ⟨reached,recorded,_,finished⟩ := receiveAfter_related (profiles after (included.trans grows).agrees) depth call
      (fun _ member => grows.keeps (includeCall member)) target moved outputStable offers retained movedRetained
    rw [callerStable] at finished
    exact ⟨after,reached,grows.trans recorded,finished⟩

theorem dispatchModule_related {p : Equiv.Perm String} {live : List String}
    {leftProfile rightProfile : Profile} {depth : Nat} {leftOwn rightOwn : Reader}
    {leftImports rightImports : List Reader}
    (profiles : ProfileRenamingOn p live leftProfile rightProfile)
    (own : ReaderRenamingOn p live leftProfile rightProfile depth leftOwn rightOwn)
    (dependencies : List.Forall₂ (ReaderRenamingOn p live leftProfile rightProfile depth) leftImports rightImports)
    (call : Call) (first second : Supply)
    (left : live ⊆ first.used) (right : live.map p ⊆ second.used) :
    ∃ next reached, NameExtension p (live ++ call.support) next reached ∧
      RelatedQueryWord dispatchCoordinates next reached
        (dispatchFrom (OrderedSpaceReads.moduleReader leftOwn leftImports) leftProfile depth call first)
        (dispatchFrom (OrderedSpaceReads.moduleReader rightOwn rightImports) rightProfile depth (call.rename p) second) :=
  dispatchFrom_related profiles
    (fun _ _ growth _ _ request => OrderedSpaceReads.readSources_related (.cons own dependencies) growth request)
    call first second left right

#print axioms Dispatch.rename_agrees
#print axioms receiveAfter_related
#print axioms dispatchFrom_related
#print axioms dispatchModule_related

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery
