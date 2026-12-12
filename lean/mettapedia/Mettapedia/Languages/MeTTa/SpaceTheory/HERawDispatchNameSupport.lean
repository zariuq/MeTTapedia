module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawCallNameSupport
public import Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuerySupport

/-!
# What an equation dispatch keeps protected

A selected result reads its value from the merged frame. The returned
name supply covers the complete observations, including unsuccessful
matches, and the actual dispatch word. A reservation itself does not
consume a fresh counter.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open OrderedSpaceReads (Offer QueryTarget)
open HERawEquationEntry (Call)
open RawBindingScopeExit (Frame graph)
open RawBindingReconciliation (Profile Query Request Reply ask evaluate traverseWord termSupport frameSupport readSupport)
open RawBindingReadout (frame_slots_bounded)
open IndexedSpaceQuery (Opening Protects reserveRead reserveReads run_reserveReads fold_reads_protects reserve_next)
open Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery (reads_of_completed_traversal)

def Hit.support (hit : Hit) : List String :=
  termSupport hit.result ++ frameSupport hit.frame

def Dispatch.support : Dispatch → List String
  | .unchanged (term,frame) => termSupport term ++ frameSupport frame
  | .bodies range first rest => atomVariables range ++ (first :: rest).flatMap Hit.support

theorem afterQuery_support (call : Call) (word : List Hit) {live : List String}
    (caller : call.support ⊆ live) (answers : word.flatMap Hit.support ⊆ live) :
    (afterQuery call word).support ⊆ live := by
  cases word with
  | nil =>
    intro _ member
    exact (List.mem_append.mp member).elim
      (fun reduced => caller (call.reduced_supported reduced))
      (fun frame => caller (call.frame_supported frame))
  | cons first rest =>
    intro _ member
    exact (List.mem_append.mp member).elim (fun range => caller (call.range_supported range)) (fun hit => answers hit)

theorem prepared_hits_support (profile : Profile) (depth : Nat) (caller : Frame) (output : String) (offers : List Offer)
    {hits : List Hit} (finished : (run (evaluate profile depth) (prepare caller output offers)).answer = some hits) :
    hits.flatMap Hit.support ⊆ (run (evaluate profile depth) (prepare caller output offers)).reads.flatMap readSupport := by
  intro name seen
  obtain ⟨hit,present,mentioned⟩ := List.mem_flatMap.mp seen
  have captured : capture profile depth caller output (some offers) = some hits := finished
  obtain ⟨offer,selected,merged,known,found,_,_,value⟩ := hit_is_from_a_reached_merge captured present
  have derived : termSupport hit.result ⊆ frameSupport hit.frame :=
    value.support (frame_slots_bounded hit.frame)
  have nameFromFrame := (List.mem_append.mp mentioned).elim (fun term => derived term) (fun frame => frame)
  let read := evaluate profile depth
  let visit (offer : Offer) : Query (Option (List Hit)) :=
    map (Option.map (List.filterMap (finish output offer.position))) (ask (.merge offer.frame caller))
  have completed : (run read (traverseWord offers visit)).answer = some hits := finished
  have direct : (Request.merge offer.frame caller,some merged) ∈ (run read (visit offer)).reads := by
    simp only [visit, run_map, ask, run, read, known, List.mem_singleton]
  have observed := reads_of_completed_traversal read visit completed selected direct
  exact List.mem_flatMap.mpr ⟨_,observed,List.mem_append_right _ (List.mem_flatMap.mpr ⟨hit.frame,found,nameFromFrame⟩)⟩

private theorem fold_read_counter (opening : Opening) (reads : Reads Request Reply) :
    (reads.foldl (fun state event => reserveRead state event.1 event.2) opening).supply.next = opening.supply.next := by
  induction reads generalizing opening with
  | nil => rfl
  | cons event rest ih =>
    rw [List.foldl_cons, ih, reserveRead, reserve_next]

theorem receiveAfter_protects (profile : Profile) (depth : Nat) (call : Call) (target : QueryTarget)
    (offers : List Offer) (before : Supply) {decision : Dispatch} {after : Supply}
    (caller : call.support ⊆ before.used)
    (done : receiveAfter profile depth call target offers before = some (decision,after)) :
    decision.support ⊆ after.used ∧ before.used ⊆ after.used ∧ after.next = before.next ∧
      ∀ event ∈ (run (evaluate profile depth) (prepare call.frame target.output offers)).reads,
        readSupport event ⊆ after.used := by
  rw [receiveAfter, run_reserveReads] at done
  cases captured : (run (evaluate profile depth) (prepare call.frame target.output offers)).answer with
  | none => simp [captured] at done
  | some hits =>
    simp only [captured, Option.map_some, Option.some.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl,rfl⟩ := done
    let start : Opening := ⟨[],before⟩
    let reads := (run (evaluate profile depth) (prepare call.frame target.output offers)).reads
    have kept := fold_reads_protects start reads
    refine ⟨afterQuery_support call hits (fun _ seen => kept.prior (caller seen)) ?_,
      kept.prior,fold_read_counter start reads,kept.observed⟩
    intro name selected
    obtain ⟨event,reached,mentioned⟩ :=
      List.mem_flatMap.mp (prepared_hits_support profile depth call.frame target.output offers captured selected)
    exact kept.observed event reached mentioned

#print axioms prepared_hits_support
#print axioms receiveAfter_protects

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery
