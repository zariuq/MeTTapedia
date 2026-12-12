module

public import Mettapedia.Languages.MeTTa.HE.OrderedSpaceReads
public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawEquationEntry

@[expose] public section

/-!
# The raw equation caller consumes a space's offered word

A space owns its local match order. An indexed match can be narrowed
to the query variables and their stored-value dependencies without
erasing its payloads. The interpreter then merges the complete offered
word with its reached caller. It resolves the fresh output and rejects
loops in the merged frame. It does not re-run the space query, sort the
offers, or discard a custom space's candidate before trying its merge.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply fresh)
open Spec.Eval.Entry (Value)
open OrderedSpaceReads
open HERawEquationEntry (Call)
open RawBindingScopeExit (Frame graph names)
open RawBindingReconciliation (Profile Query Request ask evaluate looping traverseWord collectWords queryCovered)
open RawBindingReconciliation.Replay (Ready completed_query_covered completed_query_replays Extends)
open Mettapedia.Machines.ReadOnlyQuery

def protectedNames (call : Call) (before : Supply) : List String :=
  let reached := call.scope ++ atomListVariables (call.reduced.erase :: call.live ++ [call.input.erase,call.range]) ++
    names call.frame ++ call.frame.flatMap RawBindingNarrowing.payloadNames ++ before.used
  (call.frame.map RawBindingScopeExit.Class.representative).foldl
    Mettapedia.Machines.FirstAppearanceOrdinal.remember reached

def queryTarget (call : Call) (before : Supply) : QueryTarget :=
  let fence : Supply := ⟨protectedNames call before,before.next⟩
  let output := instanceName fence.used ["query-result"] fence.next "query-result"
  ⟨.expression .active [.symbol "=",call.input,.var output],output,(fresh fence (.var "query-result")).2⟩

theorem query_keeps_the_annotated_input (call : Call) (before : Supply) :
    (queryTarget call before).term = .expression .active [.symbol "=",call.input,.var (queryTarget call before).output] := rfl

theorem output_avoids_the_reached_scope (call : Call) (before : Supply) :
    (queryTarget call before).output ∉ protectedNames call before :=
  instanceName_not_mem (protectedNames call before) ["query-result"] before.next "query-result"

/-- An indexed candidate has its actual ordered root and dependency visits.
The enumeration producing the word of these candidates is a space concern. -/
structure IndexedMatch (roots : List String) where
  position : Nat
  frame : Frame
  wellFormed : RawBindingReconciliation.Partition frame
  visit : RawBindingNarrowing.Order frame roots

def IndexedMatch.offer {roots : List String} (matched : IndexedMatch roots) : Offer :=
  ⟨matched.position,RawBindingNarrowing.narrow matched.visit⟩

theorem IndexedMatch.offer_partition {roots : List String} (matched : IndexedMatch roots) :
    RawBindingReconciliation.Partition matched.offer.frame :=
  RawBindingNarrowing.narrow_preserves_partition matched.wellFormed matched.visit

def narrowOffers {roots : List String} (indexed : List (IndexedMatch roots)) : List Offer :=
  indexed.map IndexedMatch.offer

theorem narrowing_preserves_the_offered_occurrences {roots : List String} (indexed : List (IndexedMatch roots)) :
    (narrowOffers indexed).map Offer.position = indexed.map IndexedMatch.position := by
  simp [narrowOffers,List.map_map,Function.comp_def,IndexedMatch.offer]

theorem offered_names_are_the_reached_bound_names {roots : List String} (matched : IndexedMatch roots) (name : String) :
    name ∈ names matched.offer.frame ↔
      (∃ root ∈ roots, Relation.ReflTransGen (RawBindingNarrowing.Depends matched.frame) root name) ∧
      name ∈ names matched.frame := RawBindingNarrowing.narrow_names_exact matched.wellFormed.1 matched.visit name

structure Hit where
  position : Nat
  result : Value
  frame : Frame

def finish (output : String) (position : Nat) (frame : Frame) : Option Hit :=
  match RawBindingReadout.resolve (graph frame) ⟨[],output⟩ with
  | .value value => if looping frame then none else some ⟨position,value,frame⟩
  | .missing | .cycle => none

theorem finish_exact (output : String) (position : Nat) (frame : Frame) (hit : Hit) :
    finish output position frame = some hit ↔ ∃ value,
      RawBindingReadout.Resolves (graph frame) ⟨[],output⟩ (.value value) ∧ looping frame = false ∧
        hit = ⟨position,value,frame⟩ := by
  constructor
  · intro selected
    cases read : RawBindingReadout.resolve (graph frame) ⟨[],output⟩ with
    | missing | cycle => simp [finish,read] at selected
    | value value =>
      cases cycle : looping frame with
      | true => simp [finish,read,cycle] at selected
      | false =>
        have chosen : (⟨position,value,frame⟩ : Hit) = hit := by simpa [finish,read,cycle] using selected
        exact ⟨value,(RawBindingReadout.resolves_iff ..).mpr read,rfl,chosen.symm⟩
  · rintro ⟨value,read,acyclic,rfl⟩
    simp [finish,read.exact,acyclic]

def prepare (caller : Frame) (output : String) (offers : List Offer) : Query (Option (List Hit)) :=
  traverseWord offers fun offered => map (Option.map (List.filterMap (finish output offered.position)))
    (ask (.merge offered.frame caller))

theorem prepared_word (read : Request → RawBindingReconciliation.Reply) (caller : Frame) (output : String)
    (offers : List Offer) : (run read (prepare caller output offers)).answer = collectWords offers (fun offered =>
      (read (.merge offered.frame caller)).map (List.filterMap (finish output offered.position))) := by
  rw [prepare,RawBindingReconciliation.run_traverse_word]
  simp only [run_map,ask,run]

theorem prepare_ready (caller : Frame) (output : String) (offers : List Offer) : Ready (prepare caller output offers) :=
  Ready.traverse offers _ (fun offered => (Ready.ask _).map (List.filterMap (finish output offered.position)))

def capture (profile : Profile) (depth : Nat) (caller : Frame) (output : String)
    (spaceReply : Option (List Offer)) : Option (List Hit) :=
  spaceReply.bind fun offers => (run (evaluate profile depth) (prepare caller output offers)).answer

theorem capture_exact (profile : Profile) (depth : Nat) (caller : Frame) (output : String)
    (spaceReply : Option (List Offer)) (word : List Hit) :
    capture profile depth caller output spaceReply = some word ↔ ∃ offers, spaceReply = some offers ∧
      collectWords offers (fun offered => (evaluate profile depth (.merge offered.frame caller)).map
        (List.filterMap (finish output offered.position))) = some word := by
  rw [capture,Option.bind_eq_some_iff]
  simp only [prepared_word]

theorem completed_capture_covers_every_offer {profile : Profile} {depth : Nat} {caller : Frame} {output : String}
    {spaceReply : Option (List Offer)} {word : List Hit} (done : capture profile depth caller output spaceReply = some word) :
    ∃ offers, spaceReply = some offers ∧ queryCovered profile depth (prepare caller output offers) = true ∧
      ∀ offered ∈ offers, ∃ merged, evaluate profile depth (.merge offered.frame caller) = some merged := by
  obtain ⟨offers,received,complete⟩ := (capture_exact ..).mp done
  have read := (prepared_word ..).trans complete
  refine ⟨offers,received,completed_query_covered profile depth (prepare_ready caller output offers) read,?_⟩
  intro offered selected
  obtain ⟨_,merged⟩ := RawBindingReconciliation.every_collected_word_completed complete offered selected
  obtain ⟨word,known,_⟩ := Option.map_eq_some_iff.mp merged
  exact ⟨word,known⟩

theorem hit_is_from_a_reached_merge {profile : Profile} {depth : Nat} {caller : Frame} {output : String}
    {offers : List Offer} {word : List Hit} (done : capture profile depth caller output (some offers) = some word)
    {hit : Hit} (present : hit ∈ word) : ∃ offered ∈ offers, ∃ merged,
      evaluate profile depth (.merge offered.frame caller) = some merged ∧ hit.frame ∈ merged ∧
      hit.position = offered.position ∧ looping hit.frame = false ∧
      RawBindingReadout.Resolves (graph hit.frame) ⟨[],output⟩ (.value hit.result) := by
  have counted := (capture_exact ..).mp done
  obtain ⟨offers',same,observed⟩ := counted
  cases same
  obtain ⟨offered,selected,_,read,included⟩ := RawBindingReconciliation.collected_word_occurs observed present
  obtain ⟨merged,completed,rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨frame,derived,finished⟩ := List.mem_filterMap.mp included
  obtain ⟨value,seen,acyclic,rfl⟩ := (finish_exact ..).mp finished
  exact ⟨offered,selected,merged,completed,derived,rfl,acyclic,seen⟩

theorem completed_capture_replays {before after : Profile} (extension : Extends before after)
    (depth extra : Nat) (caller : Frame) (output : String) (spaceReply : Option (List Offer)) {word : List Hit}
    (done : capture before depth caller output spaceReply = some word) :
    capture after (depth + extra) caller output spaceReply = some word := by
  obtain ⟨offers,rfl,completed⟩ := (capture_exact ..).mp done
  have observed := (prepared_word ..).trans completed
  have fixed := completed_query_replays extension depth extra (prepare_ready caller output offers) observed
  simpa only [capture,Option.bind_some,fixed] using done

inductive Dispatch where
  | unchanged (result : Value × Frame)
  | bodies (range : Atom) (first : Hit) (rest : List Hit)

def afterQuery (call : Call) : List Hit → Dispatch
  | [] => .unchanged (call.reduced,call.frame)
  | first :: rest => .bodies call.range first rest

def receive (profile : Profile) (depth : Nat) (call : Call) (target : QueryTarget)
    (spaceReply : Option (List Offer)) : Option Dispatch :=
  (capture profile depth call.frame target.output spaceReply).map (afterQuery call)

theorem unchanged_requires_a_completed_empty_word {profile : Profile} {depth : Nat} {call : Call}
    {target : QueryTarget} {spaceReply : Option (List Offer)} {value : Value} {frame : Frame} :
    receive profile depth call target spaceReply = some (.unchanged (value,frame)) ↔
      capture profile depth call.frame target.output spaceReply = some [] ∧ (value,frame) = (call.reduced,call.frame) := by
  constructor
  · intro returned
    obtain ⟨word,done,chosen⟩ := Option.map_eq_some_iff.mp returned
    cases word with
    | nil => exact ⟨done,(Dispatch.unchanged.inj chosen).symm⟩
    | cons _ _ => cases chosen
  · rintro ⟨done,same⟩
    simp [receive,done,same,afterQuery]

/-- The actual caller merges may read new names after the space lookup.
Account for their entire read word before a later opening, without
allocating a coordinate or counting a rejected frame as an answer. -/
def receiveAfter (profile : Profile) (depth : Nat) (call : Call) (target : QueryTarget)
    (offers : List Offer) (before : Supply) : Option (Dispatch × Supply) :=
  ((run (evaluate profile depth)
    (IndexedSpaceQuery.reserveReads (prepare call.frame target.output offers) ⟨[],before⟩)).answer).map
      fun (hits,reached) => (afterQuery call hits,reached.supply)

theorem receiveAfter_decision (profile : Profile) (depth : Nat) (call : Call) (target : QueryTarget)
    (offers : List Offer) (before : Supply) :
    (receiveAfter profile depth call target offers before).map Prod.fst =
      receive profile depth call target (some offers) := by
  simp only [receiveAfter, IndexedSpaceQuery.run_reserveReads, receive, capture, Option.bind_some]
  cases (run (evaluate profile depth) (prepare call.frame target.output offers)).answer <;> rfl

theorem receiveAfter_exact (profile : Profile) (depth : Nat) (call : Call) (target : QueryTarget)
    (offers : List Offer) (before after : Supply) (decision : Dispatch) :
    receiveAfter profile depth call target offers before = some (decision,after) ↔
      receive profile depth call target (some offers) = some decision ∧
      after = ((run (evaluate profile depth) (prepare call.frame target.output offers)).reads.foldl
        (fun state event => IndexedSpaceQuery.reserveRead state event.1 event.2)
        (⟨[],before⟩ : IndexedSpaceQuery.Opening)).supply := by
  simp only [receiveAfter, IndexedSpaceQuery.run_reserveReads, receive, capture, Option.bind_some]
  cases (run (evaluate profile depth) (prepare call.frame target.output offers)).answer with
  | none => simp
  | some hits =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact and_congr_right (fun _ => eq_comm)

def dispatchFrom (read : Reader) (profile : Profile) (depth : Nat)
    (call : Call) (before : Supply) : Option (Dispatch × Supply) :=
  let target := queryTarget call before
  (read profile depth target).bind fun (offers,after) =>
    receiveAfter profile depth call target offers after

theorem dispatchFrom_exact (read : Reader) (profile : Profile) (depth : Nat) (call : Call)
    (before : Supply) (decision : Dispatch) (after : Supply) :
    dispatchFrom read profile depth call before = some (decision,after) ↔
      let target := queryTarget call before
      ∃ offered reached, read profile depth target = some (offered,reached) ∧
        receiveAfter profile depth call target offered reached = some (decision,after) := by
  simp only [dispatchFrom, Option.bind_eq_some_iff, Prod.exists]

def dispatchIndexed (alphabet : IndexedSpaceQuery.Alphabet) (profile : Profile) (depth : Nat)
    (index : IndexedQueryTrie.Trie) (choose : VisitOrder) (call : Call) (before : Supply) : Option (Dispatch × Supply) :=
  dispatchFrom (fun profile depth => groundingReply alphabet profile depth index choose) profile depth call before

theorem dispatchIndexed_exact (alphabet : IndexedSpaceQuery.Alphabet) (profile : Profile) (depth : Nat)
    (index : IndexedQueryTrie.Trie) (choose : VisitOrder) (call : Call) (before : Supply) (decision : Dispatch) (after : Supply) :
    dispatchIndexed alphabet profile depth index choose call before = some (decision,after) ↔
      let target := queryTarget call before
      ∃ raw reached, IndexedSpaceQuery.query alphabet profile depth index target.term target.supply = some (raw,reached) ∧
        receiveAfter profile depth call target (raw.map (projectIndexed choose target)) reached = some (decision,after) := by
  rw [dispatchIndexed, dispatchFrom_exact]
  dsimp only
  constructor
  · rintro ⟨offers,reached,supplied,consumed⟩
    obtain ⟨raw,indexed,rfl⟩ := (groundingReply_exact ..).mp supplied
    exact ⟨raw,reached,indexed,consumed⟩
  · rintro ⟨raw,reached,indexed,consumed⟩
    have supplied := (groundingReply_exact alphabet profile depth index choose (queryTarget call before) _ reached).mpr
      ⟨raw,indexed,rfl⟩
    exact ⟨_,reached,supplied,consumed⟩

#print axioms query_keeps_the_annotated_input
#print axioms output_avoids_the_reached_scope
#print axioms IndexedMatch.offer_partition
#print axioms narrowing_preserves_the_offered_occurrences
#print axioms offered_names_are_the_reached_bound_names
#print axioms finish_exact
#print axioms capture_exact
#print axioms completed_capture_covers_every_offer
#print axioms hit_is_from_a_reached_merge
#print axioms completed_capture_replays
#print axioms unchanged_requires_a_completed_empty_word
#print axioms receiveAfter_decision
#print axioms receiveAfter_exact
#print axioms dispatchFrom_exact
#print axioms dispatchIndexed_exact

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery

end
