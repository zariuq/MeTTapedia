import Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

/-! Concrete separation of the order, scope, and completion boundaries
of a grounding-space lookup. -/

set_option autoImplicit false
set_option maxRecDepth 2400
set_option maxHeartbeats 2000000

namespace Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.Controls

open Mettapedia.Machines.ReadOnlyQuery (run)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Spec.Eval.Entry (Value)
open IndexedQueryTrie (Trie)
open RawBindingScopeExit (Frame)
open RawBindingReconciliation (Query evaluate structural newlyAssigned newlyEqual looping)

private def emptySupply : Supply := ⟨[],0⟩
private def compare (left right : Value) : Option Bool := some (left.erase == right.erase)
private def alphabet : Alphabet := ⟨fun _ => .localEquality,
  [(0,.symbol "="),(1,.symbol "get"),(2,.symbol "f")],compare⟩

private def held : Value := .expression .held [.symbol "quoted"]
private def getQuery : Value := .expression .active [.symbol "=",.expression .active [.symbol "get",held],.var "out"]
private def getTrie : Trie :=
  .fork [(.opening 3,.fork [(.literal 0 (.symbol "="),.fork [(.opening 2,
    .fork [(.literal 1 (.symbol "get"),.fork [(.flexible (.var "x"),
      .fork [(.flexible (.var "x"),.leaf [8,2,8])])])])])])]

private def cachedFrame : Frame := [⟨["x#1","out"],"x#1",some held⟩]

theorem repeated_tokens_share_one_fresh_name_and_retain_the_held_child :
    (query alphabet structural 12 getTrie getQuery ⟨["x#0"],0⟩).map
      (fun (word,reached) => (word,reached.next,reached.used)) =
      some ([(8,cachedFrame),(2,cachedFrame),(8,cachedFrame)],1,["x#1","out","x#0"]) := by cbv

private def mixed : Trie := .fork [(.flexible (.var "any"),.leaf [29]),
  (.opening 1,.fork [(.literal 2 (.symbol "f"),.leaf [17])])]

private def positions (reply : Option (List Candidate × Supply)) : Option (List Nat) :=
  reply.map (fun (word,_) => word.map Prod.fst)

theorem equality_lookup_and_variable_expansion_have_different_orders :
    positions (query alphabet structural 12 mixed (.expression .held [.symbol "f"]) emptySupply) = some [17,29] ∧
      positions (query alphabet structural 12 mixed (.var "whole") emptySupply) = some [29,17] := by cbv

private def first : Frame := [newlyAssigned "p" (.symbol "a")]
private def second : Frame := [newlyAssigned "p" (.symbol "b")]
private def suffixA : Frame := [newlyAssigned "q" (.symbol "c")]
private def suffixB : Frame := [newlyAssigned "q" (.symbol "d")]
private def front : List Frame := [first,second]
private def suffix : List Candidate := [(8,suffixA),(2,suffixB)]

theorem suffix_frames_are_the_outer_merge_loop :
    (run (evaluate structural 12) (mergeSuffix front suffix)).answer =
      some [(8,first ++ suffixA),(8,second ++ suffixA),(2,first ++ suffixB),(2,second ++ suffixB)] := by cbv

theorem choosing_the_front_word_first_would_change_the_occurrences :
    (run (evaluate structural 12) (mergeSuffix front suffix)).answer.map (List.map Prod.fst) ≠ some [8,2,8,2] := by
  rw [suffix_frames_are_the_outer_merge_loop]
  decide

private def cycleFront : Frame := [newlyAssigned "x" (.expression .held [.var "y"])]
private def cycleBack : Frame := [newlyEqual "y" "x"]

theorem standalones_can_be_acyclic_and_the_combined_token_match_rejected :
    looping cycleFront = false ∧ looping cycleBack = false ∧
      (run (evaluate structural 12) (mergeSuffix [cycleFront] [(5,cycleBack)])).answer = some [] := by cbv

private def opaqueKey : Value := .grounded (.custom "opaque" "q")
private def opaqueTrie : Trie := .fork [(.literal 9 opaqueKey,.leaf [13])]
private def unresolved : Alphabet := { alphabet with equal := fun _ _ => none }
private def rejects : Alphabet := { alphabet with equal := fun _ _ => some false }

theorem open_literal_comparison_is_not_completed_absence :
    positions (query unresolved structural 12 opaqueTrie opaqueKey emptySupply) = none ∧
      positions (query rejects structural 12 opaqueTrie opaqueKey emptySupply) = some [] := by cbv

private def keyedUnresolved : Alphabet := { unresolved with mode := fun _ => .keyed, directory := [(9,opaqueKey)] }

theorem an_exhausted_path_does_not_need_a_literal_comparison :
    registered keyedUnresolved opaqueKey = none ∧
      positions (query keyedUnresolved structural 12 (.leaf [13]) opaqueKey emptySupply) = some [] := by cbv

private def missingTail : Opening → Query (Option Scan) := fun _ => .pure none

theorem a_failed_standalone_match_does_not_read_its_suffix :
    ((run (evaluate structural 12) (tryStored (beginQuery emptySupply (.symbol "q"))
      (.symbol "p") (.symbol "q") missingTail)).answer.map (List.map Prod.fst ∘ Prod.fst)) = some [] ∧
      ((run (evaluate structural 12) (tryStored (beginQuery emptySupply (.symbol "q"))
        (.symbol "q") (.symbol "q") missingTail)).answer.map (List.map Prod.fst ∘ Prod.fst)) = none := by cbv

#print axioms repeated_tokens_share_one_fresh_name_and_retain_the_held_child
#print axioms equality_lookup_and_variable_expansion_have_different_orders
#print axioms suffix_frames_are_the_outer_merge_loop
#print axioms choosing_the_front_word_first_would_change_the_occurrences
#print axioms standalones_can_be_acyclic_and_the_combined_token_match_rejected
#print axioms open_literal_comparison_is_not_completed_absence
#print axioms an_exhausted_path_does_not_need_a_literal_comparison
#print axioms a_failed_standalone_match_does_not_read_its_suffix

end Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery.Controls
