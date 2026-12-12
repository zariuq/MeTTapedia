module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery
public import Mettapedia.Languages.MeTTa.HE.IndexedSpaceEdits
import all Init.Data.Repr
import Std.Data.String.ToNat
import all Init.Data.String.Basic

@[expose] public section

/-!
# Controls for ordered raw space replies

The stored pattern binds the actual held input, then narrowing selects
the query output's class before the caller merge. An example space
offers its replies in an order distinct from their numeric labels.
-/

set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 2000000

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery.Controls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Spec.Eval.Entry (Value)
open OrderedSpaceReads
open HERawEquationEntry (Call)
open RawBindingScopeExit (Frame names graph)
open RawBindingReconciliation (Profile Partition newlyAssigned evaluate structural looping)

def held : Value := .expression .held [.symbol "quoted"]
def caller : Frame := [newlyAssigned "kept" (.expression .held [.var "query-result#0"])]
def call : Call := ⟨.expression .active [.symbol "get",held],Atom.atomType,[],[],caller⟩
def before : Supply := ⟨[],0⟩
def target := queryTarget call before
def row : Value := .expression .active [.symbol "=",.expression .active [.symbol "get",.var "arg"],.var "arg"]
def rawFrame : Frame := [⟨["arg",target.output],"arg",some held⟩]
def roots : List String := atomVariables target.term.erase

theorem a_payload_name_is_fenced_even_when_absent_from_the_input :
    "query-result#0" ∈ protectedNames call before ∧ target.output ≠ "query-result#0" ∧
    "query-result#0" ∉ atomVariables call.input.erase := by
  have used : "query-result#0" ∈ protectedNames call before := by
    cbv
    exact .tail _ (.head _)
  refine ⟨used,?_,?_⟩
  · intro clash
    change (queryTarget call before).output = "query-result#0" at clash
    apply output_avoids_the_reached_scope call before
    rw [clash]
    exact used
  · cbv
    intro found
    cases found

theorem the_held_operand_enters_the_stored_left_match :
    evaluate structural 24 (.atoms row target.term) = some [rawFrame] := by cbv

theorem partition : Partition rawFrame := by
  constructor
  · have namesDistinct : ("arg" : String) ≠ target.output := by cbv
    simp [names,rawFrame,namesDistinct]
  · intro stored listed
    obtain rfl := List.mem_singleton.mp listed
    exact List.mem_cons_self

def occurrence (position : Nat) : IndexedMatch roots :=
  ⟨position,rawFrame,partition,RawBindingNarrowing.supportOrder rawFrame roots⟩
def offered := narrowOffers [occurrence 8,occurrence 2,occurrence 8]
def projected : Frame := [newlyAssigned target.output held]

theorem narrowing_copies_the_held_value_to_the_query_representative :
    (occurrence 8).offer.frame = projected := by cbv

theorem the_consumed_word_is_in_space_order_with_duplicates :
    (capture structural 20 caller target.output (some offered)).map (fun word =>
      word.map (fun hit => (hit.position,hit.result,hit.frame))) =
        some [(8,held,projected ++ caller),(2,held,projected ++ caller),(8,held,projected ++ caller)] := by cbv

theorem an_unfinished_space_read_is_not_a_confirmed_absence :
    receive structural 20 call target none = none ∧
    receive structural 20 call target (some []) = some (.unchanged (call.reduced,call.frame)) := by cbv

theorem missing_output_is_a_completed_rejection :
    capture structural 20 [] "wanted" (some [⟨7,[newlyAssigned "other" held]⟩]) = some [] := by cbv

def cycle : Frame := [newlyAssigned target.output held,
  newlyAssigned "loop" (.expression .held [.var "loop"])]

theorem a_resolved_output_can_still_be_refused_at_the_loop_check :
    RawBindingReadout.resolve (graph cycle) ⟨[],target.output⟩ = .value held ∧ looping cycle = true ∧
      capture structural 10 [] target.output (some [⟨7,cycle⟩]) = some [] := by cbv

def openGrounded : Profile := {structural with sameAtom := fun _ _ => none}

theorem custom_offers_are_not_loop_filtered_before_their_merge :
    capture openGrounded 20 [newlyAssigned "loop" (.symbol "new")] target.output (some [⟨7,cycle⟩]) = none := by cbv

def equationKeys : IndexedSpaceEdits.Capabilities :=
  ⟨fun _ => .localEquality,fun left right => some (left.erase == right.erase),fun left right => left.erase == right.erase⟩

def rules : Option IndexedSpaceEdits.Snapshot :=
  IndexedSpaceEdits.replay equationKeys [.add row,.add row,.erase 0,.add row] .empty

theorem default_index_feeds_the_same_ordered_caller_boundary :
    (rules.bind fun reached => dispatchIndexed (equationKeys.alphabet reached.directory)
      structural 12 reached.trie RawBindingNarrowing.supportOrder call before).bind
      (fun (dispatch,after) => match dispatch with
        | .unchanged _ => none
        | .bodies _ first rest => some ((first :: rest).map (fun hit => (hit.position,hit.result)),after.next)) =
      some ([(1,held),(2,held)],2) := by cbv

#print axioms a_payload_name_is_fenced_even_when_absent_from_the_input
#print axioms the_held_operand_enters_the_stored_left_match
#print axioms narrowing_copies_the_held_value_to_the_query_representative
#print axioms the_consumed_word_is_in_space_order_with_duplicates
#print axioms an_unfinished_space_read_is_not_a_confirmed_absence
#print axioms missing_output_is_a_completed_rejection
#print axioms a_resolved_output_can_still_be_refused_at_the_loop_check
#print axioms custom_offers_are_not_loop_filtered_before_their_merge
#print axioms default_index_feeds_the_same_ordered_caller_boundary

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery.Controls

end
