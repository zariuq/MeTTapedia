import Mettapedia.Languages.MeTTa.HE.IndexedSpaceEdits

/-! Ordered queries after persistent space edits. -/

set_option autoImplicit false
set_option maxRecDepth 2400
set_option maxHeartbeats 2000000

namespace Mettapedia.Languages.MeTTa.HE.IndexedSpaceEdits.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval.Entry (Value)
open RawBindingScopeExit (graph)
open RawBindingReconciliation (structural)

private def written (left right : Value) : Bool := left.erase == right.erase
private def ordinary : Capabilities := ⟨fun _ => .localEquality,fun a b => some (written a b),written⟩

private def pair (head argument : String) : Value := .expression .active [.symbol head,.symbol argument]
private def original := pair "f" "A"
private def neighbor := pair "g" "B"
private def surviving := pair "f" "C"

private def persistent := replay ordinary [.add original,.add neighbor,.add surviving,.erase 0] .empty
private def rebuilt := replay ordinary [.add neighbor,.add surviving] .empty

private def observed (capabilities : Capabilities) (snapshot : Option Snapshot) : Option (List (Nat × Option Atom)) :=
  snapshot.bind fun space => (space.read capabilities structural 12 (.var "query") ⟨[],0⟩).map
    (fun (word,_) => word.map fun (id,frame) =>
      (id, match RawBindingReadout.resolve (graph frame) ⟨[],"query"⟩ with
        | .value found => some found.erase
        | .cycle | .missing => none))

theorem a_live_prefix_keeps_its_place_after_its_first_occurrence_is_deleted :
    observed ordinary persistent = some [(2,some surviving.erase),(1,some neighbor.erase)] := by cbv

theorem rebuilding_from_the_surviving_insertion_word_changes_query_order :
    (observed ordinary rebuilt).map (List.map Prod.snd) = some [some neighbor.erase,some surviving.erase] ∧
      (observed ordinary persistent).map (List.map Prod.snd) = some [some surviving.erase,some neighbor.erase] := by cbv

private def labels (capabilities : Capabilities) (state : Option Snapshot) (target : Value) : Option (List Nat) :=
  state.bind fun space => (space.read capabilities structural 12 target ⟨[],0⟩).map (List.map Prod.fst ∘ Prod.fst)

theorem deleting_one_occurrence_does_not_delete_the_other_copy :
    labels ordinary (replay ordinary [.add original,.add original] .empty) (.var "q") = some [0,1] ∧
      labels ordinary (replay ordinary [.add original,.add original,.erase 0] .empty) (.var "q") = some [1] ∧
      labels ordinary (replay ordinary [.add original,.add original,.erase 0,.erase 1] .empty) (.var "q") = some [] := by cbv

private def integerOne : Value := .grounded (.int 1)
private def decimalOne : Value := .grounded (.custom "Float" "1.0")

private def isOne (value : Value) : Bool := written value integerOne || written value decimalOne
private def numeric : Capabilities :=
  ⟨fun _ => .keyed,fun left right => some ((isOne left && isOne right) || written left right),written⟩

private def reinstalled := replay numeric [.add integerOne,.add decimalOne,.erase 0,.add integerOne] .empty

theorem registered_spellings_keep_priority_even_when_an_edge_is_reinstalled :
    labels numeric reinstalled decimalOne = some [2,1] ∧
      labels numeric reinstalled (.var "q") = some [1,2] := by cbv

#print axioms a_live_prefix_keeps_its_place_after_its_first_occurrence_is_deleted
#print axioms rebuilding_from_the_surviving_insertion_word_changes_query_order
#print axioms deleting_one_occurrence_does_not_delete_the_other_copy
#print axioms registered_spellings_keep_priority_even_when_an_edge_is_reinstalled

end Mettapedia.Languages.MeTTa.HE.IndexedSpaceEdits.Controls
