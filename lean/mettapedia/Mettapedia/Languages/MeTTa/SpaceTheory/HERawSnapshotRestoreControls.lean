import Mettapedia.Languages.MeTTa.SpaceTheory.HERawSnapshotRestore

/-!
# Separating examples for raw HE snapshot restoration

The examples use structural atoms and an explicit legal name traversal.
They exercise complete packet reads, alias identity, the surviving
mark, the inner recursive match, and the final loop check separately.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawSnapshotRestore.Controls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (GroundedValue)
open Spec.Eval.Entry (Value)
open RawBindingSnapshots (capture handle pair)
open RawBindingReconciliation (Edit Profile Request evaluate mergeEdits newlyAssigned structural looping)
open RawBindingScopeExit (Frame names graph)

private def heldLeaf : Value := .expression .held [.symbol "Leaf"]
private def activeLeaf : Value := .expression .active [.symbol "Leaf"]
private def retainedTerm : Value := .expression .held [.symbol "return",.var "alias"]
private def original : Value := .expression .held [.symbol "F",.var "child"]
private def incoming : Value := .expression .active [.symbol "F",heldLeaf]
private def stored : Frame := [newlyAssigned "head" original, ⟨["child","alias"],"child",some activeLeaf⟩]
private def caller : Frame := [newlyAssigned "head" incoming]
private def result : Frame := [⟨["child","alias"],"child",some heldLeaf⟩,newlyAssigned "head" original]

/-- The inner patch holds the concrete occurrence selected by matching.
The older assignment has the same erased atom but a different mark. -/
theorem nested_reconciliation_keeps_the_patch_mark :
    evaluate structural 12 (.merge stored caller) = some [result] ∧
      RawBindingReadout.resolve (graph result) ⟨[],"alias"⟩ = .value heldLeaf ∧ heldLeaf ≠ activeLeaf := by
  refine ⟨by cbv,by cbv,?_⟩
  intro equal
  cases equal

private def twoClasses : Frame := [newlyAssigned "left" original,newlyAssigned "right" incoming]

/-- Success in comparing payloads does not join the conflicting classes.
Joining first would not leave the old two classes as separate bindings. -/
theorem unequal_payloads_reconcile_without_early_alias :
    evaluate structural 12 (.edit twoClasses (.equality "left" "right")) =
      some ([[newlyAssigned "child" heldLeaf,newlyAssigned "left" original,newlyAssigned "right" incoming]] : List Frame) := by cbv

private def interleaved : Frame := [⟨["a","b","c"],"a",some heldLeaf⟩,newlyAssigned "x" activeLeaf]

private def alternate : Profile :=
  { structural with
    scan := fun frame => (names frame).reverse
    scan_complete := fun _ => List.reverse_perm _ }

theorem a_later_member_links_to_the_previous_visit :
    mergeEdits structural interleaved =
      [.binding "a" heldLeaf,.equality "a" "b",.equality "b" "c",.binding "x" activeLeaf] ∧
    mergeEdits alternate interleaved =
      [.binding "x" activeLeaf,.binding "c" heldLeaf,.equality "c" "b",.equality "b" "a"] := by cbv

private def firstObject : GroundedValue := .custom "MatchChoice" "first"
private def secondObject : GroundedValue := .custom "MatchChoice" "second"
private def alternative (name answer : String) := newlyAssigned name (.symbol answer)

private def choices (object : GroundedValue) (_ : Value) : Option (List Frame) :=
  if object = firstObject then some ([[alternative "x" "a"],[alternative "x" "b"]] : List Frame)
  else if object = secondObject then some ([[alternative "y" "c"],[alternative "y" "d"]] : List Frame)
  else none

private def multipleMatches : Profile := {structural with matchGrounded := choices}

/-- Later child witnesses are the outer loop of the product. A
seed-major product contains the same records in a different order. -/
theorem recursive_choice_product_is_child_major :
    evaluate multipleMatches 12 (.atoms (.expression .active [.grounded firstObject,.grounded secondObject])
      (.expression .active [.symbol "A",.symbol "B"])) =
      some ([[alternative "x" "a",alternative "y" "c"],
         [alternative "x" "b",alternative "y" "c"],
         [alternative "x" "a",alternative "y" "d"],
         [alternative "x" "b",alternative "y" "d"]] : List Frame) := by cbv

private def packet := capture [] [(retainedTerm,stored),(retainedTerm,stored)]

theorem restored_duplicates_are_unread :
    restore structural 12 packet.2 caller packet.1 = some (.ready [(retainedTerm,result),(retainedTerm,result)]) := by cbv

theorem malformed_suffix_does_not_publish_a_valid_prefix :
    restore structural 12 packet.2 caller
      (.expression .active [pair retainedTerm (handle 0),pair retainedTerm (.int 1)]) = some .malformed := by cbv

private def first : Frame := [newlyAssigned "p" (.expression .held [.symbol "F",.var "q"])]
private def second : Frame := [newlyAssigned "q" (.expression .held [.symbol "G",.var "p"])]
private def pressure := capture [] [(retainedTerm,first)]

theorem loop_refusal_cutoff_and_empty_packet_are_distinct :
    looping first = false ∧ looping second = false ∧
      restore structural 6 pressure.2 second pressure.1 = some (.ready []) ∧
      restore structural 0 pressure.2 second pressure.1 = none ∧
      restore structural 0 pressure.2 second (.expression .active []) = some (.ready []) := by cbv

private def nativeEquality : RawBindingSnapshots.Equality.GroundDecision := fun l r =>
  some ((Value.grounded l).erase == (Value.grounded r).erase)

private def aliasClasses : Frame := [⟨["x","y"],"x",none⟩]
private def separateClasses : Frame := [⟨["y"],"y",none⟩,⟨["x"],"x",none⟩]
private def refFrame (index : Nat) : Frame := [newlyAssigned "ref" (.grounded (handle index))]
private def history : RawBindingSnapshots.Store := [aliasClasses,separateClasses,refFrame 0,refFrame 1]
private def prefixPacket := capture history [(retainedTerm,[])]
private def nestedPacket := capture history [(retainedTerm,[]),(retainedTerm,refFrame 2)]

theorem restoration_uses_nested_payload_equality_not_handle_identity :
    restoreAt structural nativeEquality 6 24 nestedPacket.2 (refFrame 3) nestedPacket.1 =
      some (.ready [(retainedTerm,refFrame 3),(retainedTerm,refFrame 2)]) ∧
    restore structural 6 nestedPacket.2 (refFrame 3) nestedPacket.1 =
      some (.ready [(retainedTerm,refFrame 3)]) := by cbv

theorem unfinished_equality_does_not_publish_the_previous_occurrence :
    restoreAt structural nativeEquality 6 2 prefixPacket.2 (refFrame 3) prefixPacket.1 =
      some (.ready [(retainedTerm,refFrame 3)]) ∧
    restoreAt structural nativeEquality 6 2 nestedPacket.2 (refFrame 3) nestedPacket.1 = none := by cbv

#print axioms nested_reconciliation_keeps_the_patch_mark
#print axioms unequal_payloads_reconcile_without_early_alias
#print axioms a_later_member_links_to_the_previous_visit
#print axioms recursive_choice_product_is_child_major
#print axioms restored_duplicates_are_unread
#print axioms malformed_suffix_does_not_publish_a_valid_prefix
#print axioms loop_refusal_cutoff_and_empty_packet_are_distinct
#print axioms restoration_uses_nested_payload_equality_not_handle_identity
#print axioms unfinished_equality_does_not_publish_the_previous_occurrence

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawSnapshotRestore.Controls
