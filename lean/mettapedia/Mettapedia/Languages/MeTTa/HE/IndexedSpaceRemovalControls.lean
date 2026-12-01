import Mettapedia.Languages.MeTTa.HE.IndexedSpaceRemoval

/-! Exact spelling, equality fallback, and open removal decisions. -/

set_option autoImplicit false
set_option maxRecDepth 2400
set_option maxHeartbeats 2000000

namespace Mettapedia.Languages.MeTTa.HE.IndexedSpaceEdits.RemovalControls

open Spec.Eval.Entry (Value)

private def written (left right : Value) : Bool := left.erase == right.erase
private def integer : Value := .grounded (.int 1)
private def decimal : Value := .grounded (.custom "Float" "1.0")
private def isOne (v : Value) : Bool := written v integer || written v decimal
private def numeric : Capabilities := ⟨fun _ => .keyed,
    fun left right => some ((isOne left && isOne right) || written left right),written⟩

private def both := replay numeric [.add integer,.add decimal] .empty
private def removeDecimal (state : Snapshot) := state.removeWritten numeric decimal

theorem exactly_written_atom_is_removed_before_its_earlier_equal_spelling :
    ((both.bind removeDecimal).map Prod.snd) = some (some 1) ∧
      (((both.bind removeDecimal).bind (removeDecimal ∘ Prod.fst)).map Prod.snd) = some (some 0) := by cbv

private def pair (value : Value) (last : String) : Value := .expression .active [.symbol "f",value,.symbol last]
private def incompatibleSuffix := replay numeric [.add (pair integer "a"),.add (pair decimal "b")] .empty

theorem an_exact_spelling_without_the_written_suffix_allows_fallback :
    (incompatibleSuffix.bind fun state => state.removeWritten numeric (pair decimal "a")).map Prod.snd = some (some 0) := by cbv

private def cannotCompare : Capabilities := {numeric with equal := fun _ _ => none}

theorem exact_spelling_does_not_require_an_unreached_equal_spelling_check :
    (both.bind fun state => state.removeWritten cannotCompare decimal).map Prod.snd = some (some 1) := by cbv

private def unknown : Value := .grounded (.custom "Opaque" "unresolved")
private def wanted : Value := .grounded (.custom "Opaque" "target")
private def mixed : Capabilities := ⟨fun _ => .localEquality,
    fun left right => if written right unknown then none else some (written left right),written⟩
private def mixedSpace := replay mixed [.add unknown,.add wanted] .empty

theorem an_open_earlier_local_comparison_does_not_authorize_a_later_removal :
    (mixedSpace.bind fun state => state.removeWritten mixed wanted).map Prod.snd = none ∧
      (mixedSpace.bind fun state => state.removeWritten mixed (.var "x")).map Prod.snd = some none := by cbv

private def openPattern := pair (.var "x") "a"
private def onlyPattern := replay numeric [.add openPattern] .empty

theorem a_written_removal_does_not_unify_with_an_existing_pattern :
    (onlyPattern.bind fun state => state.removeWritten numeric (pair integer "a")).map Prod.snd = some none ∧
      (onlyPattern.bind fun state => state.removeWritten numeric openPattern).map Prod.snd = some (some 0) := by cbv

private def replaceDecimal (state : Snapshot) := state.replaceWritten numeric decimal (.symbol "new")

theorem replacement_adds_one_occurrence_after_removing_the_written_one :
    ((both.bind replaceDecimal).bind fun (state,changed) =>
      (state.read numeric RawBindingReconciliation.structural 12 (.var "q") ⟨[],0⟩).map
        (fun (word,_) => (changed,word.map Prod.fst,state.nextOccurrence))) = some (true,[0,2],3) := by cbv

theorem a_missing_replacement_target_does_not_insert_anything :
    (both.bind fun state => (state.replaceWritten numeric (.symbol "absent") (.symbol "new")).map
      (fun (after,changed) => (changed,after.nextOccurrence))) = some (false,2) := by cbv

#print axioms exactly_written_atom_is_removed_before_its_earlier_equal_spelling
#print axioms an_exact_spelling_without_the_written_suffix_allows_fallback
#print axioms exact_spelling_does_not_require_an_unreached_equal_spelling_check
#print axioms an_open_earlier_local_comparison_does_not_authorize_a_later_removal
#print axioms a_written_removal_does_not_unify_with_an_existing_pattern
#print axioms replacement_adds_one_occurrence_after_removing_the_written_one
#print axioms a_missing_replacement_target_does_not_insert_anything

end Mettapedia.Languages.MeTTa.HE.IndexedSpaceEdits.RemovalControls
