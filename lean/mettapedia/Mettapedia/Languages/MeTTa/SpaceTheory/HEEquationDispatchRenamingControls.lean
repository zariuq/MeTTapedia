import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationDispatchRenaming

/-!
# Equation dispatch with imports, held operands and a retained range

Both sources are actual edited spaces. The call's declared range
mentions a coordinate absent from the matched syntax, and the
returned bodies distinguish the repeated held operand from the import.
-/

set_option autoImplicit false
set_option maxRecDepth 2600
set_option maxHeartbeats 4500000

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery.DispatchRenamingControls

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Spec.Eval.Entry (Value)
open HERawEquationEntry (Call)
open OrderedSpaceReads (Reader ReaderRenamingOn editedReader editedReader_renaming supportOrder_renaming moduleReader)
open IndexedSpaceQuery (ProfileRenamingOn RelatedQueryWord)
open RawBindingReconciliation (structural structural_renaming newlyAssigned)
open RawBindingNarrowing (supportOrder)

private def equal (first second : Value) : Bool := first.erase == second.erase
private def capabilities : IndexedSpaceEdits.Capabilities := ⟨fun _ => .localEquality,fun a b => some (equal a b),equal⟩

private def rule (body : Value) : Value :=
  .expression .active [.symbol "=",.expression .active [.symbol "f",.var "operand"],body]

private def localSpace : IndexedSpaceEdits.Snapshot :=
  (IndexedSpaceEdits.replay capabilities [.add (rule (.var "operand")),.add (rule (.var "operand"))] .empty).getD .empty
private def importedSpace : IndexedSpaceEdits.Snapshot :=
  (IndexedSpaceEdits.replay capabilities [.add (rule (.symbol "Imported"))] .empty).getD .empty
private def own : Reader := editedReader capabilities localSpace supportOrder
private def imported : Reader := editedReader capabilities importedSpace supportOrder
private def shallowImport : Reader := fun profile _ => imported profile 0

private def held : Value := .expression .held [.symbol "quoted",.var "visible"]
private def call : Call := ⟨.expression .active [.symbol "f",held],.expression [.symbol "Range",.var "tau"],
  [.var "tau"],["visible"],[newlyAssigned "caller" (.symbol "left-binding")]⟩
private def visible := ["visible","caller"]
private def firstSupply : Supply := ⟨"query-result#0" :: visible,0⟩
private def secondSupply : Supply := ⟨visible,19⟩
private def comparisonDepth : Nat := 4

private def runDispatch (supply : Supply) : Option (Dispatch × Supply) :=
  dispatchFrom (moduleReader own [imported]) structural comparisonDepth call supply

private def reportDecision : Dispatch → Option (Atom × List (Nat × Value))
  | .unchanged _ => none
  | .bodies range first rest => some (range,(first :: rest).map fun hit => (hit.position,hit.result))

private def reports (value : Option (Dispatch × Supply)) : Option (Atom × List (Nat × Value)) :=
  value.bind (reportDecision ∘ Prod.fst)

private def expected : Atom × List (Nat × Value) :=
  (call.range,[(0,held),(1,held),(0,.symbol "Imported")])

private theorem firstReports : reports (runDispatch firstSupply) = some expected := by cbv
private theorem secondReports : reports (runDispatch secondSupply) = some expected := by cbv

theorem duplicate_local_bodies_keep_the_held_operand_before_the_imported_body :
    reports (runDispatch firstSupply) = some expected ∧ reports (runDispatch secondSupply) = some expected :=
  ⟨firstReports,secondReports⟩

theorem a_missing_dependency_does_not_turn_into_an_unmatched_call :
    dispatchFrom (moduleReader own [shallowImport]) structural comparisonDepth call firstSupply = none := by cbv

theorem the_query_inputs_can_agree_while_the_declared_range_differs :
    (call.rename (Equiv.swap "tau" "other-tau")).input = call.input ∧
      (call.rename (Equiv.swap "tau" "other-tau")).range ≠ call.range := by
  cbv
  decide

private theorem profile : ProfileRenamingOn (Equiv.refl String) visible structural structural :=
  fun map _ => structural_renaming map
private theorem localReader : ReaderRenamingOn (Equiv.refl String) visible structural structural comparisonDepth own own :=
  editedReader_renaming profile comparisonDepth capabilities localSpace (supportOrder_renaming _ _)
private theorem dependencyReader : ReaderRenamingOn (Equiv.refl String) visible structural structural comparisonDepth imported imported :=
  editedReader_renaming profile comparisonDepth capabilities importedSpace (supportOrder_renaming _ _)
theorem the_actual_module_dispatch_uses_one_map_fixing_the_operand_and_range :
    ∃ (p : Equiv.Perm String) (decision : Dispatch) (left right : Supply),
      p "visible" = "visible" ∧ p "tau" = "tau" ∧
      runDispatch firstSupply = some (decision,left) ∧
      runDispatch secondSupply = some (decision.rename p,right) := by
  obtain ⟨p,live,extendsNames,answer⟩ :=
    dispatchModule_related profile localReader (.cons dependencyReader .nil) call firstSupply secondSupply
      (by simp [firstSupply]) (by simp [secondSupply])
  rw [show call.rename (Equiv.refl String) = call from by cbv] at answer
  change RelatedQueryWord dispatchCoordinates p live (runDispatch firstSupply) (runDispatch secondSupply) at answer
  generalize original : runDispatch firstSupply = first at answer
  generalize shifted : runDispatch secondSupply = second at answer
  cases answer with
  | unfinished =>
    have seen := duplicate_local_bodies_keep_the_held_operand_before_the_imported_body.1
    rw [original] at seen
    cases seen
  | @completed decision left right _ _ _ =>
    exact ⟨p,decision,left,right,extendsNames.agrees "visible" (by simp [visible]),
      extendsNames.agrees "tau" (List.mem_append_right _ (call.range_supported (by
        change "tau" ∈ ["tau"]
        exact List.mem_cons_self))),rfl,rfl⟩

#print axioms duplicate_local_bodies_keep_the_held_operand_before_the_imported_body
#print axioms a_missing_dependency_does_not_turn_into_an_unmatched_call
#print axioms the_query_inputs_can_agree_while_the_declared_range_differs
#print axioms the_actual_module_dispatch_uses_one_map_fixing_the_operand_and_range

end Mettapedia.Languages.MeTTa.SpaceTheory.HERawSpaceQuery.DispatchRenamingControls
