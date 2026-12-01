import Mettapedia.Languages.MeTTa.SpaceTheory.HEModuleTypeReadRenaming

/-!
# Ordered module type readback with fresh coordinates

Two local occurrences and one imported occurrence use actual edited
spaces. Their type bodies contain private variables, so matching only
the visible constructor heads would not establish the readback law.
-/

set_option autoImplicit false
set_option maxRecDepth 2600
set_option maxHeartbeats 4000000

namespace Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply)
open Spec.Type.RuntimeRefinement (renameTypeVars)
open Spec.Eval.Entry (Value)
open RawBindingReconciliation (Profile structural structural_renaming termSupport)
open IndexedSpaceQuery (ProfileRenamingOn)
open OrderedSpaceReads (Reader QueryTarget RelatedRequest ReaderRenamingOn editedReader editedReader_renaming
  moduleReader supportOrder_renaming)
open IndexedSpaceEdits (Capabilities replay)
open RawBindingNarrowing (supportOrder)

private def compareWritten (first second : Value) : Bool := first.erase == second.erase
private def capabilities : Capabilities := ⟨fun _ => .localEquality,fun a b => some (compareWritten a b),compareWritten⟩

private def assignment (owner : String) : Value :=
  .expression .active [.symbol ":",.expression .active [.symbol "Tagged",.var "slot"],
    .expression .active [.symbol owner,.var "parameter"]]

private def ownSpace : IndexedSpaceEdits.Snapshot :=
  (replay capabilities [.add (assignment "Local"),.add (assignment "Local")] .empty).getD .empty
private def dependencySpace : IndexedSpaceEdits.Snapshot :=
  (replay capabilities [.add (assignment "Imported")] .empty).getD .empty

private def own : Reader := editedReader capabilities ownSpace supportOrder
private def imported : Reader := editedReader capabilities dependencySpace supportOrder
private def shallowImport : Reader := fun profile _ => imported profile 0

private def request (supply : Supply) : QueryTarget :=
  ⟨.expression .active [.symbol ":",.expression .active [.symbol "Tagged",.symbol "Item"],.var "out"],"out",supply⟩
private def firstSupply : Supply := ⟨["out","slot#0"],0⟩
private def secondSupply : Supply := ⟨["out"],11⟩
private def observed (supply : Supply) : Option Reply :=
  read (moduleReader own [imported]) structural 16 .assignment (request supply)

private def typeHeads (word : Option Reply) : Option (List String) :=
  word.map fun (types,_) => types.map fun
    | .expression (.symbol head :: _) => head
    | _ => "not-an-expression"

theorem local_duplicates_precede_imports_in_both_supplies :
    typeHeads (observed firstSupply) = some ["Local","Local","Imported"] ∧
    typeHeads (observed secondSupply) = some ["Local","Local","Imported"] ∧
    typeHeads (read (moduleReader imported [own]) structural 16 .assignment (request firstSupply)) =
      some ["Imported","Local","Local"] := by cbv

theorem a_suspended_dependency_does_not_publish_the_local_word :
    typeHeads (read own structural 16 .assignment (request firstSupply)) = some ["Local","Local"] ∧
    read (moduleReader own [shallowImport]) structural 16 .assignment (request firstSupply) = none := by cbv

theorem the_type_words_expose_different_private_spellings :
    (observed firstSupply).map (List.map atomVariables ∘ Prod.fst) ≠
      (observed secondSupply).map (List.map atomVariables ∘ Prod.fst) := by
  cbv
  decide

private theorem profiles : ProfileRenamingOn (Equiv.refl String) ["out"] structural structural :=
  fun map _ => structural_renaming map

private theorem requests : RelatedRequest (Equiv.refl String) ["out"] (request firstSupply) (request secondSupply) := by
  refine ⟨(Value.rename_id _).symm,rfl,?_,List.mem_cons_self,?_,?_⟩
  · have names : termSupport (request firstSupply).term = ["out"] := by cbv
    rw [names]
    exact fun _ member => member
  · simp [request,firstSupply]
  · simp [request,secondSupply]

private theorem localReader : ReaderRenamingOn (Equiv.refl String) ["out"] structural structural 16 own own :=
  editedReader_renaming profiles 16 capabilities ownSpace (supportOrder_renaming _ _)

private theorem importReader : ReaderRenamingOn (Equiv.refl String) ["out"] structural structural 16 imported imported :=
  editedReader_renaming profiles 16 capabilities dependencySpace (supportOrder_renaming _ _)

theorem the_actual_module_type_word_transports_its_private_variables :
    ∃ (p : Equiv.Perm String) (types : List Atom) (first second : Supply),
      p "out" = "out" ∧ observed firstSupply = some (types,first) ∧
      observed secondSupply = some (types.map (renameTypeVars p),second) := by
  obtain ⟨p,_,scope,_,transport⟩ :=
    read_module_related localReader (.cons importReader .nil) .assignment requests
  cases found : observed firstSupply with
  | none =>
    have heads := local_duplicates_precede_imports_in_both_supplies.1
    rw [found] at heads
    cases heads
  | some reply =>
    obtain ⟨types,first⟩ := reply
    obtain ⟨second,renamed,_,_⟩ := transport types first found
    exact ⟨p,types,first,second,scope.agrees "out" List.mem_cons_self,rfl,renamed⟩

#print axioms local_duplicates_precede_imports_in_both_supplies
#print axioms a_suspended_dependency_does_not_publish_the_local_word
#print axioms the_type_words_expose_different_private_spellings
#print axioms the_actual_module_type_word_transports_its_private_variables

end Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls
