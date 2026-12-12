module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEModuleTypeReadRenaming
-- cbv/decide reduces Nat.repr in TypeReadSupply.freeSuffix
import all Init.Data.Repr

/-!
# Ordered module type readback with fresh coordinates

Two local occurrences and one imported occurrence use actual edited
spaces. Their type bodies contain private variables, so matching only
the visible constructor heads would not establish the readback law.
-/

@[expose] public section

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

protected def compareWritten (first second : Value) : Bool := first.erase == second.erase
open Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls (compareWritten)
protected def capabilities : Capabilities := ⟨fun _ => .localEquality,fun a b => some (compareWritten a b),compareWritten⟩
open Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls (capabilities)

protected def assignment (owner : String) : Value :=
  .expression .active [.symbol ":",.expression .active [.symbol "Tagged",.var "slot"],
    .expression .active [.symbol owner,.var "parameter"]]
open Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls (assignment)

protected def ownSpace : IndexedSpaceEdits.Snapshot :=
  (replay capabilities [.add (assignment "Local"),.add (assignment "Local")] .empty).getD .empty
open Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls (ownSpace)
protected def dependencySpace : IndexedSpaceEdits.Snapshot :=
  (replay capabilities [.add (assignment "Imported")] .empty).getD .empty
open Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls (dependencySpace)

protected def own : Reader := editedReader capabilities ownSpace supportOrder
open Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls (own)
protected def imported : Reader := editedReader capabilities dependencySpace supportOrder
open Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls (imported)
protected def shallowImport : Reader := fun profile _ => imported profile 0
open Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls (shallowImport)

protected def request (supply : Supply) : QueryTarget :=
  ⟨.expression .active [.symbol ":",.expression .active [.symbol "Tagged",.symbol "Item"],.var "out"],"out",supply⟩
open Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls (request)
protected def firstSupply : Supply := ⟨["out","slot#0"],0⟩
open Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls (firstSupply)
protected def secondSupply : Supply := ⟨["out"],11⟩
open Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls (secondSupply)
protected def observed (supply : Supply) : Option Reply :=
  read (moduleReader own [imported]) structural 16 .assignment (request supply)
open Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls (observed)

protected def typeHeads (word : Option Reply) : Option (List String) :=
  word.map fun (types,_) => types.map fun
    | .expression (.symbol head :: _) => head
    | _ => "not-an-expression"
open Mettapedia.Languages.MeTTa.HE.RawTypeQueries.ModuleRenamingControls (typeHeads)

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
