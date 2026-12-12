module

public import Mettapedia.Languages.MeTTa.OSLFCore.Atom

/-! The finite lists of subatoms of MeTTa syntax, with the atom itself
first. Closure under children is independent of matching or typing. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.OSLFCore

mutual

def subatomList : Atom → List Atom
  | .symbol name => [.symbol name]
  | .var name => [.var name]
  | .grounded value => [.grounded value]
  | .expression atoms => .expression atoms :: subatomLists atoms

def subatomLists : List Atom → List Atom
  | [] => []
  | atom :: atoms => subatomList atom ++ subatomLists atoms

end

theorem self_mem_subatomList (atom : Atom) : atom ∈ subatomList atom := by
  cases atom <;> simp [subatomList]

theorem subatomList_subset_of_mem {atom : Atom} :
    ∀ {atoms : List Atom}, atom ∈ atoms → subatomList atom ⊆ subatomLists atoms
  | [], member => by cases member
  | first :: rest, member => by
    intro sub inner
    rcases List.mem_cons.mp member with rfl | inRest
    · exact List.mem_append_left _ inner
    · exact List.mem_append_right _ (subatomList_subset_of_mem inRest inner)

theorem subset_subatomLists (terms : List Atom) : terms ⊆ subatomLists terms :=
  fun _ present => subatomList_subset_of_mem present (self_mem_subatomList _)

mutual

theorem children_subatomList :
    ∀ (atom : Atom) {items : List Atom}, Atom.expression items ∈ subatomList atom → items ⊆ subatomList atom
  | .symbol _, _, member | .var _, _, member | .grounded _, _, member => by
    simp [subatomList] at member
  | .expression atoms, _, member => by
    simp only [subatomList, List.mem_cons] at member
    intro child present
    apply List.mem_cons_of_mem
    rcases member with same | nested
    · cases same
      exact subset_subatomLists _ present
    · exact children_subatomLists atoms nested present

theorem children_subatomLists :
    ∀ (terms : List Atom) {items : List Atom}, Atom.expression items ∈ subatomLists terms → items ⊆ subatomLists terms
  | [], _, member => by cases member
  | first :: rest, _, member => by
    intro child present
    rcases List.mem_append.mp member with inside | later
    · exact List.mem_append_left _ (children_subatomList first inside present)
    · exact List.mem_append_right _ (children_subatomLists rest later present)

end

end Mettapedia.Languages.MeTTa.OSLFCore
