module

public import Mettapedia.Algorithms.ExhaustiveSearch

/-! Independent checked choices at ordered input occurrences. An empty
local cover leaves no complete vector; a declined input does not certify
an empty cover. Repeated inputs still give separate coordinates. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algorithms.ExhaustiveSearch.Cover

def consChoices {A B : Type*} {P : A → B → Prop} {head : A} {tail : List A}
    (first : Cover (P head)) (later : Cover (List.Forall₂ P tail)) : Cover (List.Forall₂ P (head :: tail)) :=
  ⟨first.values.flatMap (fun value => later.values.map (List.cons value)), fun out => by
    simp only [List.mem_flatMap, List.mem_map, first.exact, later.exact]
    constructor
    · rintro ⟨value, hit, rest, remaining, rfl⟩
      exact .cons hit remaining
    · intro valid
      cases valid with
      | cons hit tail => exact ⟨_, hit, _, tail, rfl⟩⟩

def pairChoices {A B : Type*} {P : A → B → Prop} (read : ∀ a, Option (Cover (P a))) :
    (inputs : List A) → Option (Cover (List.Forall₂ P inputs))
  | [] => some (Cover.singleton [] .nil (fun _ h => by cases h; rfl))
  | head :: tail => do
    let first ← read head
    let later ← pairChoices read tail
    return consChoices first later

end Mettapedia.Algorithms.ExhaustiveSearch.Cover
