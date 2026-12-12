module

public import Mettapedia.Algorithms.Compression.SharedGroundAliases
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PersistentParts

/-!
# A sealed parsed term graph cannot name a later child

When constructor keys use canonical child handles, having a child born
after a parsed prefix excludes an exact hit in that prefix. An all-old
child word has no such exclusion. This is a test about constructor
identities, not a way to compare unfolded terms with unrelated handles.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SealedTermAliases

open Mettapedia.Algorithms.Compression.CompactDag
open Mettapedia.Algorithms.Compression.SharedGroundAliases (child_after_word)

theorem late_child_excludes_a_parsed_parent {heap views} (layout : Layout heap views)
    (index : Nat) (tag : KolmogorovComplexity.BinString) (ports : List Nat) (child : Nat)
    (present : child ∈ ports) (later : views.length ≤ child) :
    heap[index]? ≠ some (Record.node tag ports) := by
  intro found
  obtain ⟨_, _, looked⟩ := layout.record found
  simp [resolve, child_after_word views ports child present later] at looked

theorem same_old_child_can_name_an_already_parsed_parent :
    let heap := [Record.leaf [], Record.node [] [0, 0]]
    ∃ views, Layout heap views ∧ heap[1]? = some (.node [] [0, 0]) := by
  refine ⟨[.leaf [], .node [] [.leaf [], .leaf []]], ?_, rfl⟩
  exact .push (.push .empty rfl) rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.SealedTermAliases
