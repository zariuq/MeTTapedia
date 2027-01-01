module

public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPollingCounted

/-!
# Controls for path-set optimization

The empty word and one nonempty word already separate the relevant
observations. The product has four occurrence pairs but only three
distinct serialized paths. A counted traversal recovers four answers.
Their order requires a different test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling.Controls

open Mettapedia.GSLT.Compilation.AnswerSearch.PortUse (Preserves)
open Mettapedia.Machines.Cursor.Polling
open Mettapedia.OSLF.PathMap.Trie
open Mettapedia.Data.List.PositionedOccurrences (readEnumeration)
open Bytes

def a : Word := FreeMonoid.of 1
def b : Word := FreeMonoid.of 2
def factor : List Word := [1,a]

theorem two_splits :
    factor.Nodup ∧ ¬UniqueSplit factor.toFinset factor.toFinset ∧
    (products factor factor).count a = 2 ∧ multiplicity factor factor a = 2 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  intro unique
  have wrong := unique 1 (by decide) a (by decide) a (by decide) 1 (by decide)
    ((one_mul _).trans (mul_one _).symm)
  exact (by decide : (1 : Word) ≠ a) wrong

theorem prefix_freedom_not_required :
    Zippy.PathPrefix 1 a ∧ UniqueSplit factor.toFinset {b} :=
  ⟨Zippy.pathPrefix_one _,by
    intro x _ y hy z _ w hw eq
    obtain rfl := Finset.mem_singleton.mp hy
    obtain rfl := Finset.mem_singleton.mp hw
    exact mul_right_cancel eq⟩

/-- A set identity can hold while the bag rewrite is false and the
first-answer rewrite is true. -/
theorem repeated_branch :
    Zippy.restrict (Zippy.wrap a {1} ∪ {a}) {a} = Zippy.wrap a {1} ∧
    ¬Preserves (offer (select {a} (tagged a [1] ++ [a]))) (offer (tagged a [1])) .bag ∧
    Preserves (offer (select {a} (tagged a [1] ++ [a]))) (offer (tagged a [1])) .first := by
  refine ⟨?_,?_,(drop_first_iff ..).mpr (.inl (by simp))⟩
  · rw [Zippy.restrict_union_singleton_iff]
    simp [Zippy.wrap_singleton]
  · rw [drop_bag_iff]
    exact fun h => h a (by simp) (Zippy.pathPrefix_refl _)

/-- The concrete sorted zipper may change the first answer without
changing the bag. -/
theorem empty_word_first :
    Preserves (offer ([a,1].map item)) (visit (table [a,1])) .bag ∧
    ¬Preserves (offer ([a,1].map item)) (visit (table [a,1])) .first := by
  refine ⟨(bag_iff_distinct (table_sorted _) (table_support _)).mpr (by decide),?_⟩
  intro h
  have le := (first_iff_least (table_sorted _) a (xs := [1]) (table_support _)).mp h
      1 List.mem_cons_self
  exact (by decide : ¬((1 : Word) = a ∨ a.toList < (1 : Word).toList)) le

def productTrie := table (products factor factor)

theorem product_index :
    (words productTrie).toFinset = Zippy.product factor.toFinset factor.toFinset :=
  (table_support _).trans (products_support ..)

theorem one_visit_loses_an_answer :
    ¬Preserves (offer ((products factor factor).map item)) (visit productTrie) .bag := by
  intro wrong
  rcases (product_admission (table_sorted _) product_index).mp wrong with left|right|both
  · cases left
  · cases right
  · exact two_splits.2.1 both.2.2

/-- Separate copy identities survive even though two project to a. -/
theorem counted_recovers_both :
    let count := multiplicity factor factor ∘ path
    let copies := Occurrences.expand count productTrie.entries
    Reads (Occurrences.pull ZipperPolling.pull count) .all
      (.seek (ZipperPolling.start productTrie)) (2 * ZipperPolling.nodes productTrie + 4)
      copies .exhausted (.seek (.leave [])) ∧
    copies.Nodup ∧ (copies.map payload).count a = 2 := by
  obtain ⟨trace,distinct,perm⟩ := product_drain (table_sorted _) product_index
  exact ⟨trace,distinct,(perm.count_eq _).trans two_splits.2.2.1⟩

theorem counts_do_not_order :
    Preserves (offer [a,b,a]) (offer [b,a,a]) .bag ∧
      ¬Preserves (offer [a,b,a]) (offer [b,a,a]) .first ∧
      readEnumeration [(b,1),(a,2),(a,0)] = some [a,b,a] ∧
      readEnumeration [(b,1),(a,0),(a,0)] = none := by
  rw [offer_bag,offer_first]
  exact ⟨List.Perm.swap _ _ _,by decide,by decide,by decide⟩

end Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling.Controls
