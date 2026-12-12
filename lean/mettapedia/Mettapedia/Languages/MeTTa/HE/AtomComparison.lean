module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.UninterpretedVersions
public import Mettapedia.Logic.LP.VariantMatching

/-!
# Literal and ancestor comparison for HE types

HE uses one supplied grounded equality in both comparisons. Literal
comparison requires the same variable identities; ancestor comparison
uses one simultaneous partial bijection across the entire atom. Both
use the existing first-order variant traversal. The supplied ground
operation here is a total, pure comparison on the covered profile;
this is a decision law, not a claim about native invocations or faults.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.AtomComparison

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Logic.LP.VariantMatching

abbrev GroundEquality := GroundedValue → GroundedValue → Bool

def compareLeaf (ground : GroundEquality) : UnifyAtoms.Leaf → UnifyAtoms.Leaf → Bool
  | .sym first, .sym second => first == second
  | .gnd first, .gnd second => ground first second
  | _, _ => false

def literal (ground : GroundEquality) (first second : Atom) : Bool :=
  (collect [UnifyAtoms.encode first] [UnifyAtoms.encode second] (compareLeaf ground) (· == ·)).isSome

def equivalent (ground : GroundEquality) (first second : Atom) : Bool :=
  (solve [UnifyAtoms.encode first] [UnifyAtoms.encode second] (compareLeaf ground)).isSome

theorem equivalent_exact (ground : GroundEquality) (first second : Atom) :
    equivalent ground first second = true ↔
      ∃ pairs, Alignment (compareLeaf ground) (fun _ _ => true)
        [UnifyAtoms.encode first] [UnifyAtoms.encode second] pairs ∧ PartialBijection (σ := UnifyAtoms.sig) pairs := by
  simp only [← collect_alignment_iff]
  unfold equivalent solve
  cases result : collect [UnifyAtoms.encode first] [UnifyAtoms.encode second] (compareLeaf ground) with
  | none => simp
  | some pairs =>
    by_cases bijective : PartialBijection (σ := UnifyAtoms.sig) pairs
    · have accepted := (partialBijection?_eq_true pairs).mpr bijective
      simp [accepted,bijective]
    · have refused : partialBijection? pairs = false :=
        Bool.eq_false_of_not_eq_true (fun accepted => bijective ((partialBijection?_eq_true pairs).mp accepted))
      simp [refused,bijective]

theorem literal_exact (ground : GroundEquality) (first second : Atom) :
    literal ground first second = true ↔
      ∃ pairs, Alignment (σ := UnifyAtoms.sig) (compareLeaf ground) (· == ·)
        [UnifyAtoms.encode first] [UnifyAtoms.encode second] pairs := by
  simp only [literal,Option.isSome_iff_exists]
  constructor
  · rintro ⟨pairs,done⟩
    exact ⟨pairs,collected_aligns (σ := UnifyAtoms.sig) (compareLeaf ground) (· == ·) _ _ pairs done⟩
  · rintro ⟨pairs,aligned⟩
    exact ⟨pairs,aligned.collects⟩

theorem compareLeaf_structural : compareLeaf (· == ·) =
    fun first second => decide (first = second) := by
  funext first second
  cases first <;> cases second <;> simp [compareLeaf]
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]

theorem equivalent_structural (first second : Atom) :
    equivalent (· == ·) first second = (solve [UnifyAtoms.encode first] [UnifyAtoms.encode second]).isSome := by
  simp only [equivalent,compareLeaf_structural]

namespace Controls

def nested (first second : Atom) : Atom :=
  .expression [.symbol "P",first,.expression [.symbol "Q",second]]

theorem one_ancestor_renaming_crosses_the_nested_constructor :
    equivalent (· == ·) (nested (.var "x") (.var "x")) (nested (.var "y") (.var "y")) = true ∧
      literal (· == ·) (nested (.var "x") (.var "x")) (nested (.var "y") (.var "y")) = false := by cbv

theorem the_same_name_can_neither_split_nor_merge :
    equivalent (· == ·) (nested (.var "x") (.var "x")) (nested (.var "y") (.var "z")) = false ∧
      equivalent (· == ·) (nested (.var "x") (.var "z")) (nested (.var "y") (.var "y")) = false := by cbv

def advertisedEquality : GroundEquality
  | .custom "Shade" _, .custom "Shade" _ => true
  | first, second => first == second

theorem both_comparisons_use_the_declared_ground_equality :
    let old := Atom.grounded (.custom "Shade" "cool")
    let current := Atom.grounded (.custom "Shade" "warm")
    literal advertisedEquality old current = true ∧
      equivalent advertisedEquality (nested old (.var "x")) (nested current (.var "y")) = true ∧
      equivalent (· == ·) (nested old (.var "x")) (nested current (.var "y")) = false := by cbv

end Controls

#print axioms equivalent_exact
#print axioms literal_exact
#print axioms compareLeaf_structural
#print axioms equivalent_structural
#print axioms Controls.one_ancestor_renaming_crosses_the_nested_constructor
#print axioms Controls.the_same_name_can_neither_split_nor_merge
#print axioms Controls.both_comparisons_use_the_declared_ground_equality

end Mettapedia.Languages.MeTTa.HE.AtomComparison
