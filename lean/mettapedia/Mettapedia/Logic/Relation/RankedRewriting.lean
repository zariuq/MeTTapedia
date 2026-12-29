module

public import Mettapedia.Logic.Relation.IndependentNormalization
public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Data.Finset.Basic

/-!
# Termination by occurrence ranks and normalization of unary set updates

An occurrence rank can be the pair of a rule stratum and the size of a
strictly decreasing field. One consumed occurrence has to dominate all
the products of a step. Other consumed occurrences are unconstrained.

In a set, a product can coincide with a surviving element. For a rule
determined by a single consumed element and a fixed environment we use
the set of terminal descendants as an invariant. This accounts for
collisions even when there is no one-step diamond.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation.RankedRewriting

open _root_.Relation
open StrategyNeed (Terminates results)

universe u v w
variable {Item : Type u} {Rank : Type v} {State : Type w}
  [Preorder Rank] [WellFoundedLT Rank]

/-- A sufficient condition on each actual firing. The unconsumed portion
includes all the read-only occurrences. -/
theorem terminates (R : State → State → Prop) (items : State → Multiset Item) (rank : Item → Rank)
    (decreases : ∀ ⦃s t⦄, R s t → ∃ rest consumed produced,
      items s = rest + consumed ∧ items t = rest + produced ∧
        ∃ driver ∈ consumed, ∀ b ∈ produced, rank b < rank driver)
    (s : State) : Terminates R s := by
  unfold Terminates
  refine (Subrelation.wf ?_ (InvImage.wf (fun x => (items x).map rank)
    Multiset.wellFounded_isDershowitzMannaLT)).apply s
  · intro y x edge
    change Multiset.IsDershowitzMannaLT ((items y).map rank) ((items x).map rank)
    obtain ⟨rest, consumed, produced, before, after, driver, used, smaller⟩ := decreases edge
    rw [before, after, Multiset.map_add, Multiset.map_add]
    refine ⟨rest.map rank, produced.map rank, consumed.map rank, ?_, rfl, rfl, ?_⟩
    · have h : rank driver ∈ consumed.map rank := Multiset.mem_map.mpr ⟨driver, used, rfl⟩
      intro empty
      rw [empty] at h
      exact Multiset.notMem_zero _ h
    · intro v hv
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hv
      exact ⟨rank driver, Multiset.mem_map.mpr ⟨driver, used, rfl⟩, smaller b hb⟩

namespace Unary

variable [DecidableEq Item] (out : Item → Option (Finset Item))

/-- The selected rewrites replace one enabled element with its products.
A missing rule and a rule producing the empty set are different. -/
def Step (s t : Finset Item) : Prop :=
  ∃ x ∈ s, ∃ made, out x = some made ∧ t = s.erase x ∪ made

def Child (x y : Item) : Prop := ∃ made, out x = some made ∧ y ∈ made

/-- All terminal descendants of the initial elements, with duplicates
forgotten. One element may have many descendants or none. -/
def leaves (s : Finset Item) : Set Item :=
  {y | out y = none ∧ ∃ x ∈ s, ReflTransGen (Child out) x y}

variable {out} {s t : Finset Item}

theorem Step.leaves_eq (edge : Step out s t) : leaves out s = leaves out t := by
  obtain ⟨x, hx, made, rule, rfl⟩ := edge
  ext y
  constructor
  · rintro ⟨stop, a, member, path⟩
    refine ⟨stop, ?_⟩
    by_cases same : a = x
    · subst a
      rcases path.cases_head with rfl | ⟨b, ⟨other, second, child⟩, tail⟩
      · simp [stop] at rule
      · rw [rule] at second
        cases second
        exact ⟨b, Finset.mem_union_right _ child, tail⟩
    · exact ⟨a, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨same, member⟩), path⟩
  · rintro ⟨stop, a, member, path⟩
    refine ⟨stop, ?_⟩
    rcases Finset.mem_union.mp member with before | child
    · exact ⟨a, (Finset.mem_erase.mp before).2, path⟩
    · exact ⟨x, hx, .head ⟨made, rule, child⟩ path⟩

theorem normal_iff : IsNormal (Step out) s ↔ ∀ x ∈ s, out x = none := by
  constructor
  · intro normal x hx
    cases rule : out x with
    | none => rfl
    | some made => exact (normal _ ⟨x, hx, made, rule, rfl⟩).elim
  · rintro stop _ ⟨x, hx, made, rule, _⟩
    rw [stop x hx] at rule
    cases rule

theorem leaves_normal (stop : IsNormal (Step out) t) : leaves out t = ↑t := by
  ext y
  constructor
  · rintro ⟨_, x, hx, path⟩
    rcases path.cases_head with eq | ⟨_, ⟨_, next, _⟩, _⟩
    · exact eq ▸ hx
    · rw [normal_iff.mp stop x hx] at next
      cases next
  · intro member
    exact ⟨normal_iff.mp stop y member, y, member, .refl⟩

theorem endpoint (done : IsNormalFormOf (Step out) s t) : leaves out s = ↑t := by
  obtain ⟨steps, stop⟩ := done
  have invariant : leaves out s = leaves out t := by
    clear stop
    induction steps with
    | refl => rfl
    | tail _ edge ih => exact ih.trans edge.leaves_eq
  exact invariant.trans (leaves_normal stop)

theorem finite (rank : Item → Rank)
    (smaller : ∀ ⦃x y⦄, Child out x y → rank y < rank x) (start : Finset Item) :
    Terminates (Step out) start := by
  apply terminates (Step out) Finset.val rank _ start
  rintro a _ ⟨x, hx, made, rule, rfl⟩
  refine ⟨(a.erase x).val, {x}, (made \ a.erase x).val, ?_, ?_, x, Multiset.mem_singleton.mpr rfl, ?_⟩
  · rw [add_comm, Multiset.singleton_add, Finset.erase_val]
    exact (Multiset.cons_erase hx).symm
  · have eq := Finset.disjUnion_eq_union (a.erase x) (made \ a.erase x) Finset.disjoint_sdiff
    rw [Finset.union_sdiff_self_eq_union] at eq
    rw [← eq]
    rfl
  · intro y hy
    exact smaller ⟨_, rule, (Finset.mem_sdiff.mp hy).1⟩

/-- All schedules terminate at the same finite set. Its members are
exactly those irreducible items reachable from an initial item. -/
theorem unique_result (rank : Item → Rank)
    (smaller : ∀ ⦃x y⦄, Child out x y → rank y < rank x) (start : Finset Item) :
    ∃ final : Finset Item, results (Step out) start = {final} ∧ leaves out start = ↑final := by
  obtain ⟨final, steps, stop⟩ := exists_normalForm_of_acc (finite rank smaller start)
  have reached : IsNormalFormOf (Step out) start final := ⟨steps, stop⟩
  refine ⟨final, ?_, endpoint reached⟩
  ext other
  change IsNormalFormOf (Step out) start other ↔ other = final
  constructor
  · intro another
    exact Finset.coe_injective ((endpoint another).symm.trans (endpoint reached))
  · rintro rfl
    exact reached

end Unary

end Mettapedia.Logic.Relation.RankedRewriting
