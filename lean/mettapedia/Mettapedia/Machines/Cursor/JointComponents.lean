module

public import Mettapedia.Machines.Cursor.JointChoices
public import Mathlib.Logic.Relation

/-!
# Maximal choices are products of local choices

The components are those of the incompatibility graph on the
currently available match occurrences. Isolated vertices must fire.
Different components can choose independently. Combining their
answers needs neither a global subset search nor a choice of one
arbitrary winner for the whole graph.

The proof works for a coarser partition too, so grouping several
components into a single task is sound. A grouping cannot split an
edge. The accounting for all feasible subsets is separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.JointChoices.Plan

variable {α β : Type*} [DecidableEq α] (p : Plan α)

/-- A partition can be supplied by a different representation of the
conflicts, such as a graph on the resources claimed by the matches. -/
def Separates (s : Finset α) (key : α → β) :=
  ∀ i ∈ s, ∀ j ∈ s, key i ≠ key j → p.fits i j

variable [DecidableEq β]

def part (key : α → β) (s : Finset α) (k : β) := s.filter (fun i => key i = k)

theorem split_maximal {s : Finset α} {key : α → β} (ok : p.Separates s key) (t : Finset α) :
    t ∈ p.search s ∅ ↔ ∀ k, part key t k ∈ p.search (part key s k) ∅ := by
  simp only [search_exact,Completes,Finset.union_empty]
  constructor
  · rintro ⟨le,fit,blocked⟩ k
    refine ⟨fun i hi => Finset.mem_filter.mpr ⟨le (Finset.mem_filter.mp hi).1,
      (Finset.mem_filter.mp hi).2⟩,p.feasible_down (Finset.filter_subset _ _) fit,?_⟩
    intro i hi free
    obtain ⟨available,here⟩ := Finset.mem_filter.mp hi
    apply blocked i available
    intro j chosen
    by_cases same : key j = k
    · exact free j (Finset.mem_filter.mpr ⟨chosen,same⟩)
    · exact ok i available j (le chosen) (fun eq => same (eq.symm.trans here))
  · intro all
    have le : t ⊆ s := by
      intro i inside
      have mem := (all (key i)).1 (Finset.mem_filter.mpr ⟨inside,rfl⟩)
      exact (Finset.mem_filter.mp mem).1
    refine ⟨le,?_,?_⟩
    · intro i hi j hj ne
      by_cases same : key i = key j
      · exact (all (key j)).2.1 i (Finset.mem_filter.mpr ⟨hi,same⟩)
          j (Finset.mem_filter.mpr ⟨hj,rfl⟩) ne
      · exact ok i (le hi) j (le hj) same
    · intro i hi free
      apply (all (key i)).2.2 i (Finset.mem_filter.mpr ⟨hi,rfl⟩)
      exact fun j hj => free j (Finset.mem_filter.mp hj).1

def Choice (s : Finset α) := {t // t ∈ p.search s ∅}

theorem Choice.inside {p : Plan α} {s : Finset α} (x : p.Choice s) : x.val ⊆ s :=
  ((p.search_exact _ _ _).mp x.property).1

def combine (key : α → β) (s : Finset α)
    (pick : ∀ k, p.Choice (part key s k)) : Finset α :=
  s.filter (fun i => i ∈ (pick (key i)).val)

theorem recover (key : α → β) (s : Finset α) (pick : ∀ k, p.Choice (part key s k)) (k : β) :
    part key (p.combine key s pick) k = (pick k).val := by
  ext i
  simp only [part,combine,Finset.mem_filter]
  constructor
  · rintro ⟨⟨_,chosen⟩,rfl⟩
    exact chosen
  · intro hit
    obtain ⟨inside,here⟩ := Finset.mem_filter.mp ((pick k).inside hit)
    subst k
    exact ⟨⟨inside,hit⟩,rfl⟩

/-- All choices of one local maximal set per part give a global
maximal set. The inverse projections retain each local decision. -/
def product {s : Finset α} {key : α → β} (ok : p.Separates s key) :
    p.Choice s ≃ (∀ k, p.Choice (part key s k)) where
  toFun t k := ⟨_,(p.split_maximal ok _).mp t.property k⟩
  invFun pick := ⟨p.combine key s pick,(p.split_maximal ok _).mpr (fun k => by
    rw [recover]; exact (pick k).property)⟩
  left_inv t := by
    apply Subtype.ext
    ext i
    change i ∈ p.combine key s (fun k => ⟨_,(p.split_maximal ok _).mp t.property k⟩) ↔ _
    simp only [combine,part,Finset.mem_filter,and_true]
    exact ⟨fun h => h.2,fun h => ⟨t.inside h,h⟩⟩
  right_inv pick := by
    funext k
    exact Subtype.ext (p.recover key s pick k)

/-- Reachability through conflicts in the current group, including
the empty path at an isolated vertex. -/
def Edge (s : Finset α) (i j : α) := i ∈ s ∧ j ∈ s ∧ i ≠ j ∧ ¬ p.fits i j

def connected (s : Finset α) : Setoid α := Relation.EqvGen.setoid (p.Edge s)

def component (s : Finset α) (i : α) : Quotient (p.connected s) :=
  Quotient.mk _ i

omit [DecidableEq α] in
theorem separate_components (s : Finset α) : p.Separates s (p.component s) := by
  intro i hi j hj diff
  by_contra clash
  exact diff (Quotient.sound (Relation.EqvGen.rel _ _ ⟨hi,hj,fun eq => diff (eq ▸ rfl),clash⟩))

noncomputable def component_product (s : Finset α) :
    p.Choice s ≃ (∀ k, p.Choice (by
      classical
      exact part (p.component s) s k)) := by
  classical
  exact p.product (p.separate_components s)

theorem isolated_chosen {s t : Finset α} {i : α} (inside : i ∈ s)
    (isolated : ∀ j ∈ s, i ≠ j → p.fits i j) (chosen : t ∈ p.search s ∅) : i ∈ t := by
  obtain ⟨le,_,blocked⟩ := (p.search_exact _ _ _).mp chosen
  by_contra missing
  exact blocked i (Finset.mem_union_left _ inside)
    (fun j hj => isolated j (le hj) fun h => missing (h ▸ hj))

end Mettapedia.Machines.Cursor.JointChoices.Plan
