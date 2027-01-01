module

public import Mettapedia.Machines.Cursor.JointComponents

/-!
# Removing compulsory firings from maximal search

A group with no internal or external conflicts contributes exactly
once to every maximal step. Only the rest needs a choice. When the
budget counts all admissible nonempty subsets, its cost still includes
every subset of the compulsory group. Division tests the budget before
forming the large product.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.JointChoices.Plan

variable {α : Type*} [DecidableEq α] (p : Plan α)
    {s t : Finset α}

theorem force (free : p.Feasible s) (separate : ∀ i ∈ s, ∀ j ∈ t, p.fits i j)
    (u : Finset α) :
    u ∈ p.search (s ∪ t) ∅ ↔ ∃ v ∈ p.search t ∅, u = s ∪ v := by
  constructor
  · intro choice
    have required : s ⊆ u := by
      intro i hi
      apply p.isolated_chosen (Finset.mem_union_left t hi) _ choice
      intro j hj ne
      exact (Finset.mem_union.mp hj).elim (fun inside => free _ hi _ inside ne)
        (fun inside => separate _ hi _ inside)
    obtain ⟨le,fit,blocked⟩ := (p.search_exact _ _ _).mp choice
    have split : u = s ∪ (u ∩ t) := by
      ext i
      simp only [Finset.mem_union,Finset.mem_inter]
      exact ⟨fun h => (Finset.mem_union.mp (le h)).imp_right fun z => ⟨h,z⟩,
        fun h => h.elim (@required i) And.left⟩
    refine ⟨u ∩ t,(p.search_exact _ _ _).mpr ⟨Finset.inter_subset_right,
      p.feasible_down Finset.inter_subset_left fit,?_⟩,split⟩
    rw [Finset.union_empty]
    intro i hi ok
    apply blocked i (Finset.mem_union_left ∅ (Finset.mem_union_right _ hi))
    intro j inU
    rcases Finset.mem_union.mp (le inU) with left|right
    · exact p.swap (separate _ left _ hi)
    · exact ok j (Finset.mem_inter.mpr ⟨inU,right⟩)
  · rintro ⟨v,picked,rfl⟩
    obtain ⟨le,fit,blocked⟩ := (p.search_exact _ _ _).mp picked
    apply (p.search_exact _ _ _).mpr
    refine ⟨Finset.union_subset_union (Finset.Subset.refl _) le,?_,?_⟩
    · intro i hi j hj ne
      rcases Finset.mem_union.mp hi with a|b <;> rcases Finset.mem_union.mp hj with c|d
      · exact free _ a _ c ne
      · exact separate _ a _ (le d)
      · exact p.swap (separate _ c _ (le b))
      · exact fit _ b _ d ne
    · rw [Finset.union_empty]
      intro i inside all
      rcases Finset.mem_union.mp inside with left|right
      · exact p.once i (all i (Finset.mem_union_left _ left))
      · exact blocked _ (Finset.mem_union_left _ right)
          (fun j hj => all _ (Finset.mem_union_right _ hj))

theorem force_cost (free : p.Feasible s) (separate : ∀ i ∈ s, ∀ j ∈ t, p.fits i j) :
    p.charge (s ∪ t) + 1 = 2^s.card * (p.charge t + 1) := by
  have adjust (v : Finset α) : p.charge v + 1 = (p.family v).card :=
    Nat.sub_add_cancel (p.family_pos _)
  rw [adjust,adjust,p.components _ _ separate,(p.independent free).1]

theorem force_budget (free : p.Feasible s) (separate : ∀ i ∈ s, ∀ j ∈ t, p.fits i j)
    (room : Nat) :
    p.charge (s ∪ t) ≤ room ↔ p.charge t + 1 ≤ (room + 1) / 2^s.card := by
  rw [Nat.le_div_iff_mul_le (by exact Nat.two_pow_pos _),Nat.mul_comm,
    ← p.force_cost free separate]
  omega

/-- An empty remainder still contributes the empty local choice. -/
theorem no_search (free : p.Feasible s) :
    p.search s ∅ = {s} ∧ p.charge s + 1 = 2^s.card := by
  obtain ⟨cost,all⟩ := p.independent free
  constructor
  · ext t
    rw [p.search_exact,all,Finset.mem_singleton]
  · exact (Nat.sub_add_cancel (p.family_pos _)).trans cost

/-- A word-sized test for the residual allowance. In particular at the
largest word value the test never has to form its successor. -/
def shrinkRoom : Nat → Nat → Option Nat
  | 0, room => some room
  | _+1, 0 => none
  | k+1, room+1 => shrinkRoom k (room / 2)

theorem shrink_exact (k room rest : Nat) :
    (∃ limit, shrinkRoom k room = some limit ∧ rest ≤ limit) ↔
      2^k * (rest+1) ≤ room+1 := by
  induction k generalizing room with
  | zero => simp [shrinkRoom]
  | succ k ih =>
    cases room with
    | zero =>
      have pos : 0 < 2^k * (rest+1) := Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos rest)
      rw [shrinkRoom,Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc 2 (2^k)]
      exact iff_of_false (by simp) (by omega)
    | succ r =>
      rw [shrinkRoom,ih,Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc 2 (2^k)]
      omega

theorem shrink_steps (k room : Nat) (bounded : room < 2^64) (more : 64 < k) :
    shrinkRoom k room = none := by
  have huge := Nat.pow_le_pow_right (n := 2) (by decide) (show 65 ≤ k by omega)
  cases eq : shrinkRoom k room with
  | none => rfl
  | some limit =>
    have fits := (shrink_exact k room 0).mp ⟨_,eq,Nat.zero_le limit⟩
    rw [Nat.mul_one] at fits
    omega

theorem shift_budget (free : p.Feasible s) (separate : ∀ i ∈ s, ∀ j ∈ t, p.fits i j)
    (room : Nat) :
    p.charge (s ∪ t) ≤ room ↔
      ∃ limit, shrinkRoom s.card room = some limit ∧ p.charge t ≤ limit := by
  rw [shrink_exact,← p.force_cost free separate]
  omega

theorem last_word :
    shrinkRoom 64 (2^64-1) = some 0 ∧ shrinkRoom 65 (2^64-1) = none ∧
      shrinkRoom 64 (2^64-2) = none := by decide +kernel

end Mettapedia.Machines.Cursor.JointChoices.Plan
