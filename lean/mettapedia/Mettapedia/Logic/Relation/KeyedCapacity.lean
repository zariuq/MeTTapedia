module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Lean.Elab.Tactic.Omega

/-!
# Capacity for independent sequential jobs

A key has a natural number of unit moves left. A round advances each
selected key once. The keys can be chosen afresh each round. There is
no affinity between keys and workers.

Two inequalities characterize feasibility at a deadline. An individual
key needs at most one slot per remaining round, and the total work has
to fit in the remaining worker slots. Checking the same inequalities
after an arbitrary candidate round gives the exact test for whether
that choice can still meet the deadline.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.Relation.KeyedCapacity

variable {Key : Type*} [DecidableEq Key]

def remaining (jobs : Key → ℕ) (selected : Finset Key) (i : Key) :=
  if i ∈ selected then jobs i - 1 else jobs i

/-- This round performs real work and uses at most the available workers. -/
structure Allowed (workers : ℕ) (jobs : Key → ℕ) (selected : Finset Key) : Prop where
  active : selected.Nonempty
  width : selected.card ≤ workers
  positive : ∀ i ∈ selected, 0 < jobs i

instance (workers : ℕ) (jobs : Key → ℕ) (selected : Finset Key) :
    Decidable (Allowed workers jobs selected) :=
  decidable_of_iff (selected.Nonempty ∧ selected.card ≤ workers ∧ ∀ i ∈ selected, 0 < jobs i)
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩, fun h => ⟨h.active,h.width,h.positive⟩⟩

/-- Each position in the plan is one simultaneous round. -/
inductive Plan (workers : ℕ) : (Key → ℕ) → List (Finset Key) → Prop where
  | nil {jobs : Key → ℕ} (finished : ∀ i, jobs i = 0) : Plan workers jobs []
  | cons {jobs : Key → ℕ} {selected : Finset Key} {steps : List (Finset Key)}
      (first : Allowed workers jobs selected)
      (rest : Plan workers (remaining jobs selected) steps) :
      Plan workers jobs (selected :: steps)

/-- The finite set can overestimate the support. All other keys are idle. -/
def Supported (keys : Finset Key) (jobs : Key → ℕ) : Prop := ∀ i ∉ keys, jobs i = 0

def Fits (keys : Finset Key) (workers rounds : ℕ) (jobs : Key → ℕ) : Prop :=
  (∀ i ∈ keys, jobs i ≤ rounds) ∧ (∑ i ∈ keys, jobs i) ≤ rounds * workers

instance (keys : Finset Key) (workers rounds : ℕ) (jobs : Key → ℕ) :
    Decidable (Fits keys workers rounds jobs) := by
  unfold Fits
  infer_instance

variable {keys selected : Finset Key} {jobs : Key → ℕ} {w k : ℕ} {steps : List (Finset Key)}

theorem Supported.next (support : Supported keys jobs) (chosen : Finset Key) :
    Supported keys (remaining jobs chosen) := by
  intro i outside
  simp [remaining, support i outside]

theorem Allowed.subset (round : Allowed w jobs selected) (support : Supported keys jobs) :
    selected ⊆ keys := by
  intro i chosen
  by_contra outside
  exact Nat.ne_of_gt (round.positive i chosen) (support i outside)

/-- Total work counts occurrences even when all outputs look alike. -/
theorem Allowed.account (round : Allowed w jobs selected) (support : Supported keys jobs) :
    (∑ i ∈ keys, remaining jobs selected i) + selected.card = ∑ i ∈ keys, jobs i := by
  have count : (∑ i ∈ keys, if i ∈ selected then 1 else 0 : ℕ) = selected.card := by
    rw [← Finset.sum_filter]
    have same : keys.filter (· ∈ selected) = selected := by
      ext i
      exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨round.subset support h,h⟩⟩
    simp [same]
  rw [← count, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases chosen : i ∈ selected
  · simp [remaining, chosen, Nat.sub_add_cancel (round.positive i chosen)]
  · simp [remaining, chosen]

theorem Plan.work (plan : Plan w jobs steps) (support : Supported keys jobs) :
    (steps.map Finset.card).sum = ∑ i ∈ keys, jobs i := by
  induction plan with
  | nil done => simp [done]
  | cons first _ ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_comm, ih (support.next _), first.account support]

theorem Plan.fits (plan : Plan w jobs steps) (support : Supported keys jobs) :
    Fits keys w steps.length jobs := by
  induction plan with
  | nil done => simp [Fits,done]
  | @cons jobs selected steps first _ ih =>
    obtain ⟨each,total⟩ := ih (support.next selected)
    constructor
    · intro i inside
      have h := each i inside
      simp only [remaining] at h
      rw [List.length_cons]
      split at h <;> omega
    · rw [List.length_cons, Nat.succ_mul, ← first.account support]
      exact Nat.add_le_add total first.width

omit [DecidableEq Key] in
theorem Fits.mono (h : Fits keys w k jobs) {later : ℕ} (le : k ≤ later) :
    Fits keys w later jobs :=
  ⟨fun i hi => (h.1 i hi).trans le, h.2.trans (Nat.mul_le_mul_right w le)⟩

/-- Include all keys that must work now. The remaining places can be
filled in any order among the other active keys. -/
theorem Fits.advance (h : Fits keys w (k+1) jobs) (support : Supported keys jobs)
    (live : ∃ i, 0 < jobs i) :
    ∃ chosen, Allowed w jobs chosen ∧ Fits keys w k (remaining jobs chosen) := by
  let active := keys.filter fun i => 0 < jobs i
  let urgent := keys.filter fun i => k < jobs i
  have included : urgent ⊆ active := by
    intro i hi
    obtain ⟨inside,due⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨inside, Nat.lt_of_le_of_lt (Nat.zero_le k) due⟩
  have lower : (k + 1) * urgent.card ≤ ∑ i ∈ keys, jobs i := calc
    _ = ∑ _ ∈ urgent, (k + 1) := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ urgent, jobs i :=
      Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have room : urgent.card ≤ w :=
    Nat.le_of_mul_le_mul_left (lower.trans h.2) (Nat.succ_pos k)
  have upper : (∑ i ∈ keys, jobs i) ≤ (k + 1) * active.card := calc
    _ = ∑ i ∈ active, jobs i := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i inK notActive
      exact Nat.eq_zero_of_not_pos fun pos => notActive (Finset.mem_filter.mpr ⟨inK,pos⟩)
    _ ≤ ∑ _ ∈ active, (k + 1) :=
      Finset.sum_le_sum fun i hi => h.1 i (Finset.mem_filter.mp hi).1
    _ = _ := by simp [Nat.mul_comm]
  obtain ⟨chosen,due,use,size⟩ := Finset.exists_subsuperset_card_eq included
    (le_min room (Finset.card_le_card included)) (min_le_right w active.card)
  have width : chosen.card ≤ w := size.le.trans (min_le_left _ _)
  have bound : (∑ i ∈ keys, jobs i) ≤ (k+1) * chosen.card := by
    rw [size]
    rcases min_choice w active.card with eq | eq
    · rw [eq]; exact h.2
    · rw [eq]; exact upper
  have nonempty : chosen.Nonempty := by
    apply Finset.card_pos.mp
    obtain ⟨i,pos⟩ := live
    have inside : i ∈ keys := by
      by_contra outside
      exact Nat.ne_of_gt pos (support i outside)
    have total := pos.trans_le (Finset.single_le_sum (f := jobs) (fun _ _ => Nat.zero_le _) inside)
    by_contra! empty
    rw [Nat.eq_zero_of_le_zero empty, Nat.mul_zero] at bound
    exact Nat.not_lt_of_ge bound total
  have permitted : Allowed w jobs chosen :=
    ⟨nonempty,width,fun _ selected => (Finset.mem_filter.mp (use selected)).2⟩
  refine ⟨chosen,permitted,?_,?_⟩
  · intro i inside
    have budget := h.1 i inside
    by_cases chosenNow : i ∈ chosen
    · rw [remaining, ite_eq_left chosenNow]
      omega
    · rw [remaining, ite_eq_right chosenNow]
      exact Nat.le_of_not_gt fun late => chosenNow (due (Finset.mem_filter.mpr ⟨inside,late⟩))
  · rw [← permitted.account support, Nat.succ_mul] at bound
    exact (Nat.le_of_add_le_add_right bound).trans (Nat.mul_le_mul_left k width)

theorem fits_iff_plan (support : Supported keys jobs) :
    Fits keys w k jobs ↔ ∃ steps, Plan w jobs steps ∧ steps.length ≤ k := by
  constructor
  · intro h
    induction k generalizing jobs with
    | zero =>
      refine ⟨[], .nil ?_, le_rfl⟩
      intro i
      by_cases inside : i ∈ keys
      · exact Nat.eq_zero_of_le_zero (h.1 i inside)
      · exact support i inside
    | succ k ih =>
      by_cases live : ∃ i, 0 < jobs i
      · obtain ⟨chosen,ok,lower⟩ := h.advance support live
        obtain ⟨later,rest,le⟩ := ih (support.next chosen) lower
        exact ⟨chosen :: later,.cons ok rest,Nat.succ_le_succ le⟩
      · exact ⟨[],.nil (fun i => Nat.eq_zero_of_not_pos fun e => live ⟨i,e⟩),Nat.zero_le _⟩
  · rintro ⟨_,plan,le⟩
    exact (plan.fits support).mono le

theorem first_iff (support : Supported keys jobs) (round : Allowed w jobs selected) :
    Fits keys w k (remaining jobs selected) ↔
      ∃ rest, Plan w jobs (selected :: rest) ∧ (selected :: rest).length ≤ k+1 := by
  rw [fits_iff_plan (support.next selected)]
  constructor
  · rintro ⟨_,tail,le⟩
    exact ⟨_,.cons round tail,Nat.succ_le_succ le⟩
  · rintro ⟨_,plan,le⟩
    cases plan with
    | cons _ rest => exact ⟨_,rest,Nat.le_of_succ_le_succ le⟩

/-- For a positive team size the optimum is the greater of the longest
sequential job and the total work divided by team size, rounded up. -/
def makespan (keys : Finset Key) (w : ℕ) (jobs : Key → ℕ) : ℕ :=
  max (keys.sup jobs) ((∑ i ∈ keys, jobs i) ⌈/⌉ w)

omit [DecidableEq Key] in
theorem makespan_le_iff (positive : 0 < w) :
    makespan keys w jobs ≤ k ↔ Fits keys w k jobs := by
  rw [makespan, max_le_iff, Finset.sup_le_iff, ceilDiv_le_iff_le_mul positive, Nat.mul_comm w]
  exact Iff.rfl

theorem optimal (support : Supported keys jobs) (positive : 0 < w) :
    IsLeast {k | ∃ steps, Plan w jobs steps ∧ steps.length = k} (makespan keys w jobs) := by
  have lower {stages} (plan : Plan w jobs stages) : makespan keys w jobs ≤ stages.length :=
    (makespan_le_iff positive).mpr (plan.fits support)
  constructor
  · obtain ⟨steps,plan,le⟩ :=
      (fits_iff_plan support).mp ((makespan_le_iff positive).mp le_rfl)
    exact ⟨steps,plan,Nat.le_antisymm le (lower plan)⟩
  · rintro k ⟨_,plan,rfl⟩
    exact lower plan

end Mettapedia.Logic.Relation.KeyedCapacity
