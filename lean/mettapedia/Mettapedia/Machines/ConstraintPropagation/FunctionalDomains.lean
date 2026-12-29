module

public import Mettapedia.Machines.ConstraintPropagation.DomainProjection

/-!
# Projecting a functional constraint

For a law y = f x, exact narrowing uses preimage in one direction and
image in the other. The information about x needed to answer every
future restriction of y is precisely the set of attainable outputs.
For an injective f this requires distinguishing every subset of the
source. Integer translations can carry that information by moving the
endpoints of each interval, even when the intervals have gaps.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.DomainProjection

section Graph

variable {α : Type*} (f : α → α) (D : Bool → Finset α)

def graph : Law (fun _ : Bool => α) := {w | w true = f (w false)}

theorem project_source (x : α) :
    x ∈ project (graph f) D false ↔ x ∈ D false ∧ f x ∈ D true := by
  rw [mem_project]
  constructor
  · rintro ⟨w, ⟨hw, fits⟩, rfl⟩
    exact ⟨fits false, (show w true = f (w false) from hw) ▸ fits true⟩
  · rintro ⟨hx, hy⟩
    exact ⟨fun b => if b then f x else x, ⟨rfl, by rintro (_|_) <;> assumption⟩, rfl⟩

theorem project_target (y : α) :
    y ∈ project (graph f) D true ↔ y ∈ D true ∧ ∃ x ∈ D false, f x = y := by
  rw [mem_project]
  constructor
  · rintro ⟨w, ⟨hw, fits⟩, rfl⟩
    exact ⟨fits true, w false, fits false, Eq.symm hw⟩
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨fun b => if b then f x else x, ⟨rfl, by rintro (_|_) <;> assumption⟩, rfl⟩

end Graph

section Information

variable {α β : Type*} {f : α → β}

/-- Even if the client only asks whether some answer survives, allowing
all later restrictions gives exactly the image as its observation. -/
theorem future_iff_image {A B : Set α} :
    (∀ C : Set β, (∃ x ∈ A, f x ∈ C) ↔ ∃ x ∈ B, f x ∈ C) ↔ f '' A = f '' B := by
  constructor
  · intro h
    ext y
    simpa only [Set.mem_image, Set.mem_singleton_iff] using h {y}
  · intro eq C
    have test (D : Set α) :
        (∃ x ∈ D, f x ∈ C) ↔ (f '' D ∩ C).Nonempty := by
      constructor
      · rintro ⟨x, hx, hy⟩
        exact ⟨f x, ⟨x, hx, rfl⟩, hy⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, hx, hy⟩
    rw [test, eq, ← test]

/-- At least one bit per independent source candidate in the worst case.
The bound counts distinguishable summaries, irrespective of representation. -/
theorem summary_card [Fintype α] {S : Type*} [Fintype S]
    (hf : Function.Injective f) (save : Finset α → S) (ask : S → Set β → Prop)
    (correct : ∀ A C, ask (save A) C ↔ ∃ x ∈ A, f x ∈ C) :
    2 ^ Fintype.card α ≤ Fintype.card S := by
  classical
  have faithful : Function.Injective save := by
    intro A B eq
    have same : f '' (A : Set α) = f '' (B : Set α) := by
      apply future_iff_image.mp
      exact fun C => (correct A C).symm.trans (eq ▸ correct B C)
    exact Finset.coe_injective (Set.image_injective.mpr hf same)
  simpa using Fintype.card_le_of_injective save faithful

end Information

section Intervals

/-- Translation and reflection take whole intervals to whole intervals. -/
theorem affine_intervals (a b k : ℤ) :
    (fun x : ℤ => x + k) '' Set.Icc a b = Set.Icc (a + k) (b + k) ∧
    (fun x : ℤ => k - x) '' Set.Icc a b = Set.Icc (k - b) (k - a) := by
  constructor
  · ext y
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      omega
    · exact fun h => ⟨y - k, by omega, by omega⟩
  · ext y
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      omega
    · exact fun h => ⟨k - y, by omega, by omega⟩

/-- The order constraint x ≤ y + k only needs the greatest candidate
on the right to decide support on the left. -/
theorem upper_support {D : Set ℤ} {b : ℤ} (last : IsGreatest D b) (x k : ℤ) :
    (∃ y ∈ D, x ≤ y + k) ↔ x ≤ b + k := by
  exact ⟨fun ⟨_, hy, h⟩ => h.trans (add_le_add_left (last.2 hy) _),
    fun h => ⟨b, last.1, h⟩⟩

/-- A bound on the number of strict descents through a chain of
projections. Each step may further restrict its target arbitrarily. -/
theorem descending_chain {D : ℕ → Set ℤ} {n : ℕ} {lo hi : ℤ}
    (initial : ∀ x ∈ D 0, x ≤ hi)
    (step : ∀ i < n, ∀ y ∈ D (i+1), ∃ x ∈ D i, y < x)
    (finish : ∃ y ∈ D n, lo ≤ y) : (n : ℤ) ≤ hi - lo := by
  have bound : ∀ i ≤ n, ∀ x ∈ D i, x + i ≤ hi := by
    intro i
    induction i with
    | zero => simpa using fun _ : 0 ≤ n => initial
    | succ i ih =>
      intro le y hy
      obtain ⟨x,hx,h⟩ := step i le y hy
      have := ih (by omega) x hx
      omega
  obtain ⟨y,hy,h⟩ := finish
  have := bound n le_rfl y hy
  omega

/-- Two menus with the same endpoints can give different answers
after an equality and a single future restriction. -/
theorem interior_matters :
    (∃ x ∈ Set.Icc (0 : ℤ) 2, x + 1 = 2) ∧
    ¬ (∃ x ∈ ({0, 2} : Set ℤ), x + 1 = 2) := by
  refine ⟨⟨1, by decide, by decide⟩, ?_⟩
  simp

end Intervals

end Mettapedia.Machines.ConstraintPropagation.DomainProjection
