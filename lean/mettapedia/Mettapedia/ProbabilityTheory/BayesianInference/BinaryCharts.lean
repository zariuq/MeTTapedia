module

public import Mettapedia.ProbabilityTheory.BayesianInference.Coarsening
public import Mathlib.Tactic

/-!
# The fibre of the three binary pair observations

The finite marginal problem for three binary variables, in intersection
coordinates. The free coordinate is the triple intersection. Nonnegativity
bounds it on both sides. A point of the resulting interval reconstructs
one joint law, including in the degenerate and zero-mass cases.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.ProbabilityTheory.BayesianInference.BinaryCharts

open Mettapedia.InformationTheory Mettapedia.InformationTheory.FiniteRV

abbrev World := Bool × Bool × Bool

/-- Single and double intersections in a common probability space. -/
@[ext] structure Chart where
  a : ℝ
  b : ℝ
  c : ℝ
  ab : ℝ
  ac : ℝ
  bc : ℝ

variable (q : Chart) (t : ℝ)

def lower : ℝ :=
  max (max 0 (q.ab + q.ac - q.a)) (max (q.ab + q.bc - q.b) (q.ac + q.bc - q.c))

def cap : ℝ :=
  1 + q.ab + q.ac + q.bc - (q.a + q.b + q.c)

def upper : ℝ := min (min q.ab q.ac) (min q.bc (cap q))

def cell : World → ℝ
  | (false, false, false) => cap q - t
  | (false, false, true)  => q.c + t - (q.ac + q.bc)
  | (false, true, false)  => q.b + t - (q.ab + q.bc)
  | (false, true, true)   => q.bc - t
  | (true, false, false)  => q.a + t - (q.ab + q.ac)
  | (true, false, true)   => q.ac - t
  | (true, true, false)   => q.ab - t
  | (true, true, true)    => t

theorem unit_mass : ∑ w, cell q t w = 1 := by
  simp [Fintype.sum_prod_type, cell, cap]
  ring

theorem feasible :
    (∀ w, 0 ≤ cell q t w) ↔ lower q ≤ t ∧ t ≤ upper q := by
  simp only [Prod.forall, Bool.forall_bool, cell, lower, upper, max_le_iff, le_min_iff]
  constructor <;> intro h <;> rcases h with ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, ⟨h₅, h₆⟩, h₇, h₈⟩ <;>
    repeat' first | constructor | linarith

def assemble (h : lower q ≤ t ∧ t ≤ upper q) : Prob World :=
  ⟨cell q t, (feasible q t).mpr h, unit_mass q t⟩

def observe (p : Prob World) : Chart :=
  ⟨∑ bc, p.1 (true, bc),
    ∑ ac : Bool × Bool, p.1 (ac.1, true, ac.2),
    ∑ ab : Bool × Bool, p.1 (ab.1, ab.2, true),
    ∑ c, p.1 (true, true, c),
    ∑ b, p.1 (true, b, true),
    ∑ a, p.1 (a, true, true)⟩

theorem observe_assemble (h : lower q ≤ t ∧ t ≤ upper q) :
    observe (assemble q t h) = q := by
  ext <;> simp [Fintype.sum_prod_type, observe, assemble, cell] <;> ring

/-- No additional joint laws lie over these observations. -/
theorem rebuild (p : Prob World) :
    cell (observe p) (p.1 (true,true,true)) = p.1 := by
  have mass := p.2.2
  simp [Fintype.sum_prod_type] at mass
  funext ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [Fintype.sum_prod_type, cell, cap, observe] <;> linarith

theorem admissible (p : Prob World) :
    lower (observe p) ≤ p.1 (true,true,true) ∧ p.1 (true,true,true) ≤ upper (observe p) := by
  apply (feasible _ _).mp
  rw [rebuild]
  exact p.2.1

theorem exists_iff :
    (∃ p : Prob World, observe p = q) ↔ lower q ≤ upper q := by
  constructor
  · rintro ⟨p, rfl⟩
    exact (admissible p).1.trans (admissible p).2
  · intro h
    exact ⟨_, observe_assemble q _ ⟨le_rfl, h⟩⟩

/-- The whole fibre, including an empty or singleton interval. -/
def models : {p : Prob World // observe p = q} ≃ Set.Icc (lower q) (upper q) where
  toFun p := ⟨p.1.1 (true,true,true), by
    have h := admissible p.1
    rw [p.2] at h
    exact h⟩
  invFun u := ⟨assemble q u.1 u.2, observe_assemble q u.1 u.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    change cell q _ = p.1.1
    have h := rebuild p.1
    rw [p.2] at h
    exact h
  right_inv _ := Subtype.ext rfl

theorem unique_iff :
    (∃! p : Prob World, observe p = q) ↔ lower q = upper q := by
  constructor
  · rintro ⟨p, hp, honly⟩
    have h := (exists_iff q).mp ⟨p, hp⟩
    have eq := (honly _ (observe_assemble q _ ⟨le_rfl, h⟩)).trans
      (honly _ (observe_assemble q _ ⟨h, le_rfl⟩)).symm
    exact congrArg (fun x : Prob World => x.1 (true,true,true)) eq
  · intro h
    refine ⟨_, observe_assemble q (lower q) ⟨le_rfl, h.le⟩, ?_⟩
    intro p hp
    have ht := admissible p
    rw [hp, ← h] at ht
    apply Subtype.ext
    change p.1 = cell q (lower q)
    rw [ht.1.antisymm ht.2, ← hp, rebuild]

theorem noisy_conflict :
    ¬ ∃ p : Prob World, observe p = ⟨1/2,1/2,1/2,1/10,1/10,1/10⟩ := by
  rw [exists_iff]
  norm_num [lower, upper, cap, le_min_iff, max_le_iff]

theorem fair_fibre :
    let fair : Chart := ⟨1/2,1/2,1/2,1/4,1/4,1/4⟩
    lower fair = 0 ∧ upper fair = 1/4 := by
  norm_num [lower, upper, cap, min_def, max_def]

end Mettapedia.ProbabilityTheory.BayesianInference.BinaryCharts
