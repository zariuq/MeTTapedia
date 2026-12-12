module

public import Mettapedia.GSLT.Dynamics.PathIntegral
public import Mathlib.Algebra.Tropical.Basic
public import Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra

/-!
# One decoration, many semirings

Meredith, *Finding Mind*, Chapter 36. A decoration assigns each rewrite step a value in a
semiring; the path weight is the ordered product of the step values (`pathAmplitude`) and the
transition weight the sum over a finite family of paths (`transitionAmplitude`). The choice of
semiring is the choice of dynamical reading.

* **Change of semiring** (`transitionAmplitude_map`): a semiring homomorphism carries the
  decoration and commutes with path and transition weights, so a reading that is a homomorphism
  may be taken at any point.
* **The Boolean instance is reachability** (`presence_transition_ne_zero_iff`): with every step
  present, the transition weight is present exactly when some path is in the family.
* **Proposition 36.1, least action is the tropical path integral**: with a charge per step read in
  the tropical semiring, the path weight is the total charge (`untrop_pathAmplitude`) and the
  transition weight is the least total charge over the paths (`untrop_transitionAmplitude`); it is
  a lower bound attained by some path (`leastAction_le`, `leastAction_attained`). The principle of
  least action is the sum over paths computed where addition is `min`.
* The tropical sum never cancels (`tropical_transition_eq_top_iff`): the transition weight is
  `⊤` exactly when every path has infinite charge, unlike the complex instance, where opposite
  amplitudes cancel.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.DecorationInstances

open Mettapedia.GSLT
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Presence)

variable {S : GSLT}

/-! ## Change of semiring -/

/-- A decoration read along a semiring homomorphism. -/
def mapWeights {W V : Type*} [Semiring W] [Semiring V] (φ : W →+* V) (wm : WeightMap S W) :
    WeightMap S V :=
  ⟨fun h => φ (wm.weight h)⟩

theorem pathAmplitude_map {W V : Type*} [Semiring W] [Semiring V] (φ : W →+* V)
    (wm : WeightMap S W) {t u : S.Term} (γ : S.RewritePath t u) :
    pathAmplitude (mapWeights φ wm) γ = φ (pathAmplitude wm γ) := by
  induction γ with
  | nil _ => simp [pathAmplitude]
  | cons h rest ih =>
      show φ (wm.weight h) * pathAmplitude (mapWeights φ wm) rest =
        φ (wm.weight h * pathAmplitude wm rest)
      rw [ih, map_mul]

/-- **A homomorphism commutes with the transition weight.** -/
theorem transitionAmplitude_map {W V : Type*} [Semiring W] [Semiring V] (φ : W →+* V)
    (wm : WeightMap S W) {t u : S.Term} (Γ : FinitePathFamily S t u) :
    transitionAmplitude (mapWeights φ wm) Γ = φ (transitionAmplitude wm Γ) := by
  unfold transitionAmplitude
  rw [map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun γ _ => pathAmplitude_map φ wm γ)

/-! ## The Boolean instance -/

/-- Every step present. -/
def present : WeightMap S Presence := ⟨fun _ => 1⟩

theorem pathAmplitude_present {t u : S.Term} (γ : S.RewritePath t u) :
    pathAmplitude present γ = 1 := by
  induction γ with
  | nil _ => rfl
  | cons h rest ih =>
      show (1 : Presence) * pathAmplitude present rest = 1
      rw [ih, mul_one]

/-- **The Boolean instance is reachability**: the transition weight is present exactly when the
family has a path. -/
theorem presence_transition_ne_zero_iff {t u : S.Term} (Γ : FinitePathFamily S t u) :
    transitionAmplitude present Γ ≠ 0 ↔ Γ ≠ [] := by
  unfold transitionAmplitude
  rw [List.map_congr_left fun γ _ => pathAmplitude_present γ]
  induction Γ with
  | nil => simp
  | cons γ rest ih =>
      simp only [List.map_cons, List.sum_cons, ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
      intro zero
      have := congrArg Presence.present zero
      simp at this

/-! ## The tropical instance -/

section Tropical

variable {R : Type*} [LinearOrderedAddCommMonoidWithTop R]

/-- **A charge per step**, read in the tropical semiring. -/
def tropicalWeights (am : ActionMap S R) : WeightMap S (MinTropical R) :=
  ⟨fun h => MinTropical.trop (am.action h)⟩

/-- **The tropical path weight is the total charge.** -/
theorem untrop_pathAmplitude (am : ActionMap S R) {t u : S.Term} (γ : S.RewritePath t u) :
    MinTropical.untrop (pathAmplitude (tropicalWeights am) γ) = totalAction am γ := by
  induction γ with
  | nil _ => simp [pathAmplitude, totalAction]
  | cons h rest ih =>
      show MinTropical.untrop (MinTropical.trop (am.action h) * pathAmplitude (tropicalWeights am) rest) =
        am.action h + totalAction am rest
      rw [MinTropical.untrop_mul, ih, MinTropical.untrop_trop]

/-- **The tropical transition weight is the least total charge** (Proposition 36.1). -/
theorem untrop_transitionAmplitude (am : ActionMap S R) {t u : S.Term}
    (Γ : FinitePathFamily S t u) :
    MinTropical.untrop (transitionAmplitude (tropicalWeights am) Γ) =
      (Γ.map (totalAction am)).foldr min ⊤ := by
  unfold transitionAmplitude
  induction Γ with
  | nil => simp [MinTropical.untrop_zero]
  | cons γ rest ih =>
      simp [MinTropical.untrop_add, untrop_pathAmplitude, ih]

/-- The least total charge is a lower bound. -/
theorem leastAction_le (am : ActionMap S R) {t u : S.Term} (Γ : FinitePathFamily S t u)
    (γ : S.RewritePath t u) (hγ : γ ∈ Γ) :
    MinTropical.untrop (transitionAmplitude (tropicalWeights am) Γ) ≤ totalAction am γ := by
  rw [untrop_transitionAmplitude]
  induction Γ with
  | nil => simp at hγ
  | cons δ rest ih =>
      rcases List.mem_cons.mp hγ with rfl | hrest
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hrest)

/-- **The least total charge is attained**: some path of a non-empty family has it. -/
theorem leastAction_attained (am : ActionMap S R) {t u : S.Term} (Γ : FinitePathFamily S t u)
    (hΓ : Γ ≠ []) : ∃ γ ∈ Γ,
      MinTropical.untrop (transitionAmplitude (tropicalWeights am) Γ) = totalAction am γ := by
  rw [untrop_transitionAmplitude]
  induction Γ with
  | nil => exact absurd rfl hΓ
  | cons δ rest ih =>
      by_cases hrest : rest = []
      · subst hrest
        exact ⟨δ, by simp, by simp⟩
      · obtain ⟨γ, hγ, eq⟩ := ih hrest
        simp only [List.map_cons, List.foldr_cons]
        rcases le_total (totalAction am δ) ((rest.map (totalAction am)).foldr min ⊤) with h | h
        · exact ⟨δ, by simp, min_eq_left h⟩
        · exact ⟨γ, List.mem_cons_of_mem _ hγ, (min_eq_right h).trans eq⟩

/-- **The tropical sum never cancels**: the transition weight is infinite exactly when every
path's charge is. -/
theorem tropical_transition_eq_top_iff (am : ActionMap S R) {t u : S.Term}
    (Γ : FinitePathFamily S t u) :
    MinTropical.untrop (transitionAmplitude (tropicalWeights am) Γ) = ⊤ ↔
      ∀ γ ∈ Γ, totalAction am γ = ⊤ := by
  rw [untrop_transitionAmplitude]
  induction Γ with
  | nil => simp
  | cons δ rest ih => simp [ih]

end Tropical

end Mettapedia.GSLT.Dynamics.DecorationInstances
