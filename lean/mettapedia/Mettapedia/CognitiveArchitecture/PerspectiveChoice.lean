module

public import Mettapedia.Cybernetics.DistinctionCalculus.Weighted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Standing, information and choice

Keep three questions separate. Which responses are appropriate? What can
the decision maker distinguish? Which comparisons depend on a controversial
choice of weights? All three are relative to explicit inputs.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.PerspectiveChoice

open Mettapedia.Cybernetics.DistinctionCalculus

variable {Case Tag Act : Type}

/-- A common standard of care can require different responses in
different situations. A tag can support a suitable response exactly when
every group it leaves indistinguishable has a common suitable action.
An action may itself be to inspect the case or ask its subject. -/
theorem adequate_iff (tag : Case → Tag) (suitable : Case → Act → Prop) :
    (∃ policy : Tag → Act, ∀ x, suitable x (policy (tag x))) ↔
    ∀ t, ∃ a, ∀ x, tag x = t → suitable x a := by
  constructor
  · rintro ⟨policy, h⟩ t
    exact ⟨policy t, fun x e => e ▸ h x⟩
  · intro h
    choose policy ok using h
    exact ⟨policy, fun x => ok (tag x) x rfl⟩

/-- Pairwise compatibility alone cannot certify that a single response
fits everyone. The example needs just two tags to remedy the problem. -/
theorem pairwise_insufficient :
    ∃ fits : Fin 3 → Fin 3 → Prop,
      (∀ i j, ∃ a, fits i a ∧ fits j a) ∧
      (¬∃ a, ∀ i, fits i a) ∧
      ∃ (tag : Fin 3 → Bool) (policy : Bool → Fin 3), ∀ i, fits i (policy (tag i)) := by
  refine ⟨fun i a => i ≠ a, by decide, by decide, fun i => decide (i = 0),
    fun b => if b then 1 else 0, by decide⟩

/-- A nonempty set of admissible choices is a separate premise.
If the admissible set is empty there is no winner under this rule. -/
def Best (allowed : Act → Prop) (score : Act → ℝ) (a : Act) : Prop :=
  allowed a ∧ ∀ b, allowed b → score b ≤ score a

/-- Restricting after optimization gives exactly the constrained winners
iff some unconstrained optimum survives, assuming the constrained problem
has a solution. This is about filtering sets, with no operator analogy. -/
theorem filter_commutes_iff (allowed : Act → Prop) (score : Act → ℝ)
    (existsBest : ∃ a, Best allowed score a) :
    (∀ a, Best allowed score a ↔ allowed a ∧ Best (fun _ => True) score a) ↔
      ∃ a, allowed a ∧ Best (fun _ => True) score a := by
  constructor
  · intro eq
    obtain ⟨a, ha⟩ := existsBest
    exact ⟨a, (eq a).mp ha⟩
  · rintro ⟨b, hb, _, top⟩ a
    constructor
    · rintro ⟨ha, near⟩
      exact ⟨ha, trivial, fun c _ => (top c trivial).trans (near b hb)⟩
    · rintro ⟨ha, _, h⟩
      exact ⟨ha, fun c _ => h c trivial⟩

variable {Party : Type} [Fintype Party]

noncomputable def total (w : Distribution Party ℝ) (v : Party → Act → ℝ) (a : Act) :=
  ∑ i, w.weight i * v i a

/-- A comparison robust to *every* weighting is precisely pointwise
dominance. A loss tolerance is allowed. Here point masses are available. -/
theorem robust_iff (v : Party → Act → ℝ) (a b : Act) (ε : ℝ) :
    (∀ w : Distribution Party ℝ, total w v a ≤ total w v b + ε) ↔
      ∀ i, v i a ≤ v i b + ε := by
  classical
  constructor
  · intro h i
    let atI : Distribution Party ℝ :=
      ⟨fun j => if j = i then 1 else 0, fun j => by split <;> simp, by simp⟩
    simpa [total, atI] using h atI
  · intro h w
    calc
      total w v a ≤ ∑ i, w.weight i * (v i b + ε) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonnegative i)
      _ = total w v b + ε := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, w.normalized, one_mul]
        rfl

/-- Exactly when a finite penalty can implement an admissibility
requirement. Equality at the threshold is unsafe because it admits a tied
winner. The condition quantifies over all excluded actions, so enlarging
the population or changing the scales can invalidate an old penalty. -/
theorem penalty_exact_iff (allowed : Act → Prop) [DecidablePred allowed]
    (score : Act → ℝ) (cost : ℝ) {a : Act} (top : Best allowed score a) :
    let adjusted := fun b => if allowed b then score b else score b - cost
    (∀ x, Best allowed score x ↔ Best (fun _ => True) adjusted x) ↔
      ∀ b, ¬allowed b → score b - score a < cost := by
  intro adj
  have ha : adj a = score a := ite_eq_left top.1
  constructor
  · intro equiv b hb
    have winner := ((equiv a).mp top).2
    have gap : adj b < adj a := by
      by_contra! h
      have tied : Best (fun _ => True) adj b :=
        ⟨trivial, fun c _ => (winner c trivial).trans h⟩
      exact hb ((equiv b).mpr tied).1
    rw [ha, show adj b = score b - cost from ite_eq_right hb] at gap
    linarith
  · intro margin x
    have below (b) (h : ¬allowed b) : adj b < adj a := by
      rw [ha, show adj b = score b - cost from ite_eq_right h]
      linarith [margin b h]
    constructor
    · intro best
      refine ⟨trivial, fun b _ => ?_⟩
      rw [show adj x = score x from ite_eq_left best.1]
      by_cases h : allowed b
      · rw [show adj b = score b from ite_eq_left h]
        exact best.2 b h
      · exact (below b h).le.trans (ha.le.trans (best.2 a top.1))
    · intro best
      have hx : allowed x := by
        by_contra h
        exact (below x h).not_ge (best.2 a trivial)
      refine ⟨hx, fun b hb => ?_⟩
      have win := best.2 b trivial
      rwa [show adj b = score b from ite_eq_left hb, show adj x = score x from ite_eq_left hx] at win

/-! ## Ordinal and cardinal comparisons

The two ballots have the same strict rankings and even the same scale
endpoints for each voter. Only the intensity on the middle alternative
moves. This witnesses why a sum of scores cannot be recovered from
individual orderings as in Arrow's ordinal problem.
-/

def ballot (high : Bool) (voter : Bool) (a : Fin 3) : ℕ :=
  if a = 2 then 0 else
    if (a = 0) = (voter = true) then 10 else if high = voter then 1 else 9

def tally (high : Bool) (a : Fin 3) := ballot high true a + ballot high false a

theorem same_order_reversal :
    (∀ v i j, ballot true v i ≤ ballot true v j ↔ ballot false v i ≤ ballot false v j) ∧
    tally true 1 < tally true 0 ∧ tally false 0 < tally false 1 := by decide

end Mettapedia.CognitiveArchitecture.PerspectiveChoice
