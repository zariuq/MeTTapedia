module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith

/-! # When an aggregate can be realized by choosing one occurrence

Point attainment uses the Escardó–Oliva evaluation map. A finite nonempty
support and a linearly ordered maximum give an executable witness when the
support is ordered for tie breaking. An idempotent join can combine two
incomparable payoffs. For finite rational distributions, exact selection
for *every* payoff is equivalent to unit mass on one occurrence.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.ResolverAttainment

variable {X V : Type*}

abbrev Selector (X V : Type*) := (X → V) → X
abbrev Quantifier (X V : Type*) := (X → V) → V

def realizes (ε : Selector X V) (φ : Quantifier X V) : Prop :=
  ∀ p, p (ε p) = φ p

theorem exists_selector_iff (φ : Quantifier X V) :
    (∃ ε, realizes ε φ) ↔ ∀ p, φ p ∈ Set.range p := by
  constructor
  · rintro ⟨ε, law⟩ p
    exact ⟨ε p, law p⟩
  · intro inRange
    classical
    exact ⟨fun p => (inRange p).choose, fun p => (inRange p).choose_spec⟩

/-- Select the first maximum in the supplied order. -/
def best [LinearOrder V] (p : X → V) : X → List X → X
  | x, [] => x
  | x, y :: rest => best p (if p x < p y then y else x) rest

theorem best_spec [LinearOrder V] (p : X → V) (head : X) (tail : List X) :
    best p head tail ∈ head :: tail ∧ ∀ z ∈ head :: tail, p z ≤ p (best p head tail) := by
  induction tail generalizing head with
  | nil => simp [best]
  | cons y ys ih =>
      by_cases h : p head < p y
      · obtain ⟨member, dominates⟩ := ih y
        simp only [best, h, ↓reduceIte]
        refine ⟨List.mem_cons_of_mem _ member, ?_⟩
        intro z inside
        rcases List.mem_cons.mp inside with rfl | rest
        · exact h.le.trans (dominates _ List.mem_cons_self)
        · exact dominates z rest
      · obtain ⟨member, dominates⟩ := ih head
        simp only [best, h, ↓reduceIte]
        simp only [List.mem_cons] at member ⊢
        refine ⟨member.elim Or.inl (Or.inr ∘ Or.inr), ?_⟩
        rintro z (rfl | rfl | rest)
        · exact dominates _ List.mem_cons_self
        · exact (le_of_not_gt h).trans (dominates _ List.mem_cons_self)
        · exact dominates z (List.mem_cons_of_mem _ rest)

/-- Binary joins can always be selected precisely when the order is total. -/
theorem binary_join_iff_total [SemilatticeSup V] :
    (∃ ε : Selector Bool V, realizes ε (fun p => p false ⊔ p true)) ↔
      ∀ a b : V, a ≤ b ∨ b ≤ a := by
  rw [exists_selector_iff]
  constructor
  · intro attained a b
    let p : Bool → V := fun i => if i then b else a
    obtain ⟨i,hi⟩ := attained p
    cases i
    · exact Or.inr (sup_eq_left.mp (show a = a ⊔ b from hi).symm)
    · exact Or.inl (sup_eq_right.mp (show b = a ⊔ b from hi).symm)
  · intro total p
    rcases total (p false) (p true) with h | h
    · exact ⟨true, (sup_eq_right.mpr h).symm⟩
    · exact ⟨false, (sup_eq_left.mpr h).symm⟩

/-- Set union is an idempotent aggregation with unattainable binary joins. -/
theorem union_not_point_attained :
    ¬ ∃ ε : Selector Bool (Set Bool), realizes ε (fun p => p false ∪ p true) := by
  rintro ⟨ε, exactAt⟩
  let p : Bool → Set Bool := fun b => {b}
  have same := exactAt p
  cases h : ε p <;> simp only [h, p] at same
  · have yes : true ∈ ({false} : Set Bool) := same ▸ Or.inr rfl
    cases yes
  · have yes : false ∈ ({true} : Set Bool) := same ▸ Or.inl rfl
    cases yes

/-- A tropical cost offset changes even the sole candidate's raw payoff.
Choosing an optimizer of the adjusted scores and realizing the raw-payoff
quantifier have different types of correctness. -/
theorem singleton_cost_not_raw_payoff :
    ¬ ∃ ε : Selector Unit Nat, realizes ε (fun p => 1 + p ()) := by
  rintro ⟨ε,exactAt⟩
  have wrong := exactAt (fun _ => 0)
  exact Nat.zero_ne_one wrong

open scoped BigOperators

/-- A finite rational weighted sum is point-attainable at every payoff
exactly for a Dirac weight. Testing constant one and singleton indicators
already forces all coefficients. Normalization is a conclusion here. -/
theorem weighted_sum_iff_dirac {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℚ) :
    (∃ ε : Selector X ℚ, realizes ε (fun p => ∑ x, w x * p x)) ↔
      ∃ chosen, ∀ x, w x = if x = chosen then 1 else 0 := by
  classical
  constructor
  · rintro ⟨ε, law⟩
    have mass : (∑ x, w x) = 1 := by simpa using (law (fun _ => 1)).symm
    have binary (x : X) : w x = 0 ∨ w x = 1 := by
      let p : X → ℚ := fun y => if y = x then 1 else 0
      have value : p (ε p) = w x := by simpa [p, mul_ite] using law p
      by_cases same : ε p = x <;> simp [p, same] at value <;> tauto
    let ones := Finset.univ.filter (fun x => w x = 1)
    have indicator (x : X) : w x = if x ∈ ones then 1 else 0 := by
      rcases binary x with h | h <;> simp [ones, h]
    have count : (ones.card : ℚ) = 1 := by
      simpa using (calc
        (∑ x : X, if x ∈ ones then (1 : ℚ) else 0) = ∑ x, w x :=
          Finset.sum_congr rfl fun x _ => (indicator x).symm
        _ = 1 := mass)
    have unique : ones.card = 1 := by exact_mod_cast count
    obtain ⟨chosen,h⟩ := Finset.card_eq_one.mp unique
    exact ⟨chosen, fun x => by simpa [h] using indicator x⟩
  · rintro ⟨chosen,hw⟩
    exact ⟨fun _ => chosen, fun p => by simp [hw, ite_mul]⟩

end Mettapedia.GSLT.ResolverAttainment
