module

public import Mettapedia.CognitiveArchitecture.CognitiveSchematic
public import Mettapedia.CognitiveArchitecture.SubgoalChoice
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp

/-!
# Learning from past occasions how well a schematic works

`CognitiveSchematic` states "in this context, this procedure leads to this goal" together with
certificates that it always works, or that a way to make it work can be selected. An agent seldom
holds such a certificate. It has past occasions, and estimates from similar ones how far an action
contributes to a goal. In Goertzel, Pennachin and Geisweiller, *Engineering General Intelligence*,
this is the strength of the schematic (Part 1, sections 2.5 and 2.6), and assigning credit is
estimating it (Part 2, section 5.10).

* One failure refutes a certificate and only lowers a strength (`failure_refutes`, `must_strength`).
* The average over similar occasions errs by at most their dissimilarity plus the average error of
  the observations (`estimate_close`). The same records then serve a choice under every weighting of
  the goals (`choice_good`).
* The goal belongs on the record. Without it no rule can choose in both of two situations that call
  for opposite actions (`goal_needed`).
* So does an outcome that the forecast did not decide. Fed with its own forecasts, an estimate never
  moves (`self_confirming`). Recalling the successes alone also misleads (`successes_only`).

Which contexts are similar, which goals matter now and how a contribution is observed are inputs.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.SchematicEvidence

open CognitiveSchematic SubgoalChoice

universe u

variable {ι : Type}

/-- The average contribution seen on the recalled occasions. It is unknown, not zero, without any. -/
def estimate (recalled : Finset ι) (seen : ι → ℚ) : Option ℚ :=
  if recalled.card = 0 then none else some ((∑ i ∈ recalled, seen i) / recalled.card)

/-! ## Certificates and strengths -/

section Certificates

variable {Source Target : Type u}

/-- One time the context held and the procedure was carried out. A `Completion` also has the goal. -/
structure Trial (s : Schematic Source Target) where
  source : Source
  context : s.context source
  target : Target
  execution : s.procedure source target

open Classical in
/-- One if the trial reached the goal, otherwise zero. -/
noncomputable def reached {s : Schematic Source Target} (t : Trial s) : ℚ :=
  if Nonempty (s.goal t.target) then 1 else 0

theorem failure_refutes {s : Schematic Source Target} (t : Trial s)
    (failed : IsEmpty (s.goal t.target)) : IsEmpty s.MustAchieve :=
  ⟨fun always => failed.false (always t.context t.execution)⟩

theorem must_strength {s : Schematic Source Target} (always : s.MustAchieve)
    (trial : ι → Trial s) {recalled : Finset ι} (any : recalled.Nonempty) :
    estimate recalled (fun i => reached (trial i)) = some 1 := by
  have all : ∀ i, reached (trial i) = 1 := fun i =>
    ite_eq_left ⟨always (trial i).context (trial i).execution⟩
  simp [estimate, all, any.ne_empty]

end Certificates

/-! ## Similar occasions -/

variable {C A G : Type}

/-- Suppose the recalled occasions of an action happened in contexts where its true contribution
differs from the present one by at most `r`, and that their observation errors average to at most
`e`. Then the estimate is within `r + e` of the truth here. -/
theorem estimate_close (truth : C → ℚ) (here : C) (context : ι → C) (seen : ι → ℚ)
    {recalled : Finset ι} (any : recalled.Nonempty) {r e : ℚ}
    (similar : ∀ i ∈ recalled, |truth (context i) - truth here| ≤ r)
    (observed : |∑ i ∈ recalled, (seen i - truth (context i))| ≤ recalled.card * e) :
    ∃ m, estimate recalled seen = some m ∧ |m - truth here| ≤ r + e := by
  have pos : (0 : ℚ) < recalled.card := by exact_mod_cast any.card_pos
  refine ⟨_, ite_eq_right any.card_pos.ne', ?_⟩
  have drift : |∑ i ∈ recalled, (truth (context i) - truth here)| ≤ recalled.card * r :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ similar).trans_eq (nsmul_eq_mul _ _))
  have split : (∑ i ∈ recalled, seen i) / recalled.card - truth here =
      (∑ i ∈ recalled, (seen i - truth (context i)) +
        ∑ i ∈ recalled, (truth (context i) - truth here)) / recalled.card := by
    rw [← Finset.sum_add_distrib]
    simp only [sub_add_sub_cancel, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [split, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  linarith [abs_add_le (∑ i ∈ recalled, (seen i - truth (context i)))
    (∑ i ∈ recalled, (truth (context i) - truth here))]

/-- Estimates kept per goal support a choice under any weighting of the goals, decided only when
the choice is due. -/
theorem choice_good [Fintype G] (truth : C → A → G → ℚ) (allowed : C → A → Prop) (here : C)
    (learned : A → G → ℚ) {δ : ℚ}
    (close : ∀ b, allowed here b → ∀ g, |learned b g - truth here b g| ≤ δ)
    (weight : G → ℚ) (nonneg : ∀ g, 0 ≤ weight g) (one : ∑ g, weight g = 1)
    {a : A} (feasible : allowed here a)
    (best : ∀ b, allowed here b → ∑ g, weight g * learned b g ≤ ∑ g, weight g * learned a g) :
    Good allowed (fun c b => ∑ g, weight g * truth c b g) (2 * δ) here a := by
  refine score_bound (fun b => ∑ g, weight g * learned b g) 0 (fun b hb => ?_) feasible best
  rw [add_zero, ← Finset.sum_sub_distrib]
  calc |∑ g, (weight g * learned b g - weight g * truth here b g)|
      ≤ ∑ g, |weight g * learned b g - weight g * truth here b g| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g, weight g * δ := Finset.sum_le_sum fun g _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (nonneg g)]
        exact mul_le_mul_of_nonneg_left (close b hb g) (nonneg g)
    _ = δ := by rw [← Finset.sum_mul, one, one_mul]

/-! ## What the record must hold -/

/-- An occasion as action, goal and contribution. -/
abbrev Record := List (Bool × Bool × ℚ)

def withoutGoals (record : Record) : List (Bool × ℚ) := record.map fun o => (o.1, o.2.2)

/-- What an action has contributed to a goal. -/
def contributed (record : Record) (action goal : Bool) : ℚ :=
  ((record.filter fun o => o.1 == action && o.2.1 == goal).map fun o => o.2.2).sum

/-- Two records that agree once the goals are left out. In each, one action has served the goal that
matters now and the other has not. Every rule that reads only the goalless record picks the wrong
one in one of the two. -/
theorem goal_needed :
    let first : Record := [(true, true, 1), (false, false, 1)]
    let second : Record := [(true, false, 1), (false, true, 1)]
    withoutGoals first = withoutGoals second ∧
    ∀ pick : List (Bool × ℚ) → Bool,
      (contributed first (pick (withoutGoals first)) true = 0 ∧
        contributed first (!pick (withoutGoals first)) true = 1) ∨
      (contributed second (pick (withoutGoals second)) true = 0 ∧
        contributed second (!pick (withoutGoals second)) true = 1) := by
  refine ⟨rfl, fun pick => ?_⟩
  have same : withoutGoals [(true, true, 1), (false, false, 1)] =
      withoutGoals [(true, false, 1), (false, true, 1)] := rfl
  rw [same]
  cases pick (withoutGoals [(true, false, 1), (false, true, 1)])
  · exact .inl (by simp [contributed])
  · exact .inr (by simp [contributed])

/-- After `n` occasions with a given total, take `k` more whose recorded outcome is the estimate
itself. The estimate stays where it was, whatever really happened. -/
theorem self_confirming (total : ℚ) {n : ℕ} (some : 0 < n) (k : ℕ) :
    (total + k * (total / n)) / (n + k) = total / n := by
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast some.ne'
  have hk : (n : ℚ) + k ≠ 0 := by positivity
  field_simp

/-- An action that works every other time looks certain if only its successes come to mind. -/
theorem successes_only :
    let seen : Bool → ℚ := fun worked => if worked then 1 else 0
    estimate Finset.univ seen = some (1 / 2) ∧ estimate {true} seen = some 1 := by
  simp [estimate]

end Mettapedia.CognitiveArchitecture.SchematicEvidence
