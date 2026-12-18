module

public import Mettapedia.UniversalAI.MultiAgent.TwoActionGames

/-!
# Donation games with other-regarding preferences

Each of two players can pay c to give the other b. The material
outcomes are fixed before individual preferences are supplied. A
weight on the other player's outcome is a model of valuation, not a
claim about experience, consent, or the motive of a real person.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAI.MultiAgent.DonationGame

open scoped unitInterval
open TwoActionGame
noncomputable section

def net (b c : ℝ) (i : Bool) (a : Bool → Bool) : ℝ :=
  (if a (!i) then b else 0) - (if a i then c else 0)

def game (b c : ℝ) (care : Bool → ℝ) : TwoActionGame Bool where
  payoff i a := net b c i a + care i * net b c (!i) a

def table : (Bool × Bool) ≃ (Bool → Bool) where
  toFun p i := if i then p.1 else p.2
  invFun a := (a true,a false)
  left_inv _ := rfl
  right_inv a := by funext i; cases i <;> rfl

variable (b c : ℝ) (care : Bool → ℝ)

theorem expected (i : Bool) (p : Bool → I) :
    (game b c care).expected i p =
      (b - care i*c) * (p (!i) : ℝ) + (care i*b - c) * (p i : ℝ) := by
  unfold TwoActionGame.expected
  rw [← Equiv.sum_comp table,Fintype.sum_prod_type]
  cases i <;> simp [game,net,weight,table] <;> ring

theorem gain (i : Bool) (p : Bool → I) :
    (game b c care).gain i p = care i*b - c := by
  have ne : (!i) ≠ i := by cases i <;> decide
  rw [TwoActionGame.gain,expected,expected,Function.update_self,Function.update_self,
    Function.update_of_ne ne,Function.update_of_ne ne,Set.Icc.coe_one,Set.Icc.coe_zero]
  ring

/-- All mixed equilibria, including indifference at the threshold. -/
theorem nash_iff (p : Bool → I) :
    (game b c care).IsNash p ↔ ∀ i,
      (c < care i*b → p i = 1) ∧ (care i*b < c → p i = 0) := by
  constructor
  · intro eq i
    have reflect := ((game b c care).reflective_iff_isNash p).mpr eq i
    simp only [TwoActionGame.bestResponseQueries,gain] at reflect
    constructor
    · intro lt
      apply reflect.1
      linarith [squash_pos.mpr (sub_pos.mpr lt)]
    intro lt
    apply reflect.2
    linarith [squash_neg.mpr (sub_neg.mpr lt)]
  intro forced i t
  rw [TwoActionGame.expected_update_eq,TwoActionGame.expected_eq (s := p),gain]
  rcases lt_trichotomy c (care i*b) with h|h|h
  · rw [(forced i).1 h,Set.Icc.coe_one]
    nlinarith [t.2.2]
  · simp [h]
  rw [(forced i).2 h,Set.Icc.coe_zero]
  nlinarith [t.2.1]

theorem full_help :
    (game b c care).IsNash (fun _ => 1) ↔ ∀ i, c ≤ care i*b := by
  rw [nash_iff]
  simp [not_lt]

theorem help_when_concerned :
    (game 3 1 (fun _ => 1/2)).IsNash (fun _ => 1) := by
  rw [full_help]
  intro _
  norm_num

theorem self_without_return :
    ¬ (game 3 1 (fun _ => 0)).IsNash (fun _ => 1) := by
  rw [full_help]
  simp

theorem indifferent (p : Bool → I) :
    (game 3 1 (fun _ => 1/3)).IsNash p := by
  rw [nash_iff]
  intro _
  norm_num

end

end Mettapedia.UniversalAI.MultiAgent.DonationGame
