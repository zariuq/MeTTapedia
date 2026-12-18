module

public import Mettapedia.GSLT.Dynamics.ForkExperiments
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

/-! # A pair of worlds with equal linear experiments

A tick first arms the source silently, then emits one bit and stops.
A false action waits. An authorized observer can instead fork the
intermediate state and try the tick on each independent copy.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.HiddenCommitment
open ExperimentalTransport ForkExperiments Mettapedia.InformationTheory

inductive State
  | early | late | held (b : Bool) | fresh | done
  deriving Fintype, DecidableEq

open State

def fair {X : Type} [Fintype X] [DecidableEq X] (x y : X) : Prob X :=
  ⟨fun z => ((Prob.dirac x).val z + (Prob.dirac y).val z) / 2,
    fun z => by have := (Prob.dirac x).property.1 z
                have := (Prob.dirac y).property.1 z
                positivity,
    by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, (Prob.dirac x).property.2,
        (Prob.dirac y).property.2]
      norm_num⟩

def world : World Bool State (Option Bool)
  | false, s => Prob.dirac (s,none)
  | true, early => fair (held false,none) (held true,none)
  | true, late => Prob.dirac (fresh,none)
  | true, held b => Prob.dirac (done,some b)
  | true, fresh => fair (done,some false) (done,some true)
  | true, done => Prob.dirac (done,none)

def trace : List (Bool × Option Bool) → State → ℝ
  | [] => fun _ => 1
  | (a,o)::rest => probe world a o (trace rest)

abbrev Letter := Option Bool

theorem deterministic (a : Bool) (s t : State) (b : Letter)
    (h : world a s = Prob.dirac (t,b)) (o : Letter) (f : State → ℝ) :
    probe world a o f s = if o = b then f t else 0 := by
  simp [probe,h,ite_mul,ite_and]

theorem random (a : Bool) (s t u : State) (b c : Letter)
    (h : world a s = fair (t,b) (u,c)) (o : Letter) (f : State → ℝ) :
    probe world a o f s = ((if o = b then f t else 0) +
      (if o = c then f u else 0)) / 2 := by
  unfold probe
  rw [h]
  simp only [fair, div_eq_mul_inv, mul_right_comm _ (2:ℝ)⁻¹, ← Finset.sum_mul, add_mul,
    Finset.sum_add_distrib]
  simp [ite_mul, ite_and]

theorem intermediate (w : List (Bool × Letter)) :
    trace w fresh = (trace w (held false) + trace w (held true)) / 2 := by
  induction w with
  | nil => norm_num [trace]
  | cons pair w ih =>
    obtain ⟨a,o⟩ := pair
    cases a with
    | false =>
      simp only [trace, deterministic false _ _ none rfl]
      split <;> first | exact ih | norm_num
    | true =>
      simp only [trace, random true fresh done done (some false) (some true) rfl,
        deterministic true (held false) done (some false) rfl,
        deterministic true (held true) done (some true) rfl]

theorem linear (w : List (Bool × Letter)) : trace w early = trace w late := by
  induction w with
  | nil => rfl
  | cons pair w ih =>
    obtain ⟨a,o⟩ := pair
    cases a with
    | false => simp only [trace, deterministic false _ _ none rfl, ih]
    | true =>
      rw [trace, random true early (held false) (held true) none none rfl,
        deterministic true late fresh none rfl, intermediate]
      split <;> norm_num

def heads := probe world true (some true) (fun _ => 1)
def both := probe world true none (fun s => heads s * heads s)

theorem duplicate :
    Test world both ∧ both early = 1/2 ∧ both late = 1/4 := by
  have t : Test world heads := .ask _ _ .stop
  refine ⟨.ask _ _ (.fork t t), ?_⟩
  unfold both heads
  rw [random true early (held false) (held true) none none rfl,
    deterministic true late fresh none rfl]
  norm_num [deterministic true (held false) done (some false) rfl,
    deterministic true (held true) done (some true) rfl,
    random true fresh done done (some false) (some true) rfl]

theorem separated : key world early ≠ key world late := by
  intro eq
  have bad := Quotient.exact eq both duplicate.1
  rw [duplicate.2.1, duplicate.2.2] at bad
  norm_num at bad

theorem word_trace (w : List (Bool × Letter)) : word world w = trace w := by
  induction w with
  | nil => rfl
  | cons pair _ ih => cases pair; rw [word, trace, ih]

theorem adaptive {X : Type} [Fintype X] [DecidableEq X]
    (p : Client Bool Letter X) (pay : X → ℝ) :
    value world p pay early = value world p pay late :=
  no_adaptive_gain world _ _ (fun l => by rw [word_trace, linear]) p pay

end Mettapedia.GSLT.Dynamics.HiddenCommitment
