module

public import Mettapedia.ProbabilityTheory.Hypercube.RectangularFirstPassage
public import Mettapedia.GSLT.Compilation.FiniteInference.ExactFirstPassage

/-! # Rational finite-horizon imprecise first passage on Transform

The program emits every action's one-step expectation and a minimum or
maximum across actions. Its value is the corresponding attainable endpoint
over history-dependent randomized policies. The arithmetic expression
expands the finite computation tree.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.FiniteInference.RectangularStopping

open Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Hypercube RectangularFirstPassage
open scoped BigOperators Matrix

variable {n k : Nat}
abbrev Table (n k : Nat) := Fin n → Fin (k+1) → Fin n → ℚ

def extreme {R : Type*} [LinearOrder R] (high : Bool) (v : Fin (k+1) → R) :=
  if high then Finset.univ.sup' Finset.univ_nonempty v else Finset.univ.inf' Finset.univ_nonempty v

private theorem below_fold {R : Type*} [LinearOrder R] (c z : R) (items : List R) :
    c ≤ items.foldl min z ↔ c ≤ z ∧ ∀ a ∈ items, c ≤ a := by
  induction items generalizing z with
  | nil => simp
  | cons a xs ih => simp [ih,and_assoc]

private theorem fold_min {R : Type*} [LinearOrder R] (v : Fin (k+1) → R) :
    (List.ofFn fun j : Fin k => v j.succ).foldl min (v 0) = Finset.univ.inf' Finset.univ_nonempty v := by
  have below (c : R) : c ≤ (List.ofFn fun j : Fin k => v j.succ).foldl min (v 0) ↔ ∀ i, c ≤ v i := by
    rw [below_fold]
    constructor
    · rintro ⟨head,tail⟩
      exact Fin.cases head (fun j => tail _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
    · intro h
      exact ⟨h 0,fun a mem => by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem; exact h j.succ⟩
  exact le_antisymm (Finset.le_inf' _ _ fun i _ => (below _).mp le_rfl i)
    ((below _).mpr fun i => Finset.inf'_le _ (Finset.mem_univ i))

private theorem extremum_eval (high : Bool) (f : Fin (k+1) → Scalar ℚ) (v : Fin (k+1) → ℚ)
    (ok : ∀ i, (f i).value = some (v i)) :
    (extremum (if high then .max else .min) f).value = some (extreme high v) := by
  cases high with
  | false => exact (extremum_value .min min (fun _ _ => rfl) f v ok).trans (congrArg some (fold_min v))
  | true => exact (extremum_value .max max (fun _ _ => rfl) f v ok).trans (congrArg some (fold_min (R := ℚᵒᵈ) v))

def scalar (a : Table n k) (goal : Fin n → Bool) (high : Bool) : Nat → Fin n → Scalar ℚ
  | 0,x => .literal (if goal x then 1 else 0)
  | h+1,x => if goal x then .literal 1 else
    extremum (if high then .max else .min) (fun i =>
      Scalar.sumOfFn (fun y => .apply .mul (.literal (a x i y)) (scalar a goal high h y)))

def number (a : Table n k) (goal : Fin n → Bool) (high : Bool) : Nat → Fin n → ℚ
  | 0,x => if goal x then 1 else 0
  | h+1,x => if goal x then 1 else extreme high (fun i => ∑ y, a x i y * number a goal high h y)

theorem scalar_value (a : Table n k) (goal : Fin n → Bool) (high : Bool) (h : Nat) (x : Fin n) :
    (scalar a goal high h x).value = some (number a goal high h x) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    cases gx : goal x
    · simp only [scalar,number,gx,Bool.false_eq_true,↓reduceIte]
      apply extremum_eval
      intro i
      apply Scalar.value_sumOfFn
      intro y
      simp [Scalar.value,Operation.execute,ih]
    · simp [scalar,number,gx,Scalar.value]

private theorem cast_extreme (high : Bool) (v : Fin (k+1) → ℚ) :
    ((extreme high v : ℚ) : ℝ) = extreme high (fun i => (v i : ℝ)) := by
  cases high with
  | false => exact Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty (fun z : ℚ => (z : ℝ)) Rat.cast_min
  | true => exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun z : ℚ => (z : ℝ)) Rat.cast_max

theorem exact (a : Table n k) (goal : Fin n → Bool) (high : Bool) (rows : Fin n → Fin (k+1) → Prob (Fin n))
    (rep : ∀ x i y, (a x i y : ℝ) = (rows x i).1 y) (h : Nat) (x : Fin n) :
    (number a goal high h x : ℝ) = if high then upper rows goal h x else lower rows goal h x := by
  induction h generalizing x with
  | zero => cases high <;> cases gx : goal x <;> simp [number,lower,upper,gx]
  | succ h ih =>
    cases gx : goal x
    · simp only [number,gx,Bool.false_eq_true,↓reduceIte,cast_extreme,Rat.cast_sum,Rat.cast_mul,rep,ih]
      cases high <;> simp [extreme,lower,upper,lowerStep,upperStep,gx,FiniteCredal.expectation]
    · cases high <;> simp [number,lower,upper,lowerStep,upperStep,gx]

def Stochastic (a : Table n k) := ∀ i, ExactFirstPassage.Stochastic (fun x y => a x i y)
instance (a : Table n k) : Decidable (Stochastic a) := by
  unfold Stochastic
  letI : DecidablePred (fun i : Fin (k+1) => ExactFirstPassage.Stochastic (fun x y => a x i y)) :=
    fun i => ExactFirstPassage.instDecidableStochastic (fun x y => a x i y)
  exact Fintype.decidableForallFintype

noncomputable def kernels (a : Table n k) (valid : Stochastic a) (x : Fin n) (i : Fin (k+1)) : Prob (Fin n) :=
  ExactFirstPassage.realRows (fun s y => a s i y) (valid i) x

def compile? (a : Table n k) (goal : Fin n → Bool) (high : Bool) (h : Nat) (x : Fin n) :=
  if Stochastic a then some (Instruction.compile (scalar a goal high h x)) else none

theorem compiled (a : Table n k) (goal : Fin n → Bool) (valid : Stochastic a) (high : Bool) (h : Nat) (x : Fin n) :
    ∃ code, compile? a goal high h x = some code ∧ ∀ q : ℚ,
      Relation.ReflTransGen Transform.Firing {Transform.Fact.running code []} {.answer (.value q)} ↔
        (q : ℝ) = (if high then upper (kernels a valid) goal h x else lower (kernels a valid) goal h x) := by
  refine ⟨Instruction.compile (scalar a goal high h x),by simp [compile?,valid],fun q => ?_⟩
  rw [Transform.compiled_answer_iff,scalar_value, ← exact a goal high _ (fun _ _ _ => rfl)]
  change (Transform.Answer.value q = .value (number a goal high h x)) ↔ _
  rw [Transform.Answer.value.injEq]
  exact ⟨fun eq => congrArg _ eq, fun eq => Rat.cast_injective (α := ℝ) eq⟩

namespace Controls
/-- At the initial state, the actions have respective one-step hit probabilities
one quarter and three quarters. Both successor states stay put. -/
def options : Table 3 1 := fun x i y =>
  if x = 0 then (if i = 0 then ![0,1/4,3/4] else ![0,3/4,1/4]) y
  else if x = y then 1 else 0

def target (x : Fin 3) := decide (x = 1)
theorem valid : Stochastic options := by decide +kernel

theorem actual_codes : (scalar options target false 2 0).value = some (1/4) ∧
    (scalar options target true 2 0).value = some (3/4) := by decide +kernel

theorem actual_firings :
    Relation.ReflTransGen Transform.Firing
      {Transform.Fact.running (Instruction.compile (scalar options target false 2 0)) []} {.answer (.value (1/4))} ∧
    Relation.ReflTransGen Transform.Firing
      {Transform.Fact.running (Instruction.compile (scalar options target true 2 0)) []} {.answer (.value (3/4))} := by
  rw [Transform.compiled_answer_iff,actual_codes.1,Transform.compiled_answer_iff,actual_codes.2]
  exact ⟨rfl,rfl⟩

end Controls
end Mettapedia.GSLT.Compilation.FiniteInference.RectangularStopping
