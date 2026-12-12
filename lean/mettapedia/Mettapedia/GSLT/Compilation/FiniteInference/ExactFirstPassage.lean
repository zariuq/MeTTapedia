module

public import Mettapedia.GSLT.Compilation.FiniteInference.Probability
public import Mettapedia.GSLT.Compilation.FiniteInference.Transform
public import Mettapedia.ProbabilityTheory.Hypercube.FirstPassageEquations
public import Mettapedia.ProbabilityTheory.Hypercube.FirstPassagePathLaw

/-! # Exact finite-state first-passage probabilities on the arithmetic Transform machine

The query examines the positive entries of a rational stochastic table,
pins the target and impossible states, and emits rational arithmetic for
Cramer's rule. No horizon or error tolerance is supplied. Laplace expansion
gives an executable reference determinant; its program size grows factorially.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteInference.ExactFirstPassage

open Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Hypercube
open FirstPassageEquations QualitativeFirstPassage
open scoped Matrix ENNReal

abbrev Table (n : Nat) := Matrix (Fin n) (Fin n) ℚ

def determinant : (n : Nat) → Table n → Scalar ℚ
  | 0, _ => .literal 1
  | n+1, a => Scalar.sumOfFn fun j =>
    .apply .mul (.literal ((-1)^(j : Nat) * a 0 j)) (determinant n (a.submatrix Fin.succ j.succAbove))

theorem determinant_value (n : Nat) (a : Table n) : (determinant n a).value = some a.det := by
  induction n with
  | zero => simp [determinant,Matrix.det_isEmpty,Scalar.value]
  | succ n ih =>
    rw [determinant,Matrix.det_succ_row_zero]
    apply Scalar.value_sumOfFn
    intro j
    simp [Scalar.value,ih,Operation.execute]

variable {n : Nat}

def support (a : Table n) (x : Fin n) : Finset (Fin n) := Finset.univ.filter (fun y => 0 < a x y)

def unknown (a : Table n) (goal : Fin n → Bool) (x : Fin n) :=
  !goal x && possible (support a) goal x

def system (a : Table n) (goal : Fin n → Bool) := coefficient a (unknown a goal)

def request (a : Table n) (goal : Fin n → Bool) (x : Fin n) : Scalar ℚ :=
  let matrix := system a goal
  .apply .div (determinant n (matrix.updateCol x (boundary goal))) (determinant n matrix)

variable (a : Table n) (goal : Fin n → Bool) (K : Fin n → Prob (Fin n))

def Represents := ∀ x y, (a x y : ℝ) = (K x).1 y

private theorem selected (rep : Represents a K) : CoherentSelection K goal (unknown a goal) := by
  apply reachable_selection
  intro x y
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and, ← rep x y,Rat.cast_pos]

private theorem cast_matrix (rep : Represents a K) :
    (Rat.castHom ℝ).mapMatrix (system a goal) = coefficient (weightsOf K) (unknown a goal) := by
  ext x y
  change (((system a goal) x y : ℚ) : ℝ) = _
  have one : (((1 : Table n) x y : ℚ) : ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) x y := by
    simp only [Matrix.one_apply]
    split <;> norm_num
  cases h : unknown a goal x <;>
    simp only [system, coefficient, Matrix.sub_apply, Matrix.of_apply, weightsOf, h,
      Bool.false_eq_true, ↓reduceIte, Rat.cast_sub, one, Rat.cast_zero, rep x y]

private theorem cast_updated (rep : Represents a K) (x : Fin n) :
    (Rat.castHom ℝ).mapMatrix ((system a goal).updateCol x (boundary goal)) =
      (coefficient (weightsOf K) (unknown a goal)).updateCol x (boundary goal) := by
  ext i j
  change (((system a goal).updateCol x (boundary goal) i j : ℚ) : ℝ) = _
  by_cases eq : j = x
  · cases h : goal i <;> simp [eq,boundary,h]
  · simpa [Matrix.updateCol_apply,eq] using congrFun (congrFun (cast_matrix a goal K rep) i) j

theorem denominator_nonzero (rep : Represents a K) : (system a goal).det ≠ 0 := by
  have cast := (Rat.castHom ℝ).map_det (system a goal)
  rw [cast_matrix a goal K rep] at cast
  intro zero
  exact nonsingular K goal _ (selected a goal K rep) (cast.symm.trans (by simp [zero]))

def ratio (x : Fin n) := ((system a goal).updateCol x (boundary goal)).det / (system a goal).det

theorem evaluated (rep : Represents a K) (x : Fin n) : (request a goal x).value = some (ratio a goal x) := by
  simp [request,Scalar.value,determinant_value,Operation.execute,denominator_nonzero a goal K rep,ratio]

theorem ratio_exact (rep : Represents a K) (x : Fin n) : (ratio a goal x : ℝ) = limit K goal x := by
  have num := (Rat.castHom ℝ).map_det ((system a goal).updateCol x (boundary goal))
  have den := (Rat.castHom ℝ).map_det (system a goal)
  rw [cast_updated a goal K rep x] at num
  rw [cast_matrix a goal K rep] at den
  rw [ratio,Rat.cast_div]
  change (Rat.castHom ℝ) _ / (Rat.castHom ℝ) _ = _
  rw [num,den]
  exact cramer_value K goal _ (selected a goal K rep) x

theorem transform_answer (rep : Represents a K) (x : Fin n) (q : ℚ) :
    Relation.ReflTransGen Transform.Firing
      {Transform.Fact.running (Instruction.compile (request a goal x)) []} {.answer (.value q)} ↔
      (q : ℝ) = limit K goal x := by
  rw [Transform.compiled_answer_iff,evaluated a goal K rep]
  change Transform.Answer.value q = .value (ratio a goal x) ↔ _
  rw [Transform.Answer.value.injEq, ← ratio_exact a goal K rep x]
  exact ⟨fun h => congrArg _ h, fun h => Rat.cast_injective (α := ℝ) h⟩

theorem trajectory_answer (rep : Represents a K) (x : Fin n) :
    Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel.markovSequenceMeasure (FirstPassagePathLaw.model K x)
      {ω | ∃ t, goal (ω t) = true} = ENNReal.ofReal ((ratio a goal x : ℚ) : ℝ) := by
  rw [FirstPassagePathLaw.event_law,ratio_exact a goal K rep]

/-- The numerical assumptions for interpreting a rational table as a
stochastic kernel are checked on its finite rows. -/
def Stochastic := ∀ i, (∀ j, 0 ≤ a i j) ∧ ∑ j, a i j = 1

theorem stochastic_of_represents {a : Table n} {K : Fin n → Prob (Fin n)} (rep : Represents a K) :
    Stochastic a := by
  intro x
  constructor
  · intro y
    have h : (0 : ℝ) ≤ (a x y : ℝ) := (rep x y).symm ▸ (K x).2.1 y
    exact Rat.cast_nonneg.mp h
  · apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_sum,Rat.cast_one]
    exact (Finset.sum_congr rfl (fun y _ => rep x y)).trans (K x).2.2

instance : Decidable (Stochastic a) := by
  unfold Stochastic
  letI (i : Fin n) : Decidable (∀ j : Fin n, 0 ≤ a i j) := Fintype.decidableForallFintype
  exact Fintype.decidableForallFintype

noncomputable def realRows (valid : Stochastic a) (i : Fin n) : Prob (Fin n) :=
  ⟨fun j => (a i j : ℝ), fun j => Rat.cast_nonneg.mpr ((valid i).1 j),
    by
      change (∑ j, (a i j : ℝ)) = 1
      rw [← Rat.cast_sum, (valid i).2, Rat.cast_one]⟩

def compile? (s : Fin n) : Option (List (Instruction ℚ)) :=
  if Stochastic a then some (Instruction.compile (request a goal s)) else none

theorem accepts_iff (s : Fin n) : (compile? a goal s).isSome = true ↔ Stochastic a := by
  unfold compile?
  split <;> simp_all

/-- Checked public entry from the weights to the emitted program and
its unique rational answer. -/
theorem compiled (valid : Stochastic a) (s : Fin n) :
    ∃ code, compile? a goal s = some code ∧ ∀ q : ℚ,
      Relation.ReflTransGen Transform.Firing {Transform.Fact.running code []} {.answer (.value q)} ↔
        (q : ℝ) = limit (realRows a valid) goal s :=
  ⟨_,by simp [compile?,valid],fun q => transform_answer a goal _ (fun _ _ => rfl) s q⟩

namespace Controls

/-- At state 0 retry with probability 1/2, reach the target with 1/3,
and enter a closed failure state with 1/6. -/
def retry : Table 3 := !![1/2,1/3,1/6; 0,1,0; 0,0,1]
def arrived (i : Fin 3) : Bool := decide (i = 1)

theorem valid : Stochastic retry := by decide +kernel
theorem computed : (request retry arrived 0).value = some (2/3) := by decide +kernel

theorem actual_firing :
    Relation.ReflTransGen Transform.Firing {Transform.Fact.running (Instruction.compile (request retry arrived 0)) []}
      {.answer (.value (2/3))} := by
  rw [Transform.compiled_answer_iff,computed]
  rfl

theorem probability :
    Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel.markovSequenceMeasure
      (FirstPassagePathLaw.model (realRows retry valid) 0) {ω | ∃ t, arrived (ω t) = true} =
        ENNReal.ofReal (2/3) := by
  rw [FirstPassagePathLaw.event_law]
  have exactValue := (transform_answer retry arrived (realRows retry valid) (fun _ _ => rfl) 0 (2/3)).mp actual_firing
  rw [← exactValue]
  norm_num

example : compile? (0 : Table 3) arrived 0 = none := by simp [compile?,Stochastic]
example : (request retry arrived 1).value = some 1 ∧ (request retry arrived 2).value = some 0 := by decide +kernel

end Controls

end Mettapedia.GSLT.Compilation.FiniteInference.ExactFirstPassage
