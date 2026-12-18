module

public import Mettapedia.Algebra.IntegralQuadraticTest
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# An exact finite bound for coherent records

Each output coordinate is a pair consisting of a visible result and
an orthogonal record. Sum all contributions at the same coordinate
*before* taking norms. The matrix of amplitudes has Gaussian integer
numerators and one positive common denominator. The test is for a
contraction on all inputs, not merely for normalized columns.

The model is finite-dimensional. It addresses the successful block of
the experiment, not the physical construction of a dilation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.ProbabilityTheory.QuantumProbability.CoherentRecords

open Mettapedia.Algebra.IntegralQuadraticTest

variable {K : Type*} [Fintype K] {n : ℕ}

abbrev Amplitudes (K : Type*) (n : ℕ) := K → Fin n → ℤ × ℤ

def realForm (V : Amplitudes K n) : K ⊕ K → Fin (n+n) → ℤ
  | .inl k => Fin.append (fun j => (V k j).1) (fun j => -(V k j).2)
  | .inr k => Fin.append (fun j => (V k j).2) (fun j => (V k j).1)

noncomputable def act (V : Amplitudes K n) (x : Fin n → ℂ) (k : K) : ℂ :=
  ∑ j, (⟨(V k j).1, (V k j).2⟩ : ℂ) * x j

def flatten (x : Fin n → ℂ) := Fin.append (fun i => (x i).re) (fun i => (x i).im)

theorem flatten_surjective : Function.Surjective (flatten (n := n)) := by
  intro y
  refine ⟨fun i => ⟨y (Fin.castAdd n i), y (Fin.natAdd n i)⟩, ?_⟩
  exact Fin.append_castAdd_natAdd

noncomputable def mass {J : Type*} [Fintype J] (x : J → ℂ) : ℝ :=
  (∑ j, (x j).re ^ 2) + ∑ j, (x j).im ^ 2

omit [Fintype K] in
theorem output_re (V : Amplitudes K n) (x : Fin n → ℂ) (k : K) :
    (∑ j, (realForm V (.inl k) j : ℝ) * flatten x j) = (act V x k).re := by
  simp only [realForm, flatten, Fin.sum_univ_add, Fin.append_left, Fin.append_right, act,
    Complex.re_sum, Complex.mul_re, Int.cast_neg, neg_mul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, sub_eq_add_neg]

omit [Fintype K] in
theorem output_im (V : Amplitudes K n) (x : Fin n → ℂ) (k : K) :
    (∑ j, (realForm V (.inr k) j : ℝ) * flatten x j) = (act V x k).im := by
  simp only [realForm, flatten, Fin.sum_univ_add, Fin.append_left, Fin.append_right, act,
    Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]
  exact add_comm _ _

theorem realification (V : Amplitudes K n) (x : Fin n → ℂ) :
    energy (realForm V) (flatten x) = mass (act V x) := by
  simp only [energy, Fintype.sum_sum_type, output_re, output_im, mass]

def admissible (d : ℤ) (V : Amplitudes K n) : Bool :=
  decide (0 < d) && check (margin d (realForm V))

theorem input_mass (x : Fin n → ℂ) :
    (∑ j, (flatten x j)^2) = mass x := by
  simp only [mass, flatten, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem admissible_iff (d : ℤ) (V : Amplitudes K n) :
    admissible d V = true ↔
      0 < d ∧ ∀ x : Fin n → ℂ, mass (act V x) ≤ (d : ℝ)^2 * mass x := by
  rw [admissible, Bool.and_eq_true, decide_eq_true_eq, contraction_iff]
  apply and_congr_right
  intro _
  constructor
  · intro test x
    simpa only [realification, input_mass] using test (flatten x)
  · intro bound v
    obtain ⟨x,rfl⟩ := flatten_surjective v
    rw [realification,input_mass]
    exact bound x

abbrev Path (K : Type*) := K × ℤ × ℤ

def combine [DecidableEq K] (paths : List (Path K)) (k : K) : ℤ × ℤ :=
  (paths.map fun p => if p.1 = k then p.2 else 0).sum

def dot (u v : ℤ × ℤ) := u.1 * v.1 + u.2 * v.2

def row [DecidableEq K] (p : Path K) (ys : List (Path K)) :=
  (ys.map fun q => if p.1 = q.1 then dot p.2 q.2 else 0).sum

omit [Fintype K] in
theorem row_exact [DecidableEq K] (p : Path K) (ys : List (Path K)) :
    row p ys = dot p.2 (combine ys p.1) := by
  induction ys with
  | nil => simp [row, combine, dot]
  | cons y ys ih =>
    simp only [row, combine, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases same : p.1 = y.1
    · simp [← same, dot]
      ring
    · simp [same, Ne.symm same]

def sparseDot [DecidableEq K] (xs ys : List (Path K)) :=
  (xs.map fun p => row p ys).sum

theorem sparse_exact [DecidableEq K] (xs ys : List (Path K)) :
    sparseDot xs ys = ∑ k, dot (combine xs k) (combine ys k) := by
  induction xs with
  | nil => simp [sparseDot, combine, dot]
  | cons p xs ih =>
    change row p ys + sparseDot xs ys = _
    rw [row_exact, ih]
    have split (k : K) :
        dot (combine (p :: xs) k) (combine ys k) =
        (if p.1 = k then dot p.2 (combine ys k) else 0) + dot (combine xs k) (combine ys k) := by
      by_cases same : p.1 = k
      · simp [combine, same, dot]
        ring
      · simp [combine, same]
    simp_rw [split]
    simp [Finset.sum_add_distrib]

/-- Two paths of amplitude 3/5 on the same input. A distinct record
keeps the successful block contractive. Erasing that distinction while
adding amplitudes does not. -/
def two (r : Bool) : List (Path Bool) := [(false,3,0),(r,3,0)]

theorem separation :
    sparseDot (two true) (two true) = 18 ∧ sparseDot (two false) (two false) = 36 ∧
    admissible (n := 1) 5 (fun k _ => combine (two true) k) = true ∧
    admissible (n := 1) 5 (fun k _ => combine (two false) k) = false := by decide

end Mettapedia.ProbabilityTheory.QuantumProbability.CoherentRecords
