module

public import Mettapedia.GSLT.Dynamics.ForkExperiments
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Certifying a basis of experimental predictions

Prefixing a test is linear, forking bilinear. To certify sufficiency it
therefore suffices to check these operations on the generators. The
generators need not be independent. No numerical rank threshold occurs.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.PredictiveTests

open ExperimentalTransport ForkExperiments
variable {A O S : Type} [Fintype O] [Fintype S] (W : World A S O)
  (B : Set (S → ℝ))

abbrev space := Submodule.span ℝ B

theorem prepend (closed : ∀ a o f, f ∈ B → probe W a o f ∈ space B)
    (a : A) (o : O) {f} (h : f ∈ space B) : probe W a o f ∈ space B := by
  induction h using Submodule.span_induction with
  | mem f hf => exact closed a o f hf
  | zero =>
    have e : probe W a o 0 = 0 := by ext; simp [probe]
    rw [e]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have e : probe W a o (x+y) = probe W a o x + probe W a o y := by
      ext; simp [probe,mul_add,Finset.sum_add_distrib]
    rw [e]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have e : probe W a o (r • x) = r • probe W a o x := by
      ext; simp [probe, Finset.mul_sum,mul_left_comm]
    rw [e]; exact Submodule.smul_mem _ r hx

omit [Fintype S] in
theorem scaled (f : S → ℝ) (rows : ∀ g ∈ B, f*g ∈ space B)
    {g} (h : g ∈ space B) : f*g ∈ space B := by
  induction h using Submodule.span_induction with
  | mem x hx => exact rows _ hx
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

omit [Fintype S] in
theorem closed_product (pairs : ∀ f ∈ B, ∀ g ∈ B, f*g ∈ space B)
    {f g} (h : f ∈ space B) (k : g ∈ space B) : f*g ∈ space B := by
  refine scaled _ _ ?_ k
  intro b mem
  rw [mul_comm]
  exact scaled _ _ (pairs b mem) h

theorem linear (stop : (fun _ => 1) ∈ space B)
    (closed : ∀ a o f, f ∈ B → probe W a o f ∈ space B) (w : List (A × O)) :
    word W w ∈ space B := by
  induction w with
  | nil => exact stop
  | cons h _ ih => cases h; exact prepend _ _ closed _ _ ih

omit [Fintype S] in
theorem agree (s t : S) (same : ∀ f ∈ B, f s = f t)
    {f} (h : f ∈ space B) : f s = f t := by
  induction h using Submodule.span_induction with
  | mem f hf => exact same f hf
  | zero => rfl
  | add _ _ _ _ ih jh => simp [ih,jh]
  | smul _ _ _ ih => simp [ih]

theorem exact (valid : ∀ f ∈ B, Test W f) (stop : (fun _ => 1) ∈ space B)
    (closed : ∀ a o f, f ∈ B → probe W a o f ∈ space B)
    (pairs : ∀ f ∈ B, ∀ g ∈ B, f*g ∈ space B) (s t : S) :
    key W s = key W t ↔ ∀ f ∈ B, f s = f t := by
  refine ⟨fun eq f h => Quotient.exact eq f (valid f h), ?_⟩
  intro same
  apply Quotient.sound
  intro f tf
  apply agree B _ _ same
  induction tf with
  | stop => exact stop
  | ask a o _ ih => exact prepend W B closed a o ih
  | fork _ _ ih jh => exact closed_product B pairs ih jh

end Mettapedia.GSLT.Dynamics.PredictiveTests
