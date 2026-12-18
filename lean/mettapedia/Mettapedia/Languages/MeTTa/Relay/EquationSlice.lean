module

public import Mettapedia.Languages.MeTTa.Relay.EquationObservation

/-!
# Specialization at a fixed second argument

Two binary natural recursions can give different functions yet agree
at the arguments of their retained methods. For this grammar a finite
initial segment decides equality of those unary functions. The gain
need not be recoverable from the segment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.EquationSlice

open EquationRecursion EquationMethod EquationObservation

/-- After the first step, successive differences are geometric.
The initial difference can have a different sign or magnitude. -/
def delta (f : ℕ → ℕ) (n : ℕ) : ℤ := (f (n + 2) : ℤ) - f (n + 1)

theorem geometric (z : Body false) (s : Body true) (x : ℕ) :
    ∃ r : ℤ, ∀ n, delta (fun i => eval z s i x) (n + 1) =
        r * delta (fun i => eval z s i x) n := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (bound z s 1) with off | on'
  · obtain ⟨d,h⟩ := drops z s off
    refine ⟨1,fun n => ?_⟩
    have hg := gain_stable z s n
    simp only [delta, ← atDepth_correct, h (n+1), h n, Action.atInput, hg, off]
    push_cast
    ring
  · obtain ⟨r,t,h⟩ := translates z s on'
    refine ⟨r,fun n => ?_⟩
    simp only [delta, ← atDepth_correct, h (n+2), h (n+1), h n, Action.atInput]
    push_cast
    ring

/-- Two consecutive differences determine an entire geometric tail,
even when the common first difference is zero. -/
theorem determine {f g : ℕ → ℕ} {r t : ℤ}
    (hf : ∀ i, delta f (i+1) = r * delta f i)
    (hg : ∀ i, delta g (i+1) = t * delta g i)
    (e₀ : f 0 = g 0) (e₁ : f 1 = g 1) (e₂ : f 2 = g 2) (e₃ : f 3 = g 3) :
    ∀ n, f n = g n := by
  have a : delta f 0 = delta g 0 := by simp [delta, e₁, e₂]
  have b : delta f 1 = delta g 1 := by simp [delta, e₂, e₃]
  have same : ∀ i, delta f i = delta g i := by
    by_cases zero : delta g 0 = 0
    · have flat : ∀ i, delta f i = 0 ∧ delta g i = 0 := by
        intro i
        induction i with
        | zero => exact ⟨a.trans zero,zero⟩
        | succ i ih => simp [hf i,hg i,ih.1,ih.2]
      exact fun i => (flat i).1.trans (flat i).2.symm
    · change delta f (0+1) = delta g (0+1) at b
      rw [hf,hg,a] at b
      have ratio := mul_right_cancel₀ zero b
      intro i
      induction i with
      | zero => exact a
      | succ i ih => rw [hf,hg,ih,ratio]
  rintro (_|n)
  · exact e₀
  induction n with
  | zero => exact e₁
  | succ n ih =>
    have d := same n
    unfold delta at d
    change f (n+2) = g (n+2)
    omega

variable {z u : Body false} {s v : Body true} {x y : ℕ}

def firstFour (z : Body false) (s : Body true) (x : ℕ) :=
  (eval z s 0 x, eval z s 1 x, eval z s 2 x, eval z s 3 x)

theorem four_iff : firstFour z s x = firstFour u v y ↔
    ∀ n, eval z s n x = eval u v n y := by
  simp only [firstFour, Prod.mk.injEq]
  constructor
  · rintro ⟨a,b,c,d⟩
    obtain ⟨_,h⟩ := geometric z s x
    obtain ⟨_,g⟩ := geometric u v y
    exact determine h g a b c d
  · exact fun h => ⟨h 0,h 1,h 2,h 3⟩

/-- No shorter initial segment suffices, even at the same fixed input.
The sequences start 2,4,8,16 and 2,4,8,12. -/
theorem three_do_not_suffice :
    ∃ (s v : Body true), (∀ n < 3, eval .argument s n 2 = eval .argument v n 2) ∧
        eval .argument s 3 2 ≠ eval .argument v 3 2 := by
  refine ⟨.succ (.succ (.call (.call .argument))),
    .succ (.succ (.succ (.succ (.call .zero)))), ?_, by decide⟩
  rintro (_|_|_|n) h <;> first | decide | omega

/-- An accumulator ignored by the old program can be fixed to zero
in the new program without identifying the two binary functions. -/
theorem fixed_not_global :
    (∀ n, eval .zero addition n 42 = eval .argument addition n 0) ∧
      eval .zero addition 0 1 ≠ eval .argument addition 0 1 :=
  ⟨four_iff.mp (by decide), by decide⟩

end Mettapedia.Languages.MeTTa.Relay.EquationSlice
