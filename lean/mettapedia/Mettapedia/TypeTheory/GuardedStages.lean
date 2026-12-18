module

public import Mathlib.Order.Basic

/-!
# Guarded recursion on stage-indexed values

A stage-indexed value assigns a value to every natural stage, as in the topos
of trees (Birkedal, Møgelberg, Schwinghammer and Støvring, LMCS 2012).  A
definition `F` is **guarded** when its value at a stage depends only on earlier
stages (`Guarded`): stage `n` of a solution is fixed by stages `< n`, as in
Nakano's guarded recursion with the later modality (LICS 2000).

* **The later modality.**  `later a` shifts `a` by one stage, and stage `0` sees
  a default value.  A definition that reads its argument only through `later`
  is guarded (`guarded_of_later`).
* **At most one solution.**  Two solutions of a guarded definition agree at
  every stage, by induction on the stage (`guarded_fixedPoint_unique`).
* **Exactly one solution.**  The approximants obtained by applying the
  definition to `default` repeatedly settle stage `m` from the `(m + 1)`-st on
  (`approximant_stable`), and reading each stage off the approximant that
  settles it gives a solution (`guarded_fixedPoint_exists`,
  `guarded_existsUnique`).
* **Delay is an escape from the diagonal.**  No guarded definition is
  fixed-point free (`guarded_not_fixedPointFree`), so the negative reading of
  Lawvere's diagonal argument, which needs a fixed-point-free map such as
  Boolean negation, never applies to guarded maps.  The fixed points come from
  the guard, not from representability.
* **Counterexample.**  A definition that reads its own current stage need not
  have a solution: `a n = !a n` has none (`Control.no_solution`), and it is not
  guarded (`Control.not_guarded`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.GuardedStages

universe u

variable {α : Type u}

/-- **A guarded definition**: its value at a stage depends only on the values
of its argument at earlier stages. -/
def Guarded (F : (ℕ → α) → ℕ → α) : Prop :=
  ∀ (a b : ℕ → α) (n : ℕ), (∀ m < n, a m = b m) → F a n = F b n

/-- **Delay by one stage**; stage `0` sees `default`. -/
def later [Inhabited α] (a : ℕ → α) : ℕ → α
  | 0 => default
  | n + 1 => a n

/-- **A definition that reads its argument only through `later` is
guarded.** -/
theorem guarded_of_later [Inhabited α] (g : ℕ → α → α) :
    Guarded (fun a n => g n (later a n)) := by
  intro a b n agree
  cases n with
  | zero => rfl
  | succ n => exact congrArg (g (n + 1)) (agree n (Nat.lt_succ_self n))

/-- **A guarded definition has at most one solution.** -/
theorem guarded_fixedPoint_unique {F : (ℕ → α) → ℕ → α} (guarded : Guarded F)
    {a b : ℕ → α} (fixedA : F a = a) (fixedB : F b = b) : a = b := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n earlier =>
    rw [← fixedA, ← fixedB]
    exact guarded a b n earlier

/-! ### Existence: the approximants stabilize -/

/-- **The approximants** of a definition: start from `default` everywhere and
apply the definition `k` times. -/
def approximant [Inhabited α] (F : (ℕ → α) → ℕ → α) : ℕ → ℕ → α
  | 0 => fun _ => default
  | k + 1 => F (approximant F k)

/-- Consecutive approximants of a guarded definition agree below the earlier
index. -/
theorem approximant_succ_agree [Inhabited α] {F : (ℕ → α) → ℕ → α} (guarded : Guarded F) :
    ∀ k m, m < k → approximant F (k + 1) m = approximant F k m := by
  intro k
  induction k with
  | zero => intro m h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
      intro m h
      exact guarded _ _ m fun j hj => ih j (by omega)

/-- **Stage `m` is settled by the `(m + 1)`-st approximant.** -/
theorem approximant_stable [Inhabited α] {F : (ℕ → α) → ℕ → α} (guarded : Guarded F) (m : ℕ) :
    ∀ k, m < k → approximant F k m = approximant F (m + 1) m := by
  intro k hk
  induction k with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt | rfl
      · rw [approximant_succ_agree guarded k m lt, ih lt]
      · rfl

/-- **The solution**: each stage read off the approximant that settles it. -/
def solution [Inhabited α] (F : (ℕ → α) → ℕ → α) : ℕ → α :=
  fun n => approximant F (n + 1) n

/-- **A guarded definition has a solution.** -/
theorem guarded_fixedPoint_exists [Inhabited α] {F : (ℕ → α) → ℕ → α} (guarded : Guarded F) :
    F (solution F) = solution F := by
  funext n
  show F (solution F) n = F (approximant F n) n
  exact guarded _ _ n fun m lt => (approximant_stable guarded m n lt).symm

/-- **A guarded definition has exactly one solution** (Nakano's guarded fixed
points, in the stage-indexed reading). -/
theorem guarded_existsUnique [Inhabited α] {F : (ℕ → α) → ℕ → α} (guarded : Guarded F) :
    ∃! a, F a = a :=
  ⟨solution F, guarded_fixedPoint_exists guarded,
    fun _ fixed => guarded_fixedPoint_unique guarded fixed (guarded_fixedPoint_exists guarded)⟩

/-- **No guarded definition is fixed-point free.** So the negative reading of
the diagonal argument (`Logic.Diagonal.Lawvere.not_representable_of_fixedPointFree`),
which needs a fixed-point-free map, never applies to guarded maps: delay is an
escape from the diagonal, alongside partiality and stratification. -/
theorem guarded_not_fixedPointFree [Inhabited α] {F : (ℕ → α) → ℕ → α} (guarded : Guarded F) :
    ¬ ∀ a, F a ≠ a :=
  fun free => free _ (guarded_fixedPoint_exists guarded)

/-! ### Control: reading the current stage -/

namespace Control

/-- The unguarded self-negation `a n = !a n`. -/
def selfNegation (a : ℕ → Bool) : ℕ → Bool := fun n => !a n

/-- **It has no solution.** -/
theorem no_solution (a : ℕ → Bool) : selfNegation a ≠ a := fun fixed => by
  have stage := congrFun fixed 0
  cases h : a 0 <;> simp [selfNegation, h] at stage

/-- **It is not guarded**: two arguments that differ only at stage `0` give
different values at stage `0`. -/
theorem not_guarded : ¬ Guarded selfNegation := fun guarded =>
  absurd (guarded (fun _ => true) (fun _ => false) 0 (fun _ h => absurd h (Nat.not_lt_zero _)))
    (by simp [selfNegation])

end Control

end Mettapedia.TypeTheory.GuardedStages
