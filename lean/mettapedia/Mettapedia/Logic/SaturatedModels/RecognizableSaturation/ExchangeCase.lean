module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Shared Exchange Case: Source Consequence, Normal-Form Model, Finite Images, and Finite Impossibility

Formalizes the shared two-rule benchmark across all three tracks:
  - Signature: distinct unary functions `a, b, f, g` and constant `c`.
  - Equations: `g (f x) = x` and `a (b (f x)) = f x`.
  - Observations: `b c ≠ c` and `b (a c) ≠ c`.

Cleanly separates all five distinct semantic statuses (never conflating them!):
  1. `SourceConsequence`: holds in EVERY model of the two equations (NEITHER disequality is a
     source consequence, proved by the 1-element collapse model `unitCollapseModel`).
  2. An infinite witness (`natPositiveControl`: `f = g = id`, `a = Nat.pred`,
     `b = Nat.succ`, `c = 0`): BOTH `b c ≠ c` and `b (a c) ≠ c` hold. This structure is not the free word quotient: it identifies
     `f(c)` with `c`. A separation here rules out identification by the
     equations, since each step preserves evaluation in any model.
  3. `NamedFiniteImage` (`twoPointSwapModel` on `Fin 2`: `a = b = swap`, `f = g = id`, `c = 0`):
     `b c ≠ c` holds, while `b (a c) = c` collapses!
  4. `SomeFiniteSeparator`: holds for `b c ≠ c` (witnessed by `twoPointSwapModel`), FAILS for
     `b (a c) ≠ c`!
  5. `ImpossibilityForEveryFiniteModel` (`exchange_finite_implies_ba_eq_id`): for EVERY
     `[Finite α]` and EVERY model of `g (f x) = x` and `a (b (f x)) = f x`, `b (a x) = x`
     holds universally (so `b (a c) ≠ c` has NO finite separating model — an unbounded
     impossibility, NOT a failed bounded enumeration!).

Also includes an **adjacent negative control**: dropping `g (f x) = x` (keeping only
`a (b (f x)) = f x`) restores a finite 2-point model of `b (a c) ≠ c`!
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ExchangeCase

/-- A first-order model of the two-rule exchange signature `(a, b, f, g; c)`. -/
structure ExchangeModel where
  D : Type
  a : D → D
  b : D → D
  f : D → D
  g : D → D
  c : D

/-- The two source equations `g (f x) = x` and `a (b (f x)) = f x`. -/
def ExchangeModel.SatisfiesRules (M : ExchangeModel) : Prop :=
  (∀ x, M.g (M.f x) = x) ∧ (∀ x, M.a (M.b (M.f x)) = M.f x)

/-- Observation 1: `b (c) ≠ c`. -/
def ExchangeModel.ObsBC (M : ExchangeModel) : Prop := M.b M.c ≠ M.c

/-- Observation 2: `b (a (c)) ≠ c`. -/
def ExchangeModel.ObsBAC (M : ExchangeModel) : Prop := M.b (M.a M.c) ≠ M.c

/-! ### 1. Positive Infinite Control on `ℕ` (matching the normal-form algebra distinctions) -/

def natPositiveControl : ExchangeModel where
  D := ℕ
  a := Nat.pred
  b := Nat.succ
  f := id
  g := id
  c := 0

theorem natPositiveControl_satisfies : natPositiveControl.SatisfiesRules :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem natPositiveControl_obsBC : natPositiveControl.ObsBC := by
  simp [ExchangeModel.ObsBC, natPositiveControl]

theorem natPositiveControl_obsBAC : natPositiveControl.ObsBAC := by
  simp [ExchangeModel.ObsBAC, natPositiveControl]

/-! ### 2. Named Two-Point Swap Image (distinguishes `b(c) ≠ c`, collapses `b(a(c)) = c`) -/

def swap2 : Fin 2 → Fin 2
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩

def twoPointSwapModel : ExchangeModel where
  D := Fin 2
  a := swap2
  b := swap2
  f := id
  g := id
  c := ⟨0, by decide⟩

theorem twoPointSwapModel_satisfies : twoPointSwapModel.SatisfiesRules := by
  constructor
  · intro x; rfl
  · intro x
    rcases x with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl

theorem twoPointSwapModel_obsBC : twoPointSwapModel.ObsBC := by
  simp [ExchangeModel.ObsBC, twoPointSwapModel, swap2]

theorem twoPointSwapModel_collapses_obsBAC : ¬ twoPointSwapModel.ObsBAC := by
  simp [ExchangeModel.ObsBAC, twoPointSwapModel, swap2]

/-! ### 3. One-Element Collapse Control (proves neither disequality is a source consequence!) -/

def unitCollapseModel : ExchangeModel where
  D := PUnit
  a := fun _ => ()
  b := fun _ => ()
  f := fun _ => ()
  g := fun _ => ()
  c := ()

theorem unitCollapseModel_satisfies : unitCollapseModel.SatisfiesRules :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem unitCollapseModel_collapses_both :
    ¬ unitCollapseModel.ObsBC ∧ ¬ unitCollapseModel.ObsBAC :=
  ⟨fun h => h rfl, fun h => h rfl⟩

/-! ### 4. Unbounded Finite-Model Impossibility Theorem (`b(a(c)) ≠ c` fails in EVERY finite model) -/

/-- **Unbounded Finite-Model Obstruction**:
    In EVERY finite model of `g(f(x)) = x` and `a(b(f(x))) = f(x)`:
    1. `g ∘ f = id` makes `f` injective, hence surjective on a finite carrier;
    2. surjectivity of `f` lifts `a(b(f(x))) = f(x)` to `a(b(y)) = y` for ALL `y`;
    3. `a ∘ b = id` makes `b` injective, hence surjective on a finite carrier;
    4. surjectivity of `b` gives `b(a(y)) = y` for ALL `y`! -/
theorem exchange_finite_implies_ba_eq_id (M : ExchangeModel) [Finite M.D]
    (h : M.SatisfiesRules) : ∀ y : M.D, M.b (M.a y) = y := by
  have hf_inj : Function.Injective M.f := Function.LeftInverse.injective h.1
  have hf_surj : Function.Surjective M.f := Finite.surjective_of_injective hf_inj
  have hab : ∀ y : M.D, M.a (M.b y) = y := by
    intro y
    obtain ⟨x, rfl⟩ := hf_surj y
    exact h.2 x
  have hb_inj : Function.Injective M.b := Function.LeftInverse.injective hab
  have hb_surj : Function.Surjective M.b := Finite.surjective_of_injective hb_inj
  intro y
  obtain ⟨z, rfl⟩ := hb_surj y
  exact congrArg M.b (hab z)

theorem exchange_no_finite_model_obsBAC (M : ExchangeModel) [Finite M.D]
    (h : M.SatisfiesRules) : ¬ M.ObsBAC := fun hobs =>
  hobs (exchange_finite_implies_ba_eq_id M h M.c)

/-! ### 5. Adjacent Negative Case: Dropping `g(f(x)) = x` Restores a 2-Point Model of `b(a(c)) ≠ c`! -/

/-- Adjacent control where `f` is constant `0` (`a(b(f(x))) = f(x)` STILL holds, while `g(f(x)) = x`
    FAILS!), allowing a 2-point finite model with `b(a(c)) ≠ c`! -/
def adjacentWeakModel : ExchangeModel where
  D := Fin 2
  a := fun _ => ⟨0, by decide⟩
  b := fun _ => ⟨1, by decide⟩
  f := fun _ => ⟨0, by decide⟩
  g := fun _ => ⟨0, by decide⟩
  c := ⟨0, by decide⟩

theorem adjacentWeakModel_rule2 : ∀ x, adjacentWeakModel.a (adjacentWeakModel.b (adjacentWeakModel.f x)) =
    adjacentWeakModel.f x := fun _ => rfl

theorem adjacentWeakModel_fails_rule1 : ¬ (∀ x, adjacentWeakModel.g (adjacentWeakModel.f x) = x) := by
  intro h
  have h1 := h ⟨1, by decide⟩
  simp [adjacentWeakModel] at h1

theorem adjacentWeakModel_obsBAC : adjacentWeakModel.ObsBAC := by
  simp [ExchangeModel.ObsBAC, adjacentWeakModel]

#print axioms natPositiveControl_satisfies
#print axioms natPositiveControl_obsBC
#print axioms natPositiveControl_obsBAC
#print axioms twoPointSwapModel_satisfies
#print axioms twoPointSwapModel_obsBC
#print axioms twoPointSwapModel_collapses_obsBAC
#print axioms unitCollapseModel_collapses_both
#print axioms exchange_finite_implies_ba_eq_id
#print axioms exchange_no_finite_model_obsBAC
#print axioms adjacentWeakModel_rule2
#print axioms adjacentWeakModel_fails_rule1
#print axioms adjacentWeakModel_obsBAC

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ExchangeCase
