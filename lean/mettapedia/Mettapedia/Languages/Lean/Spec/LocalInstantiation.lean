module

public import Mathlib.Data.List.Basic
public import Mettapedia.Languages.Lean.Spec.Metatheory

/-!
# An open expression at different positions in a telescope

A comparison can use the same local at different distances from the
nearest binder. The expression has a one-parameter presentation exactly
when substituting the original local into the proposed body recovers
the expression. This test includes occurrences under binders.

Specializing the comparison uses the actual local's typing derivation
in each telescope. The result type undergoes the same substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LocalInstantiation

/-- Remove the intervening positions. Reconstruction below detects any
occurrences that belonged to them. -/
def body : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e => body k (e.inst (.bvar 0))

theorem body_closed {e : Expr} {k : Nat} (h : e.ClosedN (k + 1)) :
    (body k e).ClosedN 1 := by
  induction k generalizing e with
  | zero => exact h
  | succ k ih => exact ih (h.inst (k := 0) (n := k + 1) (a := .bvar 0) (Nat.zero_lt_succ k))

/-- Substitution for the only possible loose variable is a shift. -/
theorem instantiate {e : Expr} {c : Nat} (h : e.ClosedN (c + 1)) (k : Nat) :
    e.inst (.bvar k) c = e.liftN k c := by
  induction e generalizing c with
  | bvar i =>
    have bound : i < c + 1 := h
    by_cases hi : i < c
    · rw [Expr.inst_bvar_lt hi, Expr.liftN_bvar_lt hi]
    have same : i = c := by omega
    subst i
    rw [Expr.inst_bvar_self, Expr.liftN_bvar, Expr.liftN_bvar]
    simp [Nat.add_comm]
  | app f a ihf iha => simp only [Expr.inst, Expr.liftN, ihf h.1, iha h.2]
  | lam t b iht ihb | forallE t b iht ihb =>
    simp only [Expr.inst, Expr.liftN, iht h.1, ihb h.2]
  | letE t v b iht ihv ihb =>
    simp only [Expr.inst, Expr.liftN, iht h.1, ihv h.2.1, ihb h.2.2]
  | proj _ _ s ihs => simp only [Expr.inst, Expr.liftN, ihs h]
  | sort | const | lit => rfl

theorem recover {x : Expr} (h : x.ClosedN 1) (k : Nat) :
    body k (x.inst (.bvar k)) = x := by
  rw [instantiate (c := 0) h]
  induction k with
  | zero => rw [Expr.liftN_zero, body]
  | succ k ih =>
    rw [body, Expr.inst_liftN_gap x _ k 0 0 (Nat.le_refl _) (Nat.zero_le _)]
    exact ih

/-- The reconstruction test is complete, and its parameterization is
unique even when the expression contains nested binders. -/
theorem factors_iff {e : Expr} {k : Nat} (h : e.ClosedN (k + 1)) :
    (body k e).inst (.bvar k) = e ↔ ∃! x : Expr, x.ClosedN 1 ∧ x.inst (.bvar k) = e := by
  constructor
  · intro restored
    refine ⟨body k e, ⟨body_closed h, restored⟩, ?_⟩
    rintro x ⟨closed, rfl⟩
    exact (recover closed k).symm
  · rintro ⟨x, ⟨closed, rfl⟩, _⟩
    rw [recover closed]

/-- A nearer variable and an outer variable cannot be identified as one
parameter, even if they have the same type. -/
theorem distinct_locals (k : Nat) :
    ¬ ∃ x : Expr, x.ClosedN 1 ∧
      x.inst (.bvar (k + 1)) = .app (.bvar (k + 1)) (.bvar 0) := by
  rintro ⟨x, closed, same⟩
  have missing := Expr.hasLooseBVar_liftN_gap x (n := k + 1) (c := 0) (i := 0) (Nat.le_refl _)
    (by omega)
  rw [instantiate (c := 0) closed] at same
  rw [same] at missing
  simp [Expr.hasLooseBVar] at missing

end Mettapedia.Languages.Lean.Spec.LocalInstantiation
