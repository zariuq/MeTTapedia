module

public import Mettapedia.Languages.Lean.KernelModule.ApplicationSpine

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

namespace Mettapedia.Languages.Lean.KernelModule.LocalInstantiation

open Mettapedia.Languages.Lean.Spec
open CheckedCalls (ObservedComparison)

/-- Remove the intervening positions. Reconstruction below detects any
occurrences that belonged to them. -/
def body : ℕ → Expr → Expr
  | 0, e => e
  | k + 1, e => body k (e.inst (.bvar 0))

theorem body_closed {e : Expr} {k : ℕ} (h : e.ClosedN (k + 1)) :
    (body k e).ClosedN 1 := by
  induction k generalizing e with
  | zero => exact h
  | succ k ih => exact ih (h.inst (k := 0) (n := k + 1) (a := .bvar 0) (Nat.zero_lt_succ k))

/-- Substitution for the only possible loose variable is a shift. -/
theorem instantiate {e : Expr} {c : ℕ} (h : e.ClosedN (c + 1)) (k : ℕ) :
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

theorem recover {x : Expr} (h : x.ClosedN 1) (k : ℕ) :
    body k (x.inst (.bvar k)) = x := by
  rw [instantiate (c := 0) h]
  induction k with
  | zero => rw [Expr.liftN_zero, body]
  | succ k ih =>
    rw [body, Expr.inst_liftN_gap x _ k 0 0 le_rfl (Nat.zero_le _)]
    exact ih

/-- The reconstruction test is complete, and its parameterization is
unique even when the expression contains nested binders. -/
theorem factors_iff {e : Expr} {k : ℕ} (h : e.ClosedN (k + 1)) :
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
theorem distinct_locals (k : ℕ) :
    ¬ ∃ x : Expr, x.ClosedN 1 ∧
      x.inst (.bvar (k + 1)) = .app (.bvar (k + 1)) (.bvar 0) := by
  rintro ⟨x, closed, same⟩
  have missing := Expr.hasLooseBVar_liftN_gap x (n := k + 1) (c := 0) (i := 0) le_rfl
    (by omega)
  rw [instantiate (c := 0) closed] at same
  rw [same] at missing
  simp [Expr.hasLooseBVar] at missing

/-- An instance of an observed open comparison in the caller's telescope.
The body can retain earlier dependencies in the prefix `Γ`. -/
theorem at_local {h : Host} {facts : CheckedCalls.SourceFacts} {K : Setting}
    {Γ Δ : List LocalDecl} {k : ℕ} {e A B : Expr} {eqs : Equation → Prop}
    (host : HostOK (hostRelations h) facts) (rules : ∀ df ∈ K.eqL, eqs df)
    (ops : ∀ op ∈ K.arithL, op.Family K.ext K.pg K.E eqs K.U K.safety)
    (source : ObservedComparison facts h K (.cdecl A :: Γ) (body k e) (body k e) B)
    (argument : ObservedComparison facts h K (Γ ++ Δ) (.bvar k) (.bvar k) A)
    (restored : (body k e).inst (.bvar k) = e) :
    TypedDefEq K.ext K.pg K.E eqs K.U K.safety (Γ ++ Δ) e e (B.inst (.bvar k)) := by
  have instanceProof := ApplicationSpine.beta_diagonal (K := K) (Γ := Γ ++ Δ)
    ((source.sound host rules ops).append Δ) (argument.sound host rules ops)
  rwa [restored] at instanceProof

#print axioms factors_iff
#print axioms distinct_locals
#print axioms at_local

end Mettapedia.Languages.Lean.KernelModule.LocalInstantiation
