module

public import Mettapedia.Languages.Lean.Spec.Versions.IterationPermission

/-!
# Typed comparisons at decreasing natural bounds

The construction changes the representation of the starting bound once, then exposes a successor at each recursive call. Expressions used as operands may still depend on arbitrary local variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Counting

open NatLitArith (litE natE zeroE succE)
open LiteralFunctions
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y f e R yes no : Expr} {m n : Nat}

/-- A representation for mathematical induction. No conversion
procedure needs to construct this term. -/
def tally : Nat → Expr
  | 0 => zeroE
  | n+1 => succE (tally n)

theorem succ (ok : Basis t U s Γ) (h : Derives t U s Γ x (litE m) natE) :
    Derives t U s Γ (succE x) (litE (m+1)) natE :=
  .trans (unary ok.succ h) (.symm (ok.constructor _))

theorem spelling (ok : Basis t U s Γ) (m : Nat) :
    Derives t U s Γ (tally m) (litE m) natE := by
  induction m with
  | zero => exact .symm (ok.constructor 0)
  | succ _ ih => exact succ ok ih

theorem formed (ok : Basis t U s Γ) (m : Nat) :
    Derives t U s Γ (tally m) (tally m) natE :=
  .trans (spelling ok m) (.symm (spelling ok m))

theorem test (ok : Basis t U s Γ) (law : Cases t U s Γ e R yes yes no)
    (left : Derives t U s Γ x (litE m) natE) (right : Derives t U s Γ y (litE n) natE) :
    Derives t U s Γ (apply₂ e x y) (if m ≤ n then yes else no) R := by
  have cmp := order ok law m n
  simp only [Nat.ble_eq] at cmp
  exact .trans (case_congr law.typed left right) cmp

theorem le (ok : Basis t U s Γ) (law : Cases t U s Γ e R yes yes no)
    (left : Derives t U s Γ x (litE m) natE) (right : Derives t U s Γ y (litE n) natE)
    (small : m ≤ n) :
    Derives t U s Γ (apply₂ e x y) yes R := by
  simpa only [ite_eq_left small] using test ok law left right

theorem gt (ok : Basis t U s Γ) (law : Cases t U s Γ e R yes yes no)
    (left : Derives t U s Γ x (litE m) natE) (right : Derives t U s Γ y (litE n) natE)
    (large : n < m) :
    Derives t U s Γ (apply₂ e x y) no R := by
  simpa only [ite_eq_right (Nat.not_le_of_lt large)] using test ok law left right

theorem diagonal (ok : Basis t U s Γ) (law : Cases t U s Γ e R yes no no)
    (left : Derives t U s Γ x (litE m) natE) :
    Derives t U s Γ (apply₂ e x x) yes R := by
  have cmp := equality ok law m m
  rw [Nat.beq_refl m,ite_eq_left rfl] at cmp
  exact .trans (case_congr law.typed left left) cmp

/-- Only the initial comparison changes representation. A loop
can subsequently use the bound in constructor form, including as
an index of a proof argument. -/
theorem counted {r : Nat → Nat → Nat} (ok : Basis t U s Γ)
    (sig : HasBinary t U s Γ f natName)
    (on_tallies : ∀ m n, Derives t U s Γ (apply₂ f (tally m) (tally n)) (litE (r m n)) natE) :
    IterationPermission.Function t U s Γ f r :=
  ⟨sig,fun m n => .trans (congruence sig (.symm (spelling ok m)) (.symm (spelling ok n)))
    (on_tallies m n)⟩

end Mettapedia.Languages.Lean.Spec.Revision.Counting
