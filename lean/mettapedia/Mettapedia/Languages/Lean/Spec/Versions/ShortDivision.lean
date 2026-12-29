module

public import Mettapedia.Languages.Lean.Spec.Versions.RepeatedSubtraction

/-!
# Guarded calls of remainder and division

The shortcut for a dividend smaller than its divisor and the bounded logarithm both use order at the actual operands. The bound at which halving stops is part of the proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.ShortDivision

open NatLitArith (litE natE zeroE succE)
open LiteralFunctions
open Counting (spelling tally formed)
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y f u g e R yes no : Expr} {m n : Nat}

/-- A guard that tries to avoid division entirely. Its positive
arm must compute the residue even when the divisor is zero. -/
structure Shortcut (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f g e R yes no : Expr) : Prop where
  signature : HasBinary t U s Γ f natName
  order : Cases t U s Γ e R yes yes no
  general : IterationPermission.Function t U s Γ g Nat.mod
  zero : ∀ {y}, Derives t U s Γ y y natE → Derives t U s Γ (apply₂ f zeroE y) zeroE natE
  small : ∀ {y x}, Derives t U s Γ y y natE → Derives t U s Γ x x natE →
    Derives t U s Γ (apply₂ e y (succE x)) no R →
    Derives t U s Γ (apply₂ f (succE x) y) (succE x) natE
  more : ∀ {y x}, Derives t U s Γ y y natE → Derives t U s Γ x x natE →
    Derives t U s Γ (apply₂ e y (succE x)) yes R →
    Derives t U s Γ (apply₂ f (succE x) y) (apply₂ g (succE x) y) natE

theorem remainder (ok : Basis t U s Γ) (law : Shortcut t U s Γ f g e R yes no) :
    IterationPermission.Function t U s Γ f Nat.mod := by
  apply Counting.counted ok law.signature
  intro m n
  cases m with
  | zero =>
    change Derives _ _ _ _ _ (litE (0 % n)) _
    rw [Nat.zero_mod]
    exact .trans (law.zero (formed ok n)) (spelling ok 0)
  | succ m =>
    have x := spelling ok (m+1)
    have y := spelling ok n
    by_cases small : n ≤ m+1
    · exact .trans (law.more (formed ok n) (formed ok m) (Counting.le ok law.order y x small))
        (IterationPermission.call_at law.general x y)
    · have large := Nat.lt_of_not_ge small
      change Derives _ _ _ _ _ (litE ((m+1) % n)) _
      rw [Nat.mod_eq_of_lt large]
      exact .trans (law.small (formed ok n) (formed ok m) (Counting.gt ok law.order y x large)) x

/-- The logarithm needs only the quotient at two. Each round tests
the actual dividend rather than the bound. -/
structure Halvings (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f g e u R yes no : Expr) : Prop where
  signature : Derives t U s Γ f f (.forallE natE natE)
  order : Cases t U s Γ e R yes yes no
  quotient : IterationPermission.Function t U s Γ u Nat.div
  start : ∀ {x}, Derives t U s Γ x x natE → Derives t U s Γ (.app f x) (apply₂ g x x) natE
  zero : ∀ {x}, Derives t U s Γ x x natE → Derives t U s Γ (apply₂ g zeroE x) zeroE natE
  stop : ∀ {x n}, Derives t U s Γ x x natE → Derives t U s Γ n n natE →
    Derives t U s Γ (apply₂ e (twice zeroE) x) no R →
    Derives t U s Γ (apply₂ g (succE n) x) zeroE natE
  step : ∀ {x n}, Derives t U s Γ x x natE → Derives t U s Γ n n natE →
    Derives t U s Γ (apply₂ e (twice zeroE) x) yes R →
    Derives t U s Γ (apply₂ g (succE n) x) (succE (apply₂ g n (apply₂ u x (twice zeroE)))) natE

theorem loop (ok : Basis t U s Γ) (law : Halvings t U s Γ f g e u R yes no)
    (k : Nat) (arg : Derives t U s Γ x (litE m) natE) (enough : m ≤ k) :
    Derives t U s Γ (apply₂ g (tally k) x) (litE m.log2) natE := by
  induction k generalizing m x with
  | zero =>
    have eq := Nat.eq_zero_of_le_zero enough
    subst m
    exact .trans (law.zero (arg.trans arg.symm)) (ok.constructor 0).symm
  | succ k ih =>
    have typed := arg.trans arg.symm
    rw [Nat.log2_def m]
    by_cases again : 2 ≤ m
    · rw [ite_eq_left again]
      have smaller : m / 2 ≤ k := by omega
      exact .trans (law.step typed (formed ok k) (Counting.le ok law.order (two ok) arg again))
        (Counting.succ ok (ih (IterationPermission.call_at law.quotient arg (two ok)) smaller))
    · rw [ite_eq_right again]
      exact .trans (law.stop typed (formed ok k)
        (Counting.gt ok law.order (two ok) arg (Nat.lt_of_not_ge again))) (ok.constructor 0).symm

theorem logarithm (ok : Basis t U s Γ) (law : Halvings t U s Γ f g e u R yes no)
    (arg : Derives t U s Γ x (litE m) natE) :
    Derives t U s Γ (.app f x) (litE m.log2) natE :=
  .trans (unary law.signature (arg.trans (spelling ok m).symm))
    (.trans (law.start (formed ok m)) (loop ok law m (spelling ok m) (Nat.le_refl _)))

end Mettapedia.Languages.Lean.Spec.Revision.ShortDivision
