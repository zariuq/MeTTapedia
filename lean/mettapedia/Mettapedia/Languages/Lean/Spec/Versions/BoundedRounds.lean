module

public import Mettapedia.Languages.Lean.Spec.Versions.CountingProofs

/-!
# Changing arguments in a bounded computation

The guard on a recursive call can mention a computed operand. Passing to constructor form must therefore transport the guard as well as the result. Euclid's algorithm uses the invariant with a remainder as its next operand.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.BoundedRounds

open NatLitArith (litE natE zeroE succE)
open LiteralFunctions
open Counting (spelling tally formed)
open CountingProofs (Entry move run guard begin_call)
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y e R yes no f g q Q r : Expr} {i j k : Nat}
    {W : Expr → Expr} {op : Nat → Nat → Nat}

/-- The inductive invariant only has to treat operands written
as constructors. The proof argument can depend on both the
displayed bound and the first operand. -/
def Solves (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (g Q : Expr) (op : Nat → Nat → Nat) (k : Nat) :=
  ∀ {i j q}, i < k → Derives t U s Γ q q (guard Q (tally k) (tally i)) →
    Derives t U s Γ (run g (tally k) (tally i) (tally j) q) (litE (op i j)) natE

theorem resume (ok : Basis t U s Γ) (enter : Entry t U s Γ f g Q e R yes no W)
    (done : Solves t U s Γ g Q op k)
    (left : Derives t U s Γ x (litE i) natE) (right : Derives t U s Γ y (litE j) natE)
    (small : i < k) (proof : Derives t U s Γ q q (guard Q (tally k) x)) :
    Derives t U s Γ (run g (tally k) x y q) (litE (op i j)) natE := by
  obtain ⟨new,converted⟩ := move ok enter.valid enter.worker (formed ok k)
    (left.trans (spelling ok i).symm) (right.trans (spelling ok j).symm) proof
  exact .trans converted (done small new)

theorem started (ok : Basis t U s Γ) (enter : Entry t U s Γ f g Q e R yes no W)
    (step : ∀ k, Solves t U s Γ g Q op k → Solves t U s Γ g Q op (k+1)) :
    IterationPermission.Function t U s Γ f op := by
  have invariant (k : Nat) : Solves t U s Γ g Q op k := by
    induction k with
    | zero => intro i j q small; exact (Nat.not_lt_zero _ small).elim
    | succ k ih => exact step k ih
  apply Counting.counted ok enter.signature
  intro i j
  obtain ⟨q,proof,entry⟩ := begin_call ok enter i j
  exact entry.trans (invariant (i+1) (Nat.lt_succ_self i) proof)

/-- Each step consumes a proof at the old index and produces
a proof at the remainder, before the next recursive call. -/
structure Euclid (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (g Q r : Expr) : Prop where
  remainder : IterationPermission.Function t U s Γ r Nat.mod
  zero : ∀ {y n q}, Derives t U s Γ y y natE → Derives t U s Γ n n natE →
    Derives t U s Γ q q (guard Q (succE n) zeroE) →
    Derives t U s Γ (run g (succE n) zeroE y q) y natE
  next : ∀ {y n x q}, Derives t U s Γ y y natE → Derives t U s Γ n n natE →
    Derives t U s Γ x x natE → Derives t U s Γ q q (guard Q (succE n) (succE x)) →
    ∃ c, Derives t U s Γ c c (guard Q n (apply₂ r y (succE x))) ∧
      Derives t U s Γ (run g (succE n) (succE x) y q)
        (run g n (apply₂ r y (succE x)) (succE x) c) natE

theorem gcd (ok : Basis t U s Γ) (enter : Entry t U s Γ f g Q e R yes no W)
    (law : Euclid t U s Γ g Q r) :
    IterationPermission.Function t U s Γ f Nat.gcd := by
  apply started ok enter
  intro k done i j q small proof
  cases i with
  | zero =>
    rw [Nat.gcd_zero_left]
    exact .trans (law.zero (formed ok j) (formed ok k) proof) (spelling ok j)
  | succ i =>
    obtain ⟨c,issued,step⟩ := law.next (formed ok j) (formed ok k) (formed ok i) proof
    have old := spelling ok (i+1)
    have reduced := IterationPermission.call_at law.remainder (spelling ok j) old
    have smaller : j % (i+1) < k :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.succ_pos i)) (Nat.le_of_lt_succ small)
    rw [Nat.gcd_rec]
    exact .trans step (resume ok enter done reduced old smaller issued)

end Mettapedia.Languages.Lean.Spec.Revision.BoundedRounds
