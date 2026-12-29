module

public import Mettapedia.Languages.Lean.Spec.Versions.Counting

/-!
# The two results of bounded subtraction

A positive divisor is checked once at entry. The loop retains its proof, a fresh proof of its bound and a decreasing external measure. The zero-divisor case bypasses the loop.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.RepeatedSubtraction

open NatLitArith (litE natE zeroE succE)
open LiteralFunctions
open Counting (spelling tally formed)
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y f u g p q e R yes no : Expr} {m n : Nat}

/-- The two ways of observing repeated subtraction. The quotient
observes how many times the step was taken. The remainder observes
the value left at the end. -/
inductive View
  | count | rest

def View.stop : View → Expr → Expr
  | .count, _ => zeroE
  | .rest, x => x

def View.next : View → Expr → Expr
  | .count, x => succE x
  | .rest, x => x

def View.measure : View → Nat → Nat → Nat
  | .count => Nat.div
  | .rest => Nat.mod

def run (g y p n x q : Expr) := Expr.app (.app (.app (apply₂ g y p) n) x) q

/-- Each reference to a guard is a typed comparison. P and Q
are the actual types of the two arguments supplied to the loop.
The second changes when the bound or dividend changes. -/
structure Clauses (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (v : View) (f g e u R yes no : Expr)
    (P : Expr → Expr) (Q : Expr → Expr → Expr → Expr) : Prop where
  signature : HasBinary t U s Γ f natName
  order : Cases t U s Γ e R yes yes no
  difference : IterationPermission.Function t U s Γ u Nat.sub
  outside : ∀ {y x}, Derives t U s Γ y y natE → Derives t U s Γ x x natE →
    Derives t U s Γ (apply₂ e (succE zeroE) y) no R →
    Derives t U s Γ (apply₂ f x y) (v.stop x) natE
  enter : ∀ {y x}, Derives t U s Γ y y natE → Derives t U s Γ x x natE →
    Derives t U s Γ (apply₂ e (succE zeroE) y) yes R →
    ∃ p q, Derives t U s Γ p p (P y) ∧ Derives t U s Γ q q (Q y (succE x) x) ∧
      Derives t U s Γ (apply₂ f x y) (run g y p (succE x) x q) natE
  finish : ∀ {y x p n q}, Derives t U s Γ y y natE → Derives t U s Γ x x natE →
    Derives t U s Γ p p (P y) → Derives t U s Γ n n natE →
    Derives t U s Γ q q (Q y (succE n) x) → Derives t U s Γ (apply₂ e y x) no R →
    Derives t U s Γ (run g y p (succE n) x q) (v.stop x) natE
  again : ∀ {y x p n q}, Derives t U s Γ y y natE → Derives t U s Γ x x natE →
    Derives t U s Γ p p (P y) → Derives t U s Γ n n natE →
    Derives t U s Γ q q (Q y (succE n) x) → Derives t U s Γ (apply₂ e y x) yes R →
    ∃ q', Derives t U s Γ q' q' (Q y n (apply₂ u x y)) ∧
      Derives t U s Γ (run g y p (succE n) x q)
        (v.next (run g y p n (apply₂ u x y) q')) natE

variable {v : View} {P : Expr → Expr} {Q : Expr → Expr → Expr → Expr}

theorem halt (v : View) (ok : Basis t U s Γ) (left : Derives t U s Γ x (litE m) natE)
    (done : n = 0 ∨ m < n) :
    Derives t U s Γ (v.stop x) (litE (v.measure m n)) natE := by
  cases v
  · have eq : m / n = 0 := by
      rcases done with rfl|lt
      · exact Nat.div_zero m
      · exact Nat.div_eq_of_lt lt
    change Derives _ _ _ _ zeroE (litE (m / n)) _
    rw [eq]
    exact .symm (ok.constructor 0)
  · have eq : m % n = m := by
      rcases done with rfl|lt
      · exact Nat.mod_zero m
      · exact Nat.mod_eq_of_lt lt
    change Derives _ _ _ _ x (litE (m % n)) _
    rwa [eq]

theorem advance (v : View) (ok : Basis t U s Γ) (positive : 0 < n) (small : n ≤ m)
    (ih : Derives t U s Γ x (litE (v.measure (m-n) n)) natE) :
    Derives t U s Γ (v.next x) (litE (v.measure m n)) natE := by
  cases v
  · change Derives _ _ _ _ (succE x) (litE (m / n)) _
    rw [Nat.div_eq_sub_div positive small]
    exact Counting.succ ok ih
  · change Derives _ _ _ _ x (litE (m % n)) _
    rw [Nat.mod_eq_sub_mod small]
    exact ih

/-- The arithmetic bound is external to the typing of Q. A proof
of Q alone supplies no termination argument. Each recursive step
also has to produce a new proof at the exact next bound. -/
theorem loop (ok : Basis t U s Γ) (law : Clauses t U s Γ v f g e u R yes no P Q)
    (right : Derives t U s Γ y (litE n) natE) (positive : 0 < n)
    (arg : Derives t U s Γ p p (P y)) (k : Nat)
    (left : Derives t U s Γ x (litE m) natE) (lt : m < k)
    (bound : Derives t U s Γ q q (Q y (tally k) x)) :
    Derives t U s Γ (run g y p (tally k) x q) (litE (v.measure m n)) natE := by
  have ty := right.trans right.symm
  induction k generalizing m x q with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ k ih =>
    have tx := left.trans left.symm
    by_cases small : n ≤ m
    · obtain ⟨q',proof,step⟩ := law.again ty tx arg (formed ok k) bound
        (Counting.le ok law.order right left small)
      have next := IterationPermission.call_at law.difference left right
      have decreased : m - n < k := by omega
      exact .trans step (advance v ok positive small (ih next decreased proof))
    · have large := Nat.lt_of_not_ge small
      exact .trans (law.finish ty tx arg (formed ok k) bound
        (Counting.gt ok law.order right left large)) (halt v ok left (.inr large))

theorem compute (ok : Basis t U s Γ) (law : Clauses t U s Γ v f g e u R yes no P Q) :
    IterationPermission.Function t U s Γ f v.measure := by
  apply Counting.counted ok law.signature
  intro m n
  have x := spelling ok m
  have y := spelling ok n
  by_cases positive : 0 < n
  · obtain ⟨p,q,arg,bound,step⟩ := law.enter (formed ok n) (formed ok m)
      (Counting.le ok law.order (one ok) y positive)
    exact .trans step (loop ok law y positive arg (m+1) x (Nat.lt_succ_self m) bound)
  · have none := Nat.eq_zero_of_not_pos positive
    exact .trans (law.outside (formed ok n) (formed ok m)
      (Counting.gt ok law.order (one ok) y (by omega))) (halt v ok x (.inl none))

theorem dividing (ok : Basis t U s Γ) (law : Clauses t U s Γ .count f g e u R yes no P Q) :
    IterationPermission.Function t U s Γ f Nat.div := compute ok law

theorem remainder (ok : Basis t U s Γ) (law : Clauses t U s Γ .rest f g e u R yes no P Q) :
    IterationPermission.Function t U s Γ f Nat.mod := compute ok law

end Mettapedia.Languages.Lean.Spec.Revision.RepeatedSubtraction
