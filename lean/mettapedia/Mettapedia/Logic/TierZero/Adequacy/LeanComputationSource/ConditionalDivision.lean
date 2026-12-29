module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConditionalNumbers

/-!
# Repeated subtraction with typed guards

The two witnesses for a positive divisor and for the current bound
can have dependent types. A recursive step supplies the witness for
the next dividend. The decreasing mathematical bound justifies
induction independently of those proof arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.LiteralFunctions
open Revision.Counting (tally spelling formed)
open Revision.RepeatedSubtraction (View halt advance)
open NatLitArith (litE natE zeroE succE)
open NumericArguments (Binary)
open NumericEquations (Comparison Evaluation)
open _root_.Lean (DefinitionSafety)

namespace ConditionalNumbers

structure Repetition (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (v : View) (f g e u R yes no : Expr)
    (P : Expr → Expr) (Q : Expr → Expr → Expr → Expr) : Prop where
  replace : Binary t U s Γ f natE
  check : Comparison t U s Γ e R yes yes no
  difference : Evaluation t U s Γ u Nat.sub
  outside : ∀ {y x}, Revision.Derives t U s Γ y y natE → Revision.Derives t U s Γ x x natE →
    Revision.Derives t U s Γ (apply₂ e (succE zeroE) y) no R →
    Revision.Derives t U s Γ (apply₂ f x y) (v.stop x) natE
  enter : ∀ {y x}, Revision.Derives t U s Γ y y natE → Revision.Derives t U s Γ x x natE →
    Revision.Derives t U s Γ (apply₂ e (succE zeroE) y) yes R →
    ∃ p q, Revision.Derives t U s Γ p p (P y) ∧ Revision.Derives t U s Γ q q (Q y (succE x) x) ∧
      Revision.Derives t U s Γ (apply₂ f x y) (Revision.RepeatedSubtraction.run g y p (succE x) x q) natE
  finish : ∀ {y x p n q}, Revision.Derives t U s Γ y y natE → Revision.Derives t U s Γ x x natE →
    Revision.Derives t U s Γ p p (P y) → Revision.Derives t U s Γ n n natE →
    Revision.Derives t U s Γ q q (Q y (succE n) x) → Revision.Derives t U s Γ (apply₂ e y x) no R →
    Revision.Derives t U s Γ (Revision.RepeatedSubtraction.run g y p (succE n) x q) (v.stop x) natE
  again : ∀ {y x p n q}, Revision.Derives t U s Γ y y natE → Revision.Derives t U s Γ x x natE →
    Revision.Derives t U s Γ p p (P y) → Revision.Derives t U s Γ n n natE →
    Revision.Derives t U s Γ q q (Q y (succE n) x) → Revision.Derives t U s Γ (apply₂ e y x) yes R →
    ∃ q', Revision.Derives t U s Γ q' q' (Q y n (apply₂ u x y)) ∧
      Revision.Derives t U s Γ (Revision.RepeatedSubtraction.run g y p (succE n) x q)
        (v.next (Revision.RepeatedSubtraction.run g y p n (apply₂ u x y) q')) natE

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {m n : Nat}
    {f e g u x y p q R yes no : Expr} {v : View}
    {P : Expr → Expr} {Q : Expr → Expr → Expr → Expr}

theorem loop (ok : Basis t U s Γ) (law : Repetition t U s Γ v f g e u R yes no P Q)
    (right : Revision.Derives t U s Γ y (litE n) natE) (positive : 0 < n)
    (arg : Revision.Derives t U s Γ p p (P y)) (k : Nat)
    (left : Revision.Derives t U s Γ x (litE m) natE) (lt : m < k)
    (bound : Revision.Derives t U s Γ q q (Q y (tally k) x)) :
    Revision.Derives t U s Γ (Revision.RepeatedSubtraction.run g y p (tally k) x q) (litE (v.measure m n)) natE := by
  induction k generalizing m x q with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ k ih =>
    have ty := right.trans right.symm
    have tx := left.trans left.symm
    by_cases small : n ≤ m
    · obtain ⟨_,proof,step⟩ := law.again ty tx arg (formed ok k) bound (le ok law.check right left small)
      have next := law.difference.call_at left right
      exact step.trans (advance v ok positive small (ih next (by omega) proof))
    · have large := Nat.lt_of_not_ge small
      exact (law.finish ty tx arg (formed ok k) bound (gt ok law.check right left large)).trans
        (halt v ok left (.inr large))

theorem reduction (ok : Basis t U s Γ) (law : Repetition t U s Γ v f g e u R yes no P Q) :
    Evaluation t U s Γ f v.measure := by
  apply counted ok law.replace
  intro m n
  by_cases positive : 0 < n
  · obtain ⟨_,_,arg,bound,step⟩ := law.enter (formed ok n) (formed ok m)
      (le ok law.check (one ok) (spelling ok n) positive)
    exact step.trans (loop ok law (spelling ok n) positive arg (m+1) (spelling ok m)
      (Nat.lt_succ_self m) bound)
  · exact (law.outside (formed ok n) (formed ok m)
      (gt ok law.check (one ok) (spelling ok n) (by omega))).trans
      (halt v ok (spelling ok m) (.inl (Nat.eq_zero_of_not_pos positive)))

end ConditionalNumbers
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
