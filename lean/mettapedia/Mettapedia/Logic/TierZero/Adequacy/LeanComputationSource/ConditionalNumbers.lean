module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericEquations

/-!
# Arithmetic using a conditional equation

A decision has two uses. It determines which equation can be used
at the current arguments, and it supplies the typed proof of that
equation's hypothesis. This works with the equations of the comparison
itself and requires no fixed global name for the test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.LiteralFunctions
open Revision.Counting (tally spelling formed)
open NatLitArith (litE natE zeroE succE)
open NumericArguments (Unary Binary)
open NumericEquations (Comparison Evaluation)
open _root_.Lean (DefinitionSafety)

namespace ConditionalNumbers

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {m n : Nat}
    {f e g u x y z R yes no : Expr} {r : Nat → Nat → Nat}

theorem order (ok : Basis t U s Γ) (law : Comparison t U s Γ e R yes yes no)
    (left : Revision.Derives t U s Γ x (litE m) natE)
    (right : Revision.Derives t U s Γ y (litE n) natE) :
    Revision.Derives t U s Γ (apply₂ e x y) (if m ≤ n then yes else no) R := by
  have cmp := NumericEquations.decision (q := .atMost) ok law m n
  simp only [RelationReading.Relation.ask,Nat.ble_eq] at cmp
  exact law.replace left right cmp

theorem le (ok : Basis t U s Γ) (law : Comparison t U s Γ e R yes yes no)
    (left : Revision.Derives t U s Γ x (litE m) natE)
    (right : Revision.Derives t U s Γ y (litE n) natE) (small : m ≤ n) :
    Revision.Derives t U s Γ (apply₂ e x y) yes R := by
  simpa only [ite_eq_left small] using order ok law left right

theorem gt (ok : Basis t U s Γ) (law : Comparison t U s Γ e R yes yes no)
    (left : Revision.Derives t U s Γ x (litE m) natE)
    (right : Revision.Derives t U s Γ y (litE n) natE) (large : n < m) :
    Revision.Derives t U s Γ (apply₂ e x y) no R := by
  simpa only [ite_eq_right (Nat.not_le_of_lt large)] using order ok law left right

theorem diagonal (ok : Basis t U s Γ) (law : Comparison t U s Γ e R yes no no)
    (left : Revision.Derives t U s Γ x (litE m) natE) :
    Revision.Derives t U s Γ (apply₂ e x x) yes R := by
  have cmp := NumericEquations.decision (q := .equal) ok law m m
  rw [RelationReading.Relation.ask,Nat.beq_refl,ite_eq_left rfl] at cmp
  exact law.replace left left cmp

theorem counted (ok : Basis t U s Γ) (change : Binary t U s Γ f natE)
    (values : ∀ m n, Revision.Derives t U s Γ (apply₂ f (tally m) (tally n)) (litE (r m n)) natE) :
    Evaluation t U s Γ f r :=
  ⟨change,fun m n => change (spelling ok m).symm (spelling ok n).symm (values m n)⟩

structure Shortcut (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f g e R yes no : Expr) : Prop where
  replace : Binary t U s Γ f natE
  check : Comparison t U s Γ e R yes yes no
  general : Evaluation t U s Γ g Nat.mod
  zero : ∀ {y}, Revision.Derives t U s Γ y y natE → Revision.Derives t U s Γ (apply₂ f zeroE y) zeroE natE
  small : ∀ {y x}, Revision.Derives t U s Γ y y natE → Revision.Derives t U s Γ x x natE →
    Revision.Derives t U s Γ (apply₂ e y (succE x)) no R →
    Revision.Derives t U s Γ (apply₂ f (succE x) y) (succE x) natE
  more : ∀ {y x}, Revision.Derives t U s Γ y y natE → Revision.Derives t U s Γ x x natE →
    Revision.Derives t U s Γ (apply₂ e y (succE x)) yes R →
    Revision.Derives t U s Γ (apply₂ f (succE x) y) (apply₂ g (succE x) y) natE

theorem remainder (ok : Basis t U s Γ) (law : Shortcut t U s Γ f g e R yes no) :
    Evaluation t U s Γ f Nat.mod := by
  apply counted ok law.replace
  intro m n
  cases m with
  | zero =>
    change Revision.Derives _ _ _ _ _ (litE (0 % n)) _
    rw [Nat.zero_mod]
    exact (law.zero (formed ok n)).trans (spelling ok 0)
  | succ m =>
    have left := spelling ok (m+1)
    have right := spelling ok n
    by_cases small : n ≤ m+1
    · exact (law.more (formed ok n) (formed ok m) (le ok law.check right left small)).trans
        (law.general.call_at left right)
    · have large := Nat.lt_of_not_ge small
      change Revision.Derives _ _ _ _ _ (litE ((m+1) % n)) _
      rw [Nat.mod_eq_of_lt large]
      exact (law.small (formed ok n) (formed ok m) (gt ok law.check right left large)).trans left

structure Halvings (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f g e u R yes no : Expr) : Prop where
  replace : Unary t U s Γ f natE
  check : Comparison t U s Γ e R yes yes no
  quotient : Evaluation t U s Γ u Nat.div
  start : ∀ {x}, Revision.Derives t U s Γ x x natE →
    Revision.Derives t U s Γ (.app f x) (apply₂ g x x) natE
  zero : ∀ {x}, Revision.Derives t U s Γ x x natE →
    Revision.Derives t U s Γ (apply₂ g zeroE x) zeroE natE
  stop : ∀ {x n}, Revision.Derives t U s Γ x x natE → Revision.Derives t U s Γ n n natE →
    Revision.Derives t U s Γ (apply₂ e (twice zeroE) x) no R →
    Revision.Derives t U s Γ (apply₂ g (succE n) x) zeroE natE
  step : ∀ {x n}, Revision.Derives t U s Γ x x natE → Revision.Derives t U s Γ n n natE →
    Revision.Derives t U s Γ (apply₂ e (twice zeroE) x) yes R →
    Revision.Derives t U s Γ (apply₂ g (succE n) x) (succE (apply₂ g n (apply₂ u x (twice zeroE)))) natE

theorem Halvings.of_typed (h : Revision.ShortDivision.Halvings t U s Γ f g e u R yes no) :
    Halvings t U s Γ f g e u R yes no :=
  ⟨.of_type h.signature,⟨.of_type h.order.typed,h.order.base,h.order.right,h.order.left,h.order.both⟩,
    .of_function h.quotient,h.start,h.zero,h.stop,h.step⟩

theorem logarithm_loop (ok : Basis t U s Γ) (law : Halvings t U s Γ f g e u R yes no)
    (k : Nat) (arg : Revision.Derives t U s Γ x (litE m) natE) (enough : m ≤ k) :
    Revision.Derives t U s Γ (apply₂ g (tally k) x) (litE m.log2) natE := by
  induction k generalizing m x with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero enough
    exact (law.zero (arg.trans arg.symm)).trans (ok.constructor 0).symm
  | succ k ih =>
    have typed := arg.trans arg.symm
    rw [Nat.log2_def m]
    by_cases again : 2 ≤ m
    · rw [ite_eq_left again]
      have smaller : m / 2 ≤ k := by omega
      exact (law.step typed (formed ok k) (le ok law.check (two ok) arg again)).trans
        (Revision.Counting.succ ok (ih (law.quotient.call_at arg (two ok)) smaller))
    · rw [ite_eq_right again]
      exact (law.stop typed (formed ok k)
        (gt ok law.check (two ok) arg (Nat.lt_of_not_ge again))).trans (ok.constructor 0).symm

theorem logarithm (ok : Basis t U s Γ) (law : Halvings t U s Γ f g e u R yes no)
    (arg : Revision.Derives t U s Γ x (litE m) natE) :
    Revision.Derives t U s Γ (.app f x) (litE m.log2) natE :=
  law.replace (arg.trans (spelling ok m).symm)
    ((law.start (formed ok m)).trans (logarithm_loop ok law m (spelling ok m) (Nat.le_refl _)))

end ConditionalNumbers
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
