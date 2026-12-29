module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConditionalRounds
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArithmeticTyping
import all Init.Data.Nat.Bitwise.Basic

/-!
# Bitwise computation at typed applications

Read the four cells of the given table and the two equations
of its selector. Replacing the actual operands in a typed cell
suffices to combine two computed bits. The equality test used to
initialize the bound may differ from the one used to read a digit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Revision.LiteralFunctions (apply₂ Basis one two twice)
open Revision.Counting (tally spelling formed)
open Revision.CountingProofs (guard)
open Revision.BinaryDigits (encode choose digits last doubled)
open NatLitArith (litE natE zeroE succE)
open NumericEquations (Comparison Evaluation)
open CommonCalls (Operations)
open TypeGeneration (Identifies)
open _root_.Lean (DefinitionSafety Name)

namespace ConditionalRounds

structure Table (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (R yes no op c : Expr) (a b d : Bool) : Prop where
  support : Operations t U s Γ R op c ∨ Identifies t U s Γ natE
  ff : Revision.Derives t U s Γ (apply₂ op no no) no R
  ft : Revision.Derives t U s Γ (apply₂ op no yes) (encode yes no a) R
  tf : Revision.Derives t U s Γ (apply₂ op yes no) (encode yes no b) R
  tt : Revision.Derives t U s Γ (apply₂ op yes yes) (encode yes no d) R
  first : ∀ {x y}, Revision.Derives t U s Γ x x natE → Revision.Derives t U s Γ y y natE →
    Revision.Derives t U s Γ (choose c yes x y) x natE
  second : ∀ {x y}, Revision.Derives t U s Γ x x natE → Revision.Derives t U s Γ y y natE →
    Revision.Derives t U s Γ (choose c no x y) y natE

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {f e g x y v q Q R yes no r op c l u : Expr} {W E H : Expr → Expr}
    {i j : Nat} {a b d m n : Bool}

theorem Table.cell (bits : Table t U s Γ R yes no op c a b d) (m n : Bool) :
    Revision.Derives t U s Γ (apply₂ op (encode yes no m) (encode yes no n))
      (encode yes no (digits a b d m n)) R := by
  cases m <;> cases n
  · exact bits.ff
  · exact bits.ft
  · exact bits.tf
  · exact bits.tt

theorem Table.combine (ok : Basis t U s Γ) (bits : Table t U s Γ R yes no op c a b d)
    (calls : Operations t U s Γ R op c)
    (left : Revision.Derives t U s Γ x (encode yes no m) R)
    (right : Revision.Derives t U s Γ y (encode yes no n) R) :
    Revision.Derives t U s Γ (apply₂ op x y) (encode yes no (digits a b d m n)) R :=
  calls.operator.change ok.closed (.next left (.next right .nil)) (bits.cell m n)

theorem Table.select (ok : Basis t U s Γ) (bits : Table t U s Γ R yes no op c a b d)
    (calls : Operations t U s Γ R op c)
    (which : Revision.Derives t U s Γ v (encode yes no m) R)
    (left : Revision.Derives t U s Γ x (litE i) natE)
    (right : Revision.Derives t U s Γ y (litE j) natE) :
    Revision.Derives t U s Γ (choose c v x y) (litE (if m then i else j)) natE := by
  refine calls.selector.change ok.closed
    (.next which (.next (left.trans left.symm) (.next (right.trans right.symm) .nil))) ?_
  cases m
  · exact (bits.second (left.trans left.symm) (right.trans right.symm)).trans right
  · exact (bits.first (left.trans left.symm) (right.trans right.symm)).trans left

structure Split (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (R yes no e l r : Expr) (E H : Expr → Expr) : Prop where
  equal : Comparison t U s Γ e R yes no no
  quotient : Evaluation t U s Γ l Nat.div
  remainder : Evaluation t U s Γ r Nat.mod
  low : ∀ {x}, Revision.Derives t U s Γ x x natE →
    Revision.Derives t U s Γ (E x) (apply₂ e (apply₂ r (succE x) (twice zeroE)) (succE zeroE)) R
  high : ∀ {x}, Revision.Derives t U s Γ x x natE →
    Revision.Derives t U s Γ (H x) (apply₂ l (succE x) (twice zeroE)) natE

theorem split (ok : Basis t U s Γ) (law : Split t U s Γ R yes no e l r E H) (i : Nat) :
    Revision.Derives t U s Γ (E (tally i)) (encode yes no (last (i+1))) R ∧
    Revision.Derives t U s Γ (H (tally i)) (litE ((i+1)/2)) natE := by
  have x := formed ok i
  have digit := law.remainder.call_at (spelling ok (i+1)) (two ok)
  have reduced := NumericEquations.decision (q := .equal) ok law.equal ((i+1)%2) 1
  simp only [RelationReading.Relation.ask,Nat.beq_eq] at reduced
  refine ⟨(law.low x).trans (law.equal.replace digit (one ok) ?_),
    (law.high x).trans (law.quotient.call_at (spelling ok (i+1)) (two ok))⟩
  simp only [encode,last,decide_eq_true_eq]
  exact reduced

structure Halves (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (g Q op c yes no u : Expr) (E H : Expr → Expr) : Prop where
  addition : Evaluation t U s Γ u Nat.add
  left : ∀ {y n q}, Revision.Derives t U s Γ y y natE → Revision.Derives t U s Γ n n natE →
    Revision.Derives t U s Γ q q (guard Q (succE n) zeroE) →
    Revision.Derives t U s Γ (call g (succE n) zeroE y q) (choose c (apply₂ op no yes) y zeroE) natE
  right : ∀ {x n q}, Revision.Derives t U s Γ x x natE → Revision.Derives t U s Γ n n natE →
    Revision.Derives t U s Γ q q (guard Q (succE n) (succE x)) →
    Revision.Derives t U s Γ (call g (succE n) (succE x) zeroE q)
      (choose c (apply₂ op yes no) (succE x) zeroE) natE
  both : ∀ {x n q y}, Revision.Derives t U s Γ x x natE → Revision.Derives t U s Γ n n natE →
    Revision.Derives t U s Γ q q (guard Q (succE n) (succE x)) → Revision.Derives t U s Γ y y natE →
    ∃ p a, Revision.Derives t U s Γ p p (guard Q n (H x)) ∧
      Revision.Derives t U s Γ a (call g n (H x) (H y) p) natE ∧
      Revision.Derives t U s Γ (call g (succE n) (succE x) (succE y) q)
        (choose c (apply₂ op (E x) (E y)) (succE (doubled u a)) (doubled u a)) natE

theorem bitwise {e₀ R₀ yes₀ no₀ : Expr} (ok : Basis t U s Γ)
    (entry : Entry t U s Γ f g Q e₀ R₀ yes₀ no₀ W)
    (bits : Table t U s Γ R yes no op c a b d) (parts : Split t U s Γ R yes no e l r E H)
    (law : Halves t U s Γ g Q op c yes no u E H) :
    Evaluation t U s Γ f (Nat.bitwise (digits a b d)) := by
  rcases bits.support with calls | equal
  case inr =>
    refine ⟨entry.replace,?_⟩
    intro i j
    obtain ⟨_,_,start⟩ := entry.start (ok.numeral i) (ok.numeral j)
    exact equal (start.trans start.symm) (ok.numeral _)
  apply started ok entry
  intro k done i j q small proof
  have zero := spelling ok 0
  cases i with
  | zero =>
    unfold Nat.bitwise
    rw [ite_eq_left rfl]
    exact (law.left (formed ok j) (formed ok k) proof).trans
      (bits.select ok calls bits.ft (spelling ok j) zero)
  | succ i =>
    have old := formed ok i
    have budget := formed ok k
    unfold Nat.bitwise
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    cases j with
    | zero =>
      rw [ite_eq_left rfl]
      exact (law.right old budget proof).trans (bits.select ok calls bits.tf (spelling ok (i+1)) zero)
    | succ j =>
      rw [ite_eq_right (Nat.succ_ne_zero j)]
      obtain ⟨_,_,guarded,value,step⟩ := law.both old budget proof (formed ok j)
      obtain ⟨lowX,highX⟩ := split ok parts i
      obtain ⟨lowY,highY⟩ := split ok parts j
      have decreased : (i+1)/2 < k := by omega
      have result := value.trans (resume ok entry done highX highY decreased guarded)
      have double := law.addition.call_at result result
      exact step.trans (bits.select ok calls (bits.combine ok calls lowX lowY) (Revision.Counting.succ ok double) double)

end ConditionalRounds
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
