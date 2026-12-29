module

public import Mettapedia.Languages.Lean.Spec.Versions.BoundedRounds
import all Init.Data.Nat.Bitwise.Basic

/-!
# Computing a binary digit in a local context

A function and a selector are compared at their actual types. The values used for false and true need not be global names. The least significant digit and the rest of each number are both obtained by typed conversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.BinaryDigits

open NatLitArith (litE natE zeroE succE)
open LiteralFunctions
open Counting (spelling tally formed)
open CountingProofs (Entry move run guard begin_call)
open BoundedRounds (Solves resume started)
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y x' y' R yes no f g q Q r u e d op c : Expr} {i j k : Nat}
    {H E W : Expr → Expr} {b b' : Bool} {table : Bool → Bool → Bool}

def encode (yes no : Expr) (b : Bool) := if b then yes else no

def combine (R : Expr) := Expr.forallE R (.forallE R.lift R.lift.lift)
def branching (R : Expr) := Expr.forallE R (.forallE natE (.forallE natE natE))

def choose (c v x y : Expr) := Expr.app (apply₂ c v x) y

/-- The false/false case is fixed. Each other output can be
specified independently. A truth value can itself be an open term. -/
structure TruthTable (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (R yes no op c : Expr) (table : Bool → Bool → Bool) : Prop where
  operator : Derives t U s Γ op op (combine R)
  selector : Derives t U s Γ c c (branching R)
  off : table false false = false
  ff : Derives t U s Γ (apply₂ op no no) no R
  ft : Derives t U s Γ (apply₂ op no yes) (encode yes no (table false true)) R
  tf : Derives t U s Γ (apply₂ op yes no) (encode yes no (table true false)) R
  tt : Derives t U s Γ (apply₂ op yes yes) (encode yes no (table true true)) R
  first : ∀ {x y}, Derives t U s Γ x x natE → Derives t U s Γ y y natE →
    Derives t U s Γ (choose c yes x y) x natE
  second : ∀ {x y}, Derives t U s Γ x x natE → Derives t U s Γ y y natE →
    Derives t U s Γ (choose c no x y) y natE

theorem cell (ok : TruthTable t U s Γ R yes no op c table) (b b' : Bool) :
    Derives t U s Γ (apply₂ op (encode yes no b) (encode yes no b'))
      (encode yes no (table b b')) R := by
  cases b <;> cases b'
  · rw [ok.off]; exact ok.ff
  · exact ok.ft
  · exact ok.tf
  · exact ok.tt

theorem lift_twice (R x : Expr) : R.lift.lift.inst x 1 = R.lift := by
  unfold Expr.lift
  rw [Expr.liftN_liftN_merge R 1 1 0 0 (by decide) (by decide)]
  exact Expr.inst_liftN_gap R x 1 0 1 (by decide) (by decide)

theorem combine_values (ok : TruthTable t U s Γ R yes no op c table)
    (left : Derives t U s Γ x (encode yes no b) R)
    (right : Derives t U s Γ y (encode yes no b') R) :
    Derives t U s Γ (apply₂ op x y) (encode yes no (table b b')) R := by
  have one := ok.operator.appDF left
  change Derives _ _ _ _ _ _ (.forallE (R.lift.inst x) (R.lift.lift.inst x 1)) at one
  rw [Expr.inst_lift_self,lift_twice] at one
  have two := one.appDF right
  rw [Expr.inst_lift_self] at two
  exact .trans two (cell ok b b')

theorem select (ok : TruthTable t U s Γ R yes no op c table) {v : Expr}
    (which : Derives t U s Γ v (encode yes no b) R)
    (left : Derives t U s Γ x (litE i) natE) (right : Derives t U s Γ y (litE j) natE) :
    Derives t U s Γ (choose c v x y) (litE (if b then i else j)) natE := by
  have typed := ((ok.selector.appDF which).appDF (left.trans left.symm)).appDF (right.trans right.symm)
  cases b
  · exact .trans typed (.trans (ok.second (left.trans left.symm) (right.trans right.symm)) right)
  · exact .trans typed (.trans (ok.first (left.trans left.symm) (right.trans right.symm)) left)

/-- The computations of the last digit and the rest of the
number are justified separately, at the same successor. -/
structure Split (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (R yes no e d r : Expr) (E H : Expr → Expr) : Prop where
  equal : Cases t U s Γ e R yes no no
  quotient : IterationPermission.Function t U s Γ d Nat.div
  remainder : IterationPermission.Function t U s Γ r Nat.mod
  low : ∀ {x}, Derives t U s Γ x x natE →
    Derives t U s Γ (E x) (apply₂ e (apply₂ r (succE x) (twice zeroE)) (succE zeroE)) R
  high : ∀ {x}, Derives t U s Γ x x natE →
    Derives t U s Γ (H x) (apply₂ d (succE x) (twice zeroE)) natE

def last (m : Nat) : Bool := decide (m % 2 = 1)

theorem split (ok : Basis t U s Γ) (law : Split t U s Γ R yes no e d r E H) (i : Nat) :
    Derives t U s Γ (E (tally i)) (encode yes no (last (i+1))) R ∧
    Derives t U s Γ (H (tally i)) (litE ((i+1)/2)) natE := by
  have x := formed ok i
  have digit := IterationPermission.call_at law.remainder (spelling ok (i+1)) (two ok)
  have reduced := equality ok law.equal ((i+1)%2) 1
  simp only [Nat.beq_eq] at reduced
  refine ⟨.trans (law.low x) (.trans (case_congr law.equal.typed digit (one ok)) ?_),
    .trans (law.high x) (IterationPermission.call_at law.quotient (spelling ok (i+1)) (two ok))⟩
  simp only [encode,last,decide_eq_true_eq]
  exact reduced


def doubled (u r : Expr) := apply₂ u r r

/-- Only the recursive call changes the proof index. The local
result may be a let-bound expression equal to that call. -/
structure Halves (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (g Q op c yes no u : Expr) (E H : Expr → Expr) : Prop where
  addition : IterationPermission.Function t U s Γ u Nat.add
  left : ∀ {y n q}, Derives t U s Γ y y natE → Derives t U s Γ n n natE →
    Derives t U s Γ q q (guard Q (succE n) zeroE) →
    Derives t U s Γ (run g (succE n) zeroE y q) (choose c (apply₂ op no yes) y zeroE) natE
  right : ∀ {x n q}, Derives t U s Γ x x natE → Derives t U s Γ n n natE →
    Derives t U s Γ q q (guard Q (succE n) (succE x)) →
    Derives t U s Γ (run g (succE n) (succE x) zeroE q)
      (choose c (apply₂ op yes no) (succE x) zeroE) natE
  both : ∀ {x n q y}, Derives t U s Γ x x natE → Derives t U s Γ n n natE →
    Derives t U s Γ q q (guard Q (succE n) (succE x)) → Derives t U s Γ y y natE →
    ∃ p a, Derives t U s Γ p p (guard Q n (H x)) ∧ Derives t U s Γ a (run g n (H x) (H y) p) natE ∧
      Derives t U s Γ (run g (succE n) (succE x) (succE y) q)
        (choose c (apply₂ op (E x) (E y)) (succE (doubled u a)) (doubled u a)) natE

theorem bitwise (ok : Basis t U s Γ) (enter : Entry t U s Γ f g Q e R yes no W)
    (bits : TruthTable t U s Γ R yes no op c table) (parts : Split t U s Γ R yes no e d r E H)
    (law : Halves t U s Γ g Q op c yes no u E H) :
    IterationPermission.Function t U s Γ f (Nat.bitwise table) := by
  apply started ok enter
  intro k done i j q small proof
  have zero := spelling ok 0
  cases i with
  | zero =>
    unfold Nat.bitwise
    rw [ite_eq_left rfl]
    exact .trans (law.left (formed ok j) (formed ok k) proof)
      (select bits bits.ft (spelling ok j) zero)
  | succ i =>
    have old := formed ok i
    have budget := formed ok k
    unfold Nat.bitwise
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    cases j with
    | zero =>
      rw [ite_eq_left rfl]
      exact .trans (law.right old budget proof) (select bits bits.tf (spelling ok (i+1)) zero)
    | succ j =>
      rw [ite_eq_right (Nat.succ_ne_zero j)]
      obtain ⟨p,a,guarded,value,step⟩ := law.both old budget proof (formed ok j)
      obtain ⟨lowX,highX⟩ := split ok parts i
      obtain ⟨lowY,highY⟩ := split ok parts j
      have decreased : (i+1) / 2 < k := by omega
      have result := value.trans (resume ok enter done highX highY decreased guarded)
      have double := IterationPermission.call_at law.addition result result
      exact .trans step (select bits (combine_values bits lowX lowY) (Counting.succ ok double) double)

/-- The three free cells are read in the order (false,true),
(true,false), (true,true). -/
def digits (a b c : Bool) (x y : Bool) := if x then (if y then c else b) else y && a

theorem truth_table (ok : TruthTable t U s Γ R yes no op c table) :
    digits (table false true) (table true false) (table true true) = table := by
  funext x y
  cases x <;> cases y <;> simp [digits,ok.off]

theorem asymmetric : Nat.bitwise (digits true false true) 0 1 = 1 ∧
    Nat.bitwise (digits true false true) 1 0 = 0 := by
  constructor <;> unfold Nat.bitwise <;> rfl

end Mettapedia.Languages.Lean.Spec.Revision.BinaryDigits
