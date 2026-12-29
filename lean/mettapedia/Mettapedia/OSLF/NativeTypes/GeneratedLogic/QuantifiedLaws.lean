module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Finite

/-!
# Quantified laws of a native type language

A law reads an ordered tuple of values. The newest binder occupies slot
zero and earlier choices remain available to both endpoints of a label.
A graded binder requires a specified number of distinct answers of its
own sort. Ordinary existential and universal quantifiers and dependent
guards are derived from it. A transition can cross sorts.

Closed native formulas are unary tests. In particular a quantified
variable can be asked a question involving a fixed point while another
variable is used to test the exact endpoint of a step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified

open Mettapedia.OSLF.MeTTaIL.Syntax

universe u v w

/-- The observations requested at a tuple. Eligibility specifies precisely
what a binder of each sort ranges over. -/
structure Reading (X : Type u) where
  eligible : TypeExpr → X → Prop
  test : Formula 0 → X → Prop
  step : X → StepLabel → X → Prop
  same : X → X → Prop

variable {X : Type u} {n : ℕ}

def native (S : NativeStructure X) : Reading X where
  eligible sort x := S.typed x sort
  test f x := S.sat Env.closed f x
  step := S.step
  same := S.same

/-- Slot indices are scoped by the number of enclosing quantifiers. -/
inductive Law : ℕ → Type where
  | test {n : ℕ} (i : Fin n) (f : Formula 0) : Law n
  | equal {n : ℕ} (i j : Fin n) : Law n
  | edge {n : ℕ} (i : Fin n) (l : StepLabel) (j : Fin n) : Law n
  | both {n : ℕ} (left right : Law n) : Law n
  | neg {n : ℕ} (q : Law n) : Law n
  | count {n : ℕ} (k : ℕ) (sort : TypeExpr) (body : Law (n+1)) : Law n

abbrev Tuple (X : Type u) (n : ℕ) := Fin n → X

def extend (a : Tuple X n) (x : X) : Tuple X (n+1) := Fin.cons x a

@[simp] theorem extend_zero (a : Tuple X n) (x : X) : extend a x 0 = x := rfl
@[simp] theorem extend_succ (a : Tuple X n) (x : X) (i : Fin n) : extend a x i.succ = a i :=
  Fin.cons_succ ..

abbrev empty : Tuple X 0 := Fin.elim0

namespace Reading

variable (R : Reading X)

def many : ℕ → (X → Prop) → Prop
  | 0,_ => True
  | k+1,p => ∃ x, p x ∧ many k (fun y => p y ∧ ¬ R.same x y)

/-- The graded binder uses the very same distinctness test as graded
native modalities. In particular duplicates need not have been removed
when the sort was enumerated. -/
theorem native_many (S : NativeStructure X) (k : ℕ) (p : X → Prop) :
    (native S).many k p ↔ S.AtLeast k p := by
  induction k generalizing p with
  | zero => exact iff_of_true True.intro (NativeStructure.atLeast_zero _)
  | succ k ih =>
    rw [many,NativeStructure.atLeast_succ]
    exact exists_congr fun _ => and_congr_right fun _ => ih _

def holds : {n : ℕ} → Law n → Tuple X n → Prop
  | _,.test i f,a => R.test f (a i)
  | _,.equal i j,a => R.same (a i) (a j)
  | _,.edge i l j,a => R.step (a i) l (a j)
  | _,.both f g,a => holds f a ∧ holds g a
  | _,.neg f,a => ¬ holds f a
  | _,.count k t f,a => R.many k fun x => R.eligible t x ∧ holds f (extend a x)

abbrev valid (q : Law 0) := R.holds q empty

end Reading

namespace Law

def implies (p q : Law n) := (p.both q.neg).neg
def someOf (t : TypeExpr) (p : Law (n+1)) : Law n := .count 1 t p
def allOf (t : TypeExpr) (p : Law (n+1)) : Law n := (someOf t p.neg).neg

/-- The guard of the new value may mention every earlier slot. -/
def someWithin (t : TypeExpr) (guard body : Law (n+1)) := someOf t (guard.both body)
def allWithin (t : TypeExpr) (guard body : Law (n+1)) := allOf t (guard.implies body)

def unique (t : TypeExpr) (p : Law (n+1)) : Law n :=
  (someOf t p).both (.neg (.count 2 t p))

end Law

namespace Reading

variable {R : Reading X} {a : Tuple X n} {p q : Law n} {t : TypeExpr} {b g : Law (n+1)}

@[simp] theorem holds_implies : R.holds (p.implies q) a ↔ (R.holds p a → R.holds q a) := by
  simp [Law.implies,holds]

@[simp] theorem holds_some : R.holds (Law.someOf t b) a ↔
    ∃ x, R.eligible t x ∧ R.holds b (extend a x) := by
  simp [Law.someOf,holds,many]

@[simp] theorem holds_all : R.holds (Law.allOf t b) a ↔
    ∀ x, R.eligible t x → R.holds b (extend a x) := by
  rw [Law.allOf,holds,holds_some]
  simp [holds]

@[simp] theorem holds_someWithin : R.holds (Law.someWithin t g b) a ↔
    ∃ x, R.eligible t x ∧ R.holds g (extend a x) ∧ R.holds b (extend a x) := by
  rw [Law.someWithin,holds_some]
  rfl

@[simp] theorem holds_allWithin : R.holds (Law.allWithin t g b) a ↔
    ∀ x, R.eligible t x → R.holds g (extend a x) → R.holds b (extend a x) := by
  simp [Law.allWithin]

theorem holds_unique : R.holds (Law.unique t b) a ↔
    (∃ x, R.eligible t x ∧ R.holds b (extend a x)) ∧
    ∀ x, R.eligible t x → R.holds b (extend a x) →
      ∀ y, R.eligible t y → R.holds b (extend a y) → R.same x y := by
  rw [Law.unique,holds,holds_some,holds,holds]
  simp [many]

end Reading

/-- The sealed finite-model reading. Only the listed model is claimed
here, with its own atomic and transition relations. -/
def check (F : FiniteStructure X) : {n : ℕ} → Law n → Tuple X n → Bool
  | _,.test i f,a => F.check f (a i)
  | _,.equal i j,a => F.same (a i) (a j)
  | _,.edge i l j,a => F.step (a i) l (a j)
  | _,.both f g,a => check F f a && check F g a
  | _,.neg f,a => !check F f a
  | _,.count k t f,a => F.atLeastCheck k fun x => F.typed x t && check F f (extend a x)

theorem check_iff (F : FiniteStructure X) (q : Law n) (a : Tuple X n) :
    check F q a = true ↔ (native F.native).holds q a := by
  induction q with
  | test i f => exact F.check_iff f (a i)
  | equal | edge => rfl
  | both f g ih jh => rw [check,Reading.holds,Bool.and_eq_true,ih,jh]
  | neg f ih =>
    rw [check,Reading.holds,← ih]
    simp
  | count k t f ih =>
    rw [check,Reading.holds,Reading.native_many,F.atLeastCheck_iff]
    exact NativeStructure.AtLeast.congr fun x => by
      rw [Bool.and_eq_true,ih]
      rfl

/-- Pull a law back to another ordered tuple. Under a quantifier, the
newest slot remains the newest one while every old slot is reindexed. -/
def lift {m : ℕ} (u : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cons 0 (fun i => (u i).succ)

def Law.rename : {n m : ℕ} → (Fin n → Fin m) → Law n → Law m
  | _,_,u,.test i f => .test (u i) f
  | _,_,u,.equal i j => .equal (u i) (u j)
  | _,_,u,.edge i l j => .edge (u i) l (u j)
  | _,_,u,.both f g => .both (rename u f) (rename u g)
  | _,_,u,.neg f => .neg (rename u f)
  | _,_,u,.count k t f => .count k t (rename (lift u) f)

theorem extend_comp {m : ℕ} (u : Fin n → Fin m) (a : Tuple X m) (x : X) :
    extend a x ∘ lift u = extend (a ∘ u) x := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [lift]

theorem holds_rename (R : Reading X) (q : Law n) {m : ℕ} (u : Fin n → Fin m) (a : Tuple X m) :
    R.holds (q.rename u) a ↔ R.holds q (a ∘ u) := by
  induction q generalizing m with
  | test | equal | edge => rfl
  | both f g ih jh => simp only [Law.rename,Reading.holds,ih,jh]
  | neg f ih => simp only [Law.rename,Reading.holds,ih]
  | count k t f ih =>
    rw [Law.rename,Reading.holds,Reading.holds]
    have same : (fun x => R.eligible t x ∧ R.holds (f.rename (lift u)) (extend a x)) =
        (fun x => R.eligible t x ∧ R.holds f (extend (a ∘ u) x)) := by
      funext x
      exact propext (and_congr_right fun _ => by rw [ih,extend_comp])
    rw [same]

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Quantified
