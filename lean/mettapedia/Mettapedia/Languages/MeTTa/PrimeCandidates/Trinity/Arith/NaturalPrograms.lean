module

public import Mettapedia.Languages.MeTTa.Relay.NaturalRecursion
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Products in either order and a two-register recurrence

These are applications of the natural recursion translation at written
clauses. The PeTTa and HE functions multiply on opposite sides. The
Fibonacci loop maintains two consecutive values and its entry point
chooses the first two. No arithmetic observation at a fixed input is
used to establish the equalities.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Arith.NaturalPrograms

open Mettapedia.Languages.MeTTa.Relay ScopedSearch NaturalRecursion Kind

def one : Expr := .zero (.lit 1)

def he : Expr :=
  .two .mul (.one (.user (.unary "fact")) (prior "n")) (.ref "n")

def petta : Expr :=
  .two .mul (.ref "n") (.one (.user (.unary "facF")) (prior "n"))

def unit : Code .unary := fun _ _ => 1
def append : Code .unary := fun ρ h => h () * ρ "n"
def prepend : Code .unary := fun ρ h => ρ "n" * h ()

theorem right : Reads "fact" "n" ["n"] true he append :=
  .mul .again (.field (by simp))

theorem left : Reads "facF" "n" ["n"] true petta prepend :=
  .mul (.field (by simp)) .again

theorem product_right :
    (fun n _ => Nat.factorial n) = iterate "n" .unary unit append := by
  apply determined
  · intro; rfl
  · intro i v
    simp [append,initial,Nat.factorial_succ,Nat.mul_comm]

theorem product_left :
    (fun n _ => Nat.factorial n) = iterate "n" .unary unit prepend := by
  apply determined
  · intro; rfl
  · intro i v
    simp [prepend,initial,Nat.factorial_succ]

variable (order : Order) (cut : Methods List)

theorem products (d n : Nat) (enough : n < d) :
    compute "fact" "n" .unary one he order cut d n () = [(Nat.factorial n : Int)] ∧
    compute "facF" "n" .unary one petta order cut d n () = [(Nat.factorial n : Int)] := by
  have start (f : String) : Reads f "n" ["n"] false one unit := .lit 1
  constructor
  · rw [adequate (by decide) (start _) right order cut d n () enough, ← product_right]
  · rw [adequate (by decide) (start _) left order cut d n () enough, ← product_left]

abbrev pair := Shape.pair "a" "b"

def advance : Expr :=
  .three (.user (.loop "fib-tr" num)) (prior "n") (.ref "b")
    (.two .add (.ref "a") (.ref "b"))

def first : Code pair := fun ρ _ => ρ "a"
def shift : Code pair := fun ρ h => h (ρ "b", ρ "a" + ρ "b")

theorem read_shift : Reads "fib-tr" "n" ["b","a","n"] true advance shift :=
  .move (.field (by simp)) (.add (.field (by simp)) (.field (by simp)))

theorem consecutive (n i : Nat) :
    iterate "n" pair first shift n (Nat.fib i, Nat.fib (i+1)) = Nat.fib (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change iterate "n" pair first shift n
      (Nat.fib (i+1), Nat.fib i + Nat.fib (i+1)) = _
    rw [← Nat.fib_add_two, ih (i+1), show i+1+n = i+n.succ by omega]

theorem loop (d n : Nat) (v : State pair) (enough : n < d) :
    compute "fib-tr" "n" pair (.ref "a") advance order cut d n v =
      [(iterate "n" pair first shift n v : Int)] :=
  adequate (by decide) (.field (by decide)) read_shift order cut d n v enough

def entry : Phrase.Row String [num] num :=
  Phrase.row (.var "n" .done)
    (.three (.user (.loop "fib-tr" num)) (.ref "n") (.zero (.lit 0)) (.zero (.lit 1)))

def fibonacci (d n : Nat) :=
  let helper := @Phrase.atDepth String _ (source "fib-tr" "n" pair (.ref "a") advance)
    order (@cut) d
  (Phrase.executeRows lists (@helper) order [entry] ((n : Int),.unit)).flatten

theorem from_entry (d n : Nat) (enough : n < d) :
    fibonacci order cut d n = [(Nat.fib n : Int)] := by
  have h := loop order cut d n (Nat.fib 0, Nat.fib 1) enough
  rw [consecutive n 0, Nat.zero_add] at h
  unfold fibonacci
  cases order <;> simp [compute, ask, invoke₃, pair, entry, Phrase.row,
    Phrase.executeRows, Order.arrange, Phrase.Row.enter, Phrase.Head.pattern, select,
    Phrase.Head.locals, Phrase.Locals.append, Phrase.run, Phrase.Locals.store,
    Phrase.update, lists, link] at h ⊢
  all_goals exact h

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Arith.NaturalPrograms
