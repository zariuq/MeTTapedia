module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CheckedProjectionVisit

/-! # What a sequential storage batch acknowledges
Success means that each input was accepted. Refusal identifies a completed
prefix and stops before the suffix. It need not restore previous inputs
or even leave the private physical representation readable. Grouping a
sequence for transport must not weaken that requirement. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AcknowledgedBatchReplay
open CheckedProjectionVisit ProjectionMoveCost
open NativeProviderContracts.ProjectionMove (Projection)
variable {S E A : Type}

/-- Retaining the failed physical state here describes what happened; it
does not authorize a query against that state. -/
inductive Receipt (S E : Type) where
  | success (state : S)
  | refusal (state : S) (input : E)
  deriving DecidableEq, Repr

structure Log (S E : Type) where
  confirmed : List E
  receipt : Receipt S E
  deriving DecidableEq, Repr

def sequential (write : S → E → Bool × S) : List E → S → Log S E
  | [],s => ⟨[],.success s⟩
  | e::es,s => let (ok,t) := write s e
                if ok then let r := sequential write es t; ⟨e::r.confirmed,r.receipt⟩
                else ⟨[],.refusal t e⟩

def thenDo (a : Log S E) (rest : S → Log S E) : Log S E :=
  match a.receipt with
  | .refusal .. => a
  | .success s => let b := rest s; ⟨a.confirmed++b.confirmed,b.receipt⟩

theorem append_exact (write : S → E → Bool × S) (xs ys : List E) (s : S) :
    sequential write (xs++ys) s = thenDo (sequential write xs s) (sequential write ys) := by
  induction xs generalizing s with
  | nil => simp [sequential,thenDo]
  | cons x xs ih =>
    cases h : write s x with
    | mk b t =>
      cases b
      · simp [sequential,h,thenDo]
      · simp only [List.cons_append,sequential,h,ite_true,ih]
        cases l : sequential write xs t with
        | mk pre res => cases res <;> simp [thenDo]

def grouped (write : S → E → Bool × S) : List (List E) → S → Log S E
  | [],s => ⟨[],.success s⟩
  | xs::xss,s => thenDo (sequential write xs s) (grouped write xss)

theorem groups_exact (write : S → E → Bool × S) (xss : List (List E)) (s : S) :
    grouped write xss s = sequential write xss.flatten s := by
  induction xss generalizing s with
  | nil => rfl
  | cons xs xss ih => simp only [grouped,List.flatten_cons,append_exact]; rw [funext ih]

/-- The suffix after the first refusal is not consulted. This also covers
a failure after a callback changed the physical state. -/
theorem first_refusal (write : S → E → Bool × S) (xs ys : List E) (e : E) (s t damaged : S)
    (accepted : sequential write xs s = ⟨xs,.success t⟩) (no : write t e = (false,damaged)) :
    sequential write (xs++e::ys) s = ⟨xs,.refusal damaged e⟩ := by
  simp [append_exact,accepted,thenDo,sequential,no]

theorem success_exact (write : S → E → Bool × S) (xs : List E) (s t : S)
    (ok : (sequential write xs s).receipt = .success t) : (sequential write xs s).confirmed = xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases h : write s e with
    | mk b u =>
      cases b <;> simp [sequential,h] at ok ⊢
      exact ih u ok

variable [DecidableEq A]

/-- A success from an honest sequence witnesses the abstract bag change,
regardless of physical order. This does not claim that a false result is
transactional. -/
theorem checked_through (occurrences : S → List A) (write : S → Op A → Bool × S)
    (honest : ∀ s e, (write s e).1 = true →
      step (occurrences s : Multiset A) e = some (occurrences (write s e).2 : Multiset A))
    (s : S) (ops : List (Op A)) (end_ : S) (yes : (sequential write ops s).receipt = .success end_) :
    ProjectionMoveCost.run (occurrences s : Multiset A) ops = some (occurrences end_ : Multiset A) := by
  induction ops generalizing s with
  | nil => cases yes; rfl
  | cons e es ih =>
    cases h : write s e with
    | mk b t =>
      cases b <;> simp [sequential,h] at yes
      have committed := honest s e (by simp [h])
      rw [h] at committed
      simp [ProjectionMoveCost.run,committed,ih t yes]

theorem checked_bag {write : Writer A} (honest : Honest write) (xs : List A) (ops : List (Op A))
    (end_ : List A) (yes : (sequential write ops xs).receipt = .success end_) :
    ProjectionMoveCost.run (xs : Multiset A) ops = some (end_ : Multiset A) :=
  checked_through id write honest xs ops end_ yes

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AcknowledgedBatchReplay
