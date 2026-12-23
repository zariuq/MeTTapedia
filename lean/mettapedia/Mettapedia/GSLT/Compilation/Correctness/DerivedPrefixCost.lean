module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixLocal

/-!
# Counting predecessor tests

The measured search stops at the first successful predecessor. It
tries the empty prefix before the table. The outer loop stops on a
row without support. Count comparisons of pairs, leaving equality
of two actual event words, endpoint tests and the work of checking
the individual proofs explicit as separate costs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Cost

def locate {V : Type} (ok : V → Bool) : List V → Bool × ℕ
  | [] => (false,0)
  | a :: xs =>
    if ok a then (true,1)
    else
      let rest := locate ok xs
      (rest.1,rest.2+1)

theorem locate_spec {V : Type} (ok : V → Bool) (xs : List V) :
    (locate ok xs).1 = xs.any ok ∧ (locate ok xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons a xs ih =>
    cases h : ok a <;> simp [locate,h,ih.1,ih.2]

variable (f : State A → State B) (t : Table A B)

def row (p : History A) (q : History B) : Bool × ℕ :=
  if !endpoints f p q then (false,0)
  else if appendable f p q [] [] then (true,1)
  else
    let r := locate (fun z : History A × History B =>
      appendable f p q (word z.1.block.val) (word z.2.block.val)) t
    (r.1,r.2+1)

theorem row_spec (p : History A) (q : History B) :
    (row f t p q).1 = rowTest f t p q ∧ (row f t p q).2 ≤ t.length + 1 := by
  obtain ⟨test,work⟩ := locate_spec (fun z : History A × History B =>
    appendable f p q (word z.1.block.val) (word z.2.block.val)) t
  cases h : endpoints f p q <;> cases a : appendable f p q [] [] <;>
    simp [row,rowTest,h,a,test,work]

def run : Table A B → Bool × ℕ
  | [] => (true,0)
  | (p,q) :: rest =>
    let r := row f t p q
    if r.1 then
      let z := run rest
      (z.1,r.2+z.2)
    else (false,r.2)

theorem run_spec (xs : Table A B) :
    (run f t xs).1 = xs.all (fun z => rowTest f t z.1 z.2) ∧
      (run f t xs).2 ≤ xs.length * (t.length+1) := by
  induction xs with
  | nil => simp [run]
  | cons entry xs ih =>
    rcases entry with ⟨p,q⟩
    obtain ⟨test,work⟩ := row_spec f t p q
    cases h : (row f t p q).1 <;>
      simp only [run,h,List.all_cons,List.length_cons,Nat.succ_mul,← test, Bool.false_and,
        Bool.true_and,ite_true, Bool.false_eq_true,ite_false,ih.1,true_and] <;> omega

theorem decision :
    ((run f t t).1 = true ↔ ∃ U : Set (Controller A B f),
      ∀ p q, (p,q) ∈ t ↔ ∃ u ∈ U, u.image p = some q) ∧
    (run f t t).2 ≤ t.length * (t.length+1) := by
  obtain ⟨ok,cost⟩ := run_spec f t t
  exact ⟨by rw [ok]; exact (agrees f t).trans (decides f t),cost⟩

end Cost

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
