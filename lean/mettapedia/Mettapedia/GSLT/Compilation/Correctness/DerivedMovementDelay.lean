module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementProgress

/-!
# A bound on the loss of commitments

Give each source term a bounded natural reserve. A suppressed proper
firing spends at least one unit. A conversion cannot increase it.
A visible response may replenish the entire reserve. The result bounds
the number of source firings between observations, independently of
the number of conversions in either proof.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

variable {X Y Z : Object}

structure Reserve (r : Map X Y) where
  limit : ℕ
  value : Pattern → ℕ
  bounded : ∀ x, value x ≤ limit
  spend : ∀ {c ys}, r.sends c ys → Silent ys →
    (proper [c]).length + value c.last ≤ value c.first

namespace Reserve

variable {r : Map X Y} {s : Map Y Z} (b : Reserve r)

theorem one {c : Command} {ys : Word} (ok : r.sends c ys) :
    (proper [c]).length + b.value c.last ≤ b.value c.first + (b.limit+1) * (proper ys).length := by
  by_cases quiet : Silent ys
  · exact (b.spend ok quiet).trans (Nat.le_add_right ..)
  · have one : (proper [c]).length ≤ 1 := List.length_filterMap_le ..
    have more : 0 < (proper ys).length := List.length_pos_iff.mpr quiet
    have lots := Nat.mul_le_mul_left (b.limit+1) more
    rw [Nat.mul_one] at lots
    have bound := b.bounded c.last
    omega

theorem measure (xs ys : Word) :
    (proper (xs ++ ys)).length = (proper xs).length + (proper ys).length := by
  rw [proper,List.filterMap_append,List.length_append]
  rfl

theorem total {x y : Pattern} {xs ys : Word}
    (checked : Checked X.stage x y xs) (output : r.along xs ys) :
    (proper xs).length + b.value y ≤ b.value x + (b.limit+1) * (proper ys).length := by
  induction xs generalizing x ys with
  | nil =>
    obtain rfl := (nil ..).mp checked
    exact (Nat.zero_add _).le.trans (Nat.le_add_right ..)
  | cons c cs ih =>
    obtain ⟨rfl,_,tail⟩ := (cons ..).mp checked
    obtain ⟨a,d,head,next,rfl⟩ := output
    have h := b.one head
    have k := ih tail next
    rw [show c::cs = [c] ++ cs from rfl,measure,measure,Nat.mul_add]
    omega

theorem count {x : Run X} {y : Run Y} (ok : r.runs x y) (i : ℕ) :
    x.count i ≤ b.limit + (b.limit+1) * y.count i := by
  have work := b.total (x.legal 0 i) (r.piece ok 0 i).2.2
  exact le_trans (Nat.le_add_right ..) (work.trans (Nat.add_le_add_right (b.bounded _) _))

theorem within {x : Run X} {y : Run Y} (ok : r.runs x y) {i n : ℕ}
    (enough : (b.limit+1) * n ≤ x.count i) : n ≤ y.count i := by
  by_contra! h
  have le := (Nat.mul_le_mul_left (b.limit+1) (show y.count i+1 ≤ n from h)).trans enough
  rw [Nat.mul_succ] at le
  have hi := b.count ok i
  omega

include b in
theorem live : r.PreservesProgress := by
  intro x y ok active
  apply y.unbounded.mpr
  intro n
  obtain ⟨i,ge⟩ := x.unbounded.mp active ((b.limit+1)*n)
  exact ⟨i,b.within ok ge⟩

/-- Each observation in the second interpretation pays for one
complete interval of the first, plus its skipped predecessors. -/
def chain (d : Reserve s) : Reserve (r.comp s) where
  limit := b.limit + (b.limit+1)*d.limit
  value x := b.value x + (b.limit+1)*d.value (r.term x)
  bounded x := Nat.add_le_add (b.bounded x) (Nat.mul_le_mul_left _ (d.bounded _))
  spend := by
    rintro c zs ⟨ys,one,more⟩ quiet
    have first := b.one one
    have second := d.total (r.image one) more
    rw [show proper zs = [] from quiet,List.length_nil,Nat.mul_zero,Nat.add_zero] at second
    have scaled := Nat.mul_le_mul_left (b.limit+1) second
    rw [Nat.mul_add] at scaled
    omega

theorem product (d : Reserve s) :
    (b.chain d).limit + 1 = (b.limit+1)*(d.limit+1) := by
  change b.limit + (b.limit+1)*d.limit + 1 = _
  rw [Nat.mul_succ]
  omega

end Reserve

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
