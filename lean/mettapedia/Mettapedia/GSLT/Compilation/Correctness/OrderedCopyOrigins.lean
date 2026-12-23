module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedScheduleFactorization

/-!
# Stable copies of ordered occurrences

A source position has a finite multiplicity at a receiving rule.
Each target position in its interval has precisely that source.
Composition adds the next multiplicities over the first interval.
This gives a functional ancestor through any intermediate sequence,
including repeated equal observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Order

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

abbrev Counts := Nat → Nat

def rank (k : Counts) : Nat → Nat
  | 0 => 0
  | j+1 => rank k j + k j

def Origin (k : Counts) (n m : Nat) := rank k n ≤ m ∧ m < rank k (n+1)

instance (k : Counts) (n m : Nat) : Decidable (Origin k n m) := by
  unfold Origin
  infer_instance

def span (k : Counts) (j n : Nat) := rank k (j+n) - rank k j
def comp (k l : Counts) (n : Nat) := span l (rank k n) (k n)
def once : Counts := fun _ => 1

variable (k l p : Counts)

theorem monotone : Monotone (rank k) := by
  intro i j le
  induction le with
  | refl => exact le_rfl
  | step h ih => rw [rank];omega

theorem span_add (j n : Nat) : rank k j + span k j n = rank k (j+n) := by
  unfold span
  have := monotone k (Nat.le_add_right j n)
  omega

theorem span_succ (j n : Nat) : span k j (n+1) = k j + span k (j+1) n := by
  have a := span_add k j (n+1)
  have b := span_add k (j+1) n
  rw [rank] at b
  rw [show j+(n+1) = j+1+n by omega] at a
  omega

theorem rank_comp (n : Nat) : rank (comp k l) n = rank l (rank k n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rank,ih,comp,span_add,rank]

theorem rank_once (n : Nat) : rank once n = n := by
  induction n <;> simp [rank,once, *]

theorem ext {k l : Counts} (same : ∀ n, rank k n = rank l n) : k = l := by
  funext n
  have eq := same (n+1)
  rw [rank,rank,same n] at eq
  exact Nat.add_left_cancel eq

theorem comp_assoc : comp (comp k l) p = comp k (comp l p) := by
  apply ext
  intro n
  simp only [rank_comp]

theorem comp_once : comp k once = k := by
  apply ext
  intro n
  rw [rank_comp,rank_once]

theorem once_comp : comp once k = k := by
  apply ext
  intro n
  rw [rank_comp,rank_once]

theorem origin_once (n m : Nat) : Origin once n m ↔ n = m := by
  rw [Origin,rank_once,rank_once]
  omega

variable {k l} {a b n m : Nat}

theorem Origin.used (h : Origin k n m) : 0 < k n := by
  unfold Origin at h
  rw [rank] at h
  omega

theorem first (h : 0 < k n) : Origin k n (rank k n) :=
  ⟨le_rfl,by rw [rank];omega⟩

theorem Origin.monotone (left : Origin k a n) (right : Origin k b m) (le : n ≤ m) : a ≤ b := by
  by_contra no
  have h := Order.monotone k (show b+1 ≤ a by omega)
  exact (not_lt_of_ge (le_trans h (left.1.trans le))) right.2

theorem Origin.unique (left : Origin k a n) (right : Origin k b n) : a = b :=
  le_antisymm (left.monotone right le_rfl) (right.monotone left le_rfl)

theorem find {start len : Nat} (lo : rank k start ≤ m) (hi : m < rank k (start+len)) :
    ∃ j, start ≤ j ∧ j < start + len ∧ Origin k j m := by
  induction len generalizing start with
  | zero => exact (not_lt_of_ge lo hi).elim
  | succ len ih =>
    by_cases small : m < rank k (start+1)
    · exact ⟨start,le_rfl,by omega,lo,small⟩
    · rw [show start+(len+1) = start+1+len by omega] at hi
      obtain ⟨j,l,h,origin⟩ := ih (le_of_not_gt small) hi
      exact ⟨j,by omega,by omega,origin⟩

theorem ancestry : Origin (comp k l) n m ↔ ∃ j, Origin k n j ∧ Origin l j m := by
  rw [Origin,rank_comp,rank_comp]
  constructor
  · rintro ⟨lo,hi⟩
    rw [rank] at hi
    obtain ⟨j,left,right,origin⟩ := find lo hi
    exact ⟨j,⟨left,by rw [rank];exact right⟩,origin⟩
  · rintro ⟨j,left,right⟩
    exact ⟨(monotone _ left.1).trans right.1,right.2.trans_le (monotone _ left.2)⟩

theorem used_iff : 0 < comp k l n ↔ ∃ j, Origin k n j ∧ 0 < l j := by
  constructor
  · intro yes
    obtain ⟨j,source,target⟩ := ancestry.mp (first yes)
    exact ⟨j,source,target.used⟩
  · rintro ⟨j,source,yes⟩
    exact (ancestry.mpr ⟨j,source,first yes⟩).used

#print axioms comp_assoc
#print axioms Origin.unique
#print axioms ancestry
#print axioms used_iff

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Order
