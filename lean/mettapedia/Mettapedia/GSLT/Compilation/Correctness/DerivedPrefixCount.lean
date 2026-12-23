module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixCost
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The cost of listing cuts

The number of possible segmentations can be exponential even when
membership of the entire table can be decided by pair tests. Count
returned plans rather than endpoint pairs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Count

def partitions : ℕ → ℕ → ℕ
  | 0,m => if m = 0 then 1 else 0
  | k+1,m => ((List.range m).map fun i => partitions k (m - (i+1))).sum

theorem empty (k : ℕ) : partitions (k+1) 0 = 0 := by rw [partitions];rfl

theorem split (k m : ℕ) :
    partitions (k+1) (m+1) = partitions k m + partitions (k+1) m := by
  rw [partitions,partitions,List.range_succ_eq_map]
  simp [Function.comp_def]

theorem binomial (k m : ℕ) : partitions (k+1) (m+1) = m.choose k := by
  induction m generalizing k with
  | zero =>
    rw [split,empty,add_zero]
    cases k with
    | zero => rfl
    | succ k => rw [empty,Nat.choose_zero_succ]
  | succ m ih =>
    rw [split,ih]
    cases k with
    | zero => simp [partitions]
    | succ k => rw [ih,Nat.choose_succ_succ]

theorem many (k : ℕ) : 2^k ≤ partitions (k+1) (2*k+1) := by
  rw [binomial]
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ 2 k,Nat.choose_succ_succ' (2*k+1) k,
        Nat.choose_succ_succ' (2*k) k]
    have lower : (2*k).choose k ≤ (2*k+1).choose k :=
      Nat.choose_le_choose k (Nat.le_succ _)
    omega

variable (f : State A → State B) (e : Firing A) (xs : List (Firing A)) (ys : List (Firing B))

def sectionAt (n : ℕ) :=
  (blockAt (f e.val.start) (f e.val.finish) (ys.take n)).toList.flatMap fun b =>
    (choices f xs (ys.drop n)).map fun tail => (⟨e,b⟩ : Row f) :: tail

theorem measure (i : ℕ) : (sectionAt f e xs ys i).length ≤ (choices f xs (ys.drop i)).length := by
  rw [sectionAt]
  cases blockAt (f e.val.start) (f e.val.finish) (ys.take i) <;> simp

theorem total :
    (choices f (e :: xs) ys).length =
      ((List.range ys.length).map fun i => (sectionAt f e xs ys (i+1)).length).sum := by
  have zero : sectionAt f e xs ys 0 = [] := by
    have impossible : blockAt (f e.val.start) (f e.val.finish) [] = none := by
      cases h : blockAt (f e.val.start) (f e.val.finish) [] with
      | none => rfl
      | some b =>
        have ne := nonempty_word b
        rw [(block_iff ..).mp h] at ne
        exact (Nat.lt_irrefl 0 ne).elim
    simp [sectionAt,impossible]
  rw [choices]
  change ((List.range (ys.length+1)).flatMap (sectionAt f e xs ys)).length = _
  rw [List.length_flatMap,List.range_succ_eq_map,List.map_cons,List.map_map,zero]
  simp [Function.comp_def]

private theorem sums {F G : ℕ → ℕ} (xs : List ℕ) (h : ∀ i ∈ xs, F i ≤ G i) :
    (xs.map F).sum ≤ (xs.map G).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih =>
    exact Nat.add_le_add (h i List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem upper :
    (choices f xs ys).length ≤ partitions xs.length ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [choices,partitions]
  | cons e xs ih =>
    rw [total,List.length_cons,partitions]
    apply sums
    intro i _
    have bound := (measure f e xs ys (i+1)).trans (ih _)
    rwa [List.length_drop] at bound

theorem max_plans (p : History A) (q : History B) (k m : ℕ)
    (inputs : (word p.block.val).length = k+1) (outputs : (word q.block.val).length = m+1) :
    (plans f p q).length ≤ m.choose k := by
  rw [word,List.length_map] at inputs outputs
  rw [plans]
  split
  · have bound := upper f (authentic p.block.val) (authentic q.block.val)
    unfold authentic at bound
    erw [inputs,outputs,binomial] at bound
    exact bound
  · exact Nat.zero_le _

end Count

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
