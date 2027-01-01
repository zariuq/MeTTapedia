module

public import Mettapedia.Machines.Step.StableRuns
public import Mathlib.Data.Nat.Log

/-!
# Key comparisons in a build and in an update

Count one key comparison for each fork of the merge. Both input keys
are already available. Evaluating a pattern or computing a new key
belongs to the producer, and writing out a row is accounted separately.

An update with two *ordered* windows whose ranges are already separated
can splice the runs. In the general case even an interleaved update takes
at most a linear number of comparisons after sorting the new material.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Step.StableRuns

variable {α : Type*} (key : α → ℕ)

/-- Instrumentation of the stable merge with the same comparison and
the same residual lists at each fork. -/
def counted : List α → List α → List α × ℕ
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | x :: xs, y :: ys =>
    if before key x y then
      let rest := counted xs (y :: ys)
      (x :: rest.1, rest.2 + 1)
    else
      let rest := counted (x :: xs) ys
      (y :: rest.1, rest.2 + 1)
termination_by xs ys => xs.length + ys.length

theorem counted_run (xs ys : List α) :
    (counted key xs ys).1 = combine key xs ys ∧
    (counted key xs ys).2 ≤ xs.length + ys.length - 1 := by
  induction xs, ys using counted.induct key with
  | case1 ys => simp [counted, combine]
  | case2 xs _ => simp [counted, combine]
  | case3 x xs y ys h ih =>
    rw [counted, ite_eq_left h]
    refine ⟨?_, ?_⟩
    · simp only [ih.1, combine, List.cons_merge_cons_pos _ _ _ h]
    · have lt := ih.2
      simp only [List.length_cons] at lt ⊢
      omega
  | case4 x xs y ys h ih =>
    rw [counted, ite_eq_right h]
    refine ⟨?_, ?_⟩
    · simp only [ih.1, combine, List.cons_merge_cons_neg _ _ _ h]
    · have lt := ih.2
      simp only [List.length_cons] at lt ⊢
      omega

/-- Only sort the new batch. Report the work of the final join of runs. -/
def refresh (old more : List α) : List α × ℕ :=
  counted key old (sort key more)

theorem refreshed (xs ys : List α) :
    (refresh key (sort key xs) ys).1 = sort key (xs ++ ys) ∧
    (refresh key (sort key xs) ys).2 ≤ xs.length + ys.length - 1 := by
  unfold refresh
  rw [sort_append]
  simpa only [(perm key xs).length_eq, (perm key ys).length_eq] using
    counted_run key (sort key xs) (sort key ys)

/-- The range test needs only the last old key and first new key. -/
theorem splice {xs ys : List α} {x y : α}
    (lastOld : (sort key xs).getLast? = some x)
    (firstNew : (sort key ys).head? = some y)
    (ranges : key x ≤ key y) :
    sort key (xs ++ ys) = sort key xs ++ sort key ys := by
  rw [sort_append]
  apply List.merge_of_le
  intro a b ma mb
  have older := ordered key xs
  have newer := ordered key ys
  obtain ⟨beforeX,hx⟩ := List.getLast?_eq_some_iff.mp lastOld
  obtain ⟨afterY,hy⟩ := List.head?_eq_some_iff.mp firstNew
  rw [hx] at ma older
  rw [hy] at mb newer
  have le : key a ≤ key x := by
    rcases List.mem_append.mp ma with ha | ha
    · exact (List.pairwise_append.mp older).2.2 a ha x (by simp)
    · obtain rfl := List.mem_singleton.mp ha
      exact le_rfl
  have ge : key y ≤ key b := by
    rcases List.mem_cons.mp mb with rfl | m
    · exact le_rfl
    · exact (List.pairwise_cons.mp newer).1 b m
  exact decide_eq_true (le.trans (ranges.trans ge))

/-- The subruns and comparison counts in a balanced merge sort.
The halves partition the input in order, and the left half can have
one extra row. -/
inductive Build : List α → List α → ℕ → Prop
  | empty : Build [] [] 0
  | one (x : α) : Build [x] [x] 0
  | split {xs ys left right : List α} {i j : ℕ}
      (nonempty : 0 < ys.length)
      (larger : ys.length ≤ xs.length) (smaller : xs.length ≤ ys.length + 1)
      (l : Build xs left i) (r : Build ys right j) :
      Build (xs ++ ys) (counted key left right).1 (i + j + (counted key left right).2)

theorem Build.ordered_result {xs ys : List α} {c : ℕ} (b : Build key xs ys c) :
    ys = sort key xs := by
  induction b with
  | empty => simp [sort]
  | one => simp [sort]
  | split _ _ _ _ _ l r => rw [l, r, (counted_run key _ _).1, sort_append]

theorem Build.cost {xs ys : List α} {c : ℕ} (b : Build key xs ys c)
    (depth : ℕ) (fits : xs.length ≤ 2 ^ depth) : c ≤ xs.length * depth := by
  induction b generalizing depth with
  | empty | one => exact Nat.zero_le _
  | @split xs ys left right i j nonempty larger smaller l r il ir =>
    rw [List.length_append] at fits ⊢
    cases depth with
    | zero => simp only [Nat.pow_zero] at fits; omega
    | succ depth =>
      rw [Nat.pow_succ] at fits
      have lcost := il depth (by omega)
      have rcost := ir depth (by omega)
      have merge := (counted_run key left right).2
      rw [l.ordered_result key, r.ordered_result key, (perm key xs).length_eq,
        (perm key ys).length_eq] at merge
      rw [l.ordered_result key, r.ordered_result key, Nat.mul_succ, Nat.add_mul]
      omega

theorem build (xs : List α) : ∃ c, Build key xs (sort key xs) c := by
  match xs with
  | [] => exact ⟨0, by simpa [sort] using Build.empty (key := key)⟩
  | [x] => exact ⟨0, by simpa [sort] using Build.one (key := key) x⟩
  | a :: b :: rest =>
    let rows := a :: b :: rest
    let mid := (rows.length + 1) / 2
    have length : 2 ≤ rows.length := by simp [rows]
    have left : (rows.take mid).length = mid := by simp only [List.length_take, mid]; omega
    have right : (rows.drop mid).length = rows.length - mid := List.length_drop
    have middle : mid = (rows.length + 1) / 2 := rfl
    have h₁ : (rows.take mid).length < rows.length := by omega
    have h₂ : (rows.drop mid).length < rows.length := by omega
    obtain ⟨i,l⟩ := build (rows.take mid)
    obtain ⟨j,r⟩ := build (rows.drop mid)
    have result := Build.split (key := key) (by omega) (by omega) (by omega) l r
    rw [List.take_append_drop] at result
    exact ⟨_, result.ordered_result key ▸ result⟩
termination_by xs.length

theorem comparisons (xs : List α) :
    ∃ c, Build key xs (sort key xs) c ∧ c ≤ xs.length * Nat.clog 2 xs.length := by
  obtain ⟨c,b⟩ := build key xs
  exact ⟨c,b,b.cost key _ (Nat.le_pow_clog (by decide) _)⟩

end Mettapedia.Machines.Step.StableRuns
