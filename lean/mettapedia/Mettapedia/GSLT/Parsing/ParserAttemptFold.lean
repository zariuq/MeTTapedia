module

public import Mettapedia.GSLT.Parsing.ParserAttemptSelection

/-!
# Streaming selection of competing parsers

A candidate is scored after it has run. The list of best scores can be
kept in reverse order and updated by one comparison. This avoids a second
pass over the attempts. It also permits a table to summarize each bucket
before combining buckets, provided their order is retained. Payloads need
no equality test and identical occurrences are never combined.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ParserAttemptSelection

variable {P : Type}

/-- The list is newest first. The comparison includes failed attempts. -/
def push (best : List (Attempt P)) (x : Attempt P) : List (Attempt P) :=
  match best with
  | [] => [x]
  | y :: ys =>
    match compareOfLessAndEq (score y) (score x) with
    | .lt => [x]
    | .eq => x :: y :: ys
    | .gt => y :: ys

theorem push_ne_nil (best : List (Attempt P)) (x : Attempt P) :
    push best x ≠ [] := by
  cases best with
  | nil => simp [push]
  | cons y ys => unfold push; dsimp; split <;> simp

private theorem select_cons_aux (x : Attempt P) (xs : List (Attempt P)) :
    select (x :: xs) =
      let rest := (select xs).filter fun z => decide (score x ≤ score z)
      if ∀ y ∈ xs, score y ≤ score x then x :: rest else rest := by
  classical
  simp [select, List.filter_cons, List.filter_filter]

theorem same_score {xs : List (Attempt P)} {x y : Attempt P}
    (a : x ∈ select xs) (b : y ∈ select xs) : score x = score y := by
  obtain ⟨hx, top⟩ := (mem_select_iff xs x).mp a
  obtain ⟨hy, win⟩ := (mem_select_iff xs y).mp b
  exact le_antisymm (win x hx) (top y hy)

private theorem push_best {xs ys : List (Attempt P)} {y : Attempt P}
    (h : select xs = y :: ys) (x : Attempt P) :
    select (x :: xs) = push (select xs) x := by
  classical
  have won : y ∈ select xs := by simp [h]
  obtain ⟨mem, top⟩ := (mem_select_iff xs y).mp won
  have ceiling : (∀ z ∈ xs, score z ≤ score x) ↔ score y ≤ score x :=
    ⟨fun all => all y mem, fun bound z hz => le_trans (top z hz) bound⟩
  have keep (lo : score x ≤ score y) :
      ((select xs).filter fun z => decide (score x ≤ score z)) = select xs := by
    refine List.filter_eq_self.mpr fun z hz => decide_eq_true ?_
    exact le_trans lo (same_score won hz).le
  rw [select_cons_aux]
  dsimp only
  rcases lt_trichotomy (score y) (score x) with lt | eq | gt
  · have drop : ((select xs).filter fun z => decide (score x ≤ score z)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun z hz => ?_
      rw [same_score hz won]
      simp [not_le.mpr lt]
    rw [ite_eq_left (ceiling.mpr lt.le), drop, h]
    simp [push, compareOfLessAndEq, lt]
  · rw [ite_eq_left (ceiling.mpr eq.le), keep eq.ge, h]
    simp [push, compareOfLessAndEq, eq]
  · rw [ite_eq_right (fun w => (not_le.mpr gt) (ceiling.mp w)), keep gt.le, h]
    simp [push, compareOfLessAndEq, not_lt.mpr gt.le, ne_of_gt gt]

private theorem from_right (xs : List (Attempt P)) :
    xs.foldr (fun x best => push best x) [] = select xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, ih]
    cases xs with
    | nil => simp [select, push]
    | cons y ys =>
      have nonempty : select (y :: ys) ≠ [] := by
        rw [← ih, List.foldr_cons]
        exact push_ne_nil _ _
      cases h : select (y :: ys) with
      | nil => exact False.elim (nonempty h)
      | cons w ws => rw [push_best h x, h]

theorem select_reverse (xs : List (Attempt P)) :
    select xs.reverse = (select xs).reverse := by simp [select, List.filter_reverse]

theorem scan (xs : List (Attempt P)) :
    xs.foldl push [] = (select xs).reverse := by
  rw [← select_reverse, ← from_right, List.foldr_reverse]

theorem select_eq_nil_iff (xs : List (Attempt P)) : select xs = [] ↔ xs = [] := by
  cases xs with
  | nil => simp [select]
  | cons x xs => rw [← from_right, List.foldr_cons]; simp [push_ne_nil]

theorem select_idem (xs : List (Attempt P)) :
    select (select xs) = select xs := by
  refine List.filter_eq_self.mpr fun x hx => List.all_eq_true.mpr fun y hy => ?_
  exact decide_eq_true (same_score hy hx).le

theorem summarize_left (xs ys : List (Attempt P)) :
    select (select xs ++ ys) = select (xs ++ ys) := by
  apply List.reverse_inj.mp
  rw [← scan, ← scan, List.foldl_append, List.foldl_append, scan, scan, select_idem]

theorem summarize_right (xs ys : List (Attempt P)) :
    select (xs ++ select ys) = select (xs ++ ys) := by
  apply List.reverse_inj.mp
  rw [← select_reverse, ← select_reverse, List.reverse_append, List.reverse_append,
    ← select_reverse, summarize_left]

/-- Grouping fallback and indexed alternatives cannot change the
order or multiplicity of winning syntax trees. -/
theorem merge_buckets (xs ys : List (Attempt P)) :
    select (select xs ++ select ys) = select (xs ++ ys) := by
  rw [summarize_left, summarize_right]

theorem merge_associative (xs ys zs : List (Attempt P)) :
    select (select (xs ++ ys) ++ zs) = select (xs ++ select (ys ++ zs)) := by
  rw [summarize_left, summarize_right, List.append_assoc]

end Mettapedia.GSLT.Parsing.ParserAttemptSelection
