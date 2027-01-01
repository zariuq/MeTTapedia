module

public import Mettapedia.GSLT.Compilation.BottomUp.ChosenColumn

/-!
# Shared tests with ordered fallback

Any column strategy is allowed, including selecting different columns
in different branches. Only a column of rigid tests can dispatch to a
single group. Otherwise try the first row and then the rest. The rule
callback receives the original input, so it can check bindings, guards
and the identity of repeated variables in source order.

The recursion budget counts decision nodes along a path. A failed
budget check is distinct from a decision yielding no candidates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Columns

open Mettapedia.GSLT.LanguageDef.OrderedPatternMatrixCompilation

universe u v w
variable {H : Type u} {R : Type v} {X : Type w}

abbrev Strategy (H : Type u) (R : Type v) := Matrix H R → Option ℕ

/-- Try the first column with a constructor in every row. -/
def first (rows : Matrix H R) : Option ℕ :=
  (List.range (rows.head?.map (fun r => r.patterns.length) |>.getD 0)).find?
    (fun i => (defaultMatrix (choose i rows)).isEmpty)

/-- A wildcard in any row prevents a single-group switch. -/
def checked (pick : Strategy H R) (rows : Matrix H R) :
    Option {i : ℕ // defaultMatrix (choose i rows) = []} :=
  match pick rows with
  | none => none
  | some i =>
    if h : (defaultMatrix (choose i rows)).isEmpty then
      some ⟨i, List.isEmpty_iff.mp h⟩
    else none

variable [DecidableEq H]

/-- Structural observation of a column decision. A compiler can make
the specialized matrices before any subjects arrive. -/
def visit (pick : Strategy H R) (attempt : R → List X) :
    ℕ → Matrix H R → List (Subject H) → Option (List X)
  | _, [], _ => some []
  | 0, _ :: _, _ => none
  | n+1, row :: rows, xs =>
    match checked pick (row :: rows) with
    | none => (visit pick attempt n rows xs).map (runMatrixAll attempt [row] xs ++ ·)
    | some i =>
      match promote i.val xs with
      | [] => some []
      | .node h args :: rest =>
        visit pick attempt n
          (specializePrefix ⟨h, args.length⟩ (choose i.val (row :: rows))) (args ++ rest)

theorem ordered (pick : Strategy H R) (attempt : R → List X)
    (n : ℕ) (rows : Matrix H R) (xs : List (Subject H)) (budget : matrixWork rows ≤ n) :
    visit pick attempt n rows xs = some (runMatrixAll attempt rows xs) := by
  induction n generalizing rows xs with
  | zero =>
    cases rows with
    | nil => rfl
    | cons r rs => have h := matrixWork_tail_lt r rs; omega
  | succ n ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      rw [visit]
      cases picked : checked pick (r :: rs) with
      | none =>
        have left := matrixWork_tail_lt r rs
        have remaining := ih rs xs (by omega)
        simp only [remaining, Option.map_some, runMatrixAll]
        split <;> simp
      | some i =>
        dsimp only
        rw [one_group attempt i.property]
        cases promote i.val xs with
        | nil => rfl
        | cons arg rest =>
          cases arg with
          | node h args =>
            have less := smaller ⟨h, args.length⟩ i.val r rs
            exact ih (specializePrefix ⟨h, args.length⟩ (choose i.val (r :: rs))) (args ++ rest)
              (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le less budget))

/-- Select occurrence identities once, then let each one contribute any
number of answers. This works even for a nonlinear matcher or a failing
guard. The lists on the two sides are equal before taking bags. -/
theorem dispatch (pick : Strategy H R) (rows : Matrix H R) (xs : List (Subject H))
    (attempt : R → List X) :
    (visit pick (fun r => [r]) (matrixWork rows) rows xs).map
      (List.flatMap attempt) = some (runMatrixAll attempt rows xs) := by
  rw [ordered pick _ _ _ _ (Nat.le_refl _), Option.map_some]
  congr 1
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [runMatrixAll]
    split <;> simp [ih]

end Mettapedia.GSLT.Compilation.BottomUp.Columns
