module

public import Mettapedia.GSLT.LanguageDef.OrderedPatternMatrixCompilation

/-!
# Choosing any rigid column of an ordered pattern matrix

The selected coordinate is moved to the front of the inputs and of
**every** pattern vector. The order of rows does not change. The
existing constructor specialization can then be used directly. A
matching branch replaces a constructor by its fields, so repeated
constructors must retain their whole group.

See Luc Maranget, *Compiling Pattern Matching to Good Decision Trees*
(2008), on column choice and specialization. Here overlapping matches
all contribute, including identical occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Columns

open Mettapedia.GSLT.LanguageDef.OrderedPatternMatrixCompilation

universe u v w
variable {H : Type u} {R : Type v} {X : Type w}

def swap : List X → List X
  | x :: y :: xs => y :: x :: xs
  | xs => xs

/-- Zero-based column choice. A large index moves the last available
column. Ill-sized vectors still fail their structural match. -/
def promote : ℕ → List X → List X
  | 0, xs => xs
  | _+1, [] => []
  | i+1, x :: xs => swap (x :: promote i xs)

theorem at_position (pre : List X) (x : X) (after : List X) :
    promote pre.length (pre ++ x :: after) = x :: (pre ++ after) := by
  induction pre with
  | nil => rfl
  | cons y ys ih => simp only [List.length_cons, List.cons_append, promote, ih, swap]

def choose (i : ℕ) (rows : Matrix H R) : Matrix H R :=
  rows.map fun row => { row with patterns := promote i row.patterns }

theorem work_swap (ps : List (Pattern H)) : patternListWork (swap ps) = patternListWork ps := by
  match ps with
  | [] | [_] => rfl
  | _ :: _ :: _ => simp only [swap, patternListWork]; omega

theorem work_promote (i : ℕ) (ps : List (Pattern H)) :
    patternListWork (promote i ps) = patternListWork ps := by
  induction i generalizing ps with
  | zero => rfl
  | succ i ih =>
    cases ps with
    | nil => rfl
    | cons => rw [promote, work_swap, patternListWork, ih, patternListWork]

theorem work_choose (i : ℕ) (rows : Matrix H R) :
    matrixWork (choose i rows) = matrixWork rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    unfold choose at *
    rw [List.map_cons, matrixWork, matrixWork, ih]
    simp only [Row.work, work_promote]

variable [DecidableEq H]

theorem match_swap (ps : List (Pattern H)) (xs : List (Subject H)) :
    structuralMatchList (swap ps) (swap xs) = structuralMatchList ps xs := by
  match ps, xs with
  | [], [] | [], [_] | [], _ :: _ :: _ | [_], [] | [_], [_] | [_], _ :: _ :: _
  | _ :: _ :: _, [] | _ :: _ :: _, [_] => simp [swap, structuralMatchList]
  | _ :: _ :: _, _ :: _ :: _ => simp only [swap, structuralMatchList, Bool.and_left_comm]

theorem match_promote (i : ℕ) (ps : List (Pattern H)) (xs : List (Subject H)) :
    structuralMatchList (promote i ps) (promote i xs) = structuralMatchList ps xs := by
  induction i generalizing ps xs with
  | zero => rfl
  | succ i ih =>
    cases ps <;> cases xs <;>
      rw [promote, promote]
    · rename_i h t
      exact match_swap [] (h :: promote i t)
    · rename_i h t
      exact match_swap (h :: promote i t) []
    · rw [match_swap, structuralMatchList, ih, structuralMatchList]

theorem run_choose (attempt : R → List X) (i : ℕ) (rows : Matrix H R) (xs : List (Subject H)) :
    runMatrixAll attempt (choose i rows) (promote i xs) = runMatrixAll attempt rows xs := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    unfold choose at *
    simp only [List.map_cons, runMatrixAll, match_promote, ih]

theorem smaller (k : ConstructorKey H) (i : ℕ) (row : Row H R) (rest : Matrix H R) :
    matrixWork (specializePrefix k (choose i (row :: rest))) < matrixWork (row :: rest) := by
  by_cases found : k ∈ rigidPrefixKeys (choose i (row :: rest))
  · simpa only [work_choose] using matrixWork_specializePrefix_lt_of_mem _ _ found
  rw [specializePrefix_eq_nil_of_not_mem_keys _ _ found, matrixWork, matrixWork]
  exact Nat.add_pos_left (row_work_positive _) _

/-- When all rows have a constructor here, exactly one group can
contribute. This includes the case where that group is empty. -/
theorem one_group (attempt : R → List X) {i : ℕ} {rows : Matrix H R}
    (rigid : defaultMatrix (choose i rows) = []) (xs : List (Subject H)) :
    runMatrixAll attempt rows xs =
      match promote i xs with
      | [] => []
      | .node h children :: others =>
        runMatrixAll attempt (specializePrefix ⟨h, children.length⟩ (choose i rows))
          (children ++ others) := by
  rw [← run_choose attempt i]
  cases promote i xs with
  | nil => rw [runMatrixAll_nil_eq_default, rigid]; rfl
  | cons v others =>
    cases v with
    | node h children =>
      rw [runMatrixAll_constructor_decomposition, rigid, runMatrixAll, List.append_nil]

end Mettapedia.GSLT.Compilation.BottomUp.Columns
