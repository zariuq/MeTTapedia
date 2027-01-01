module

public import Mettapedia.GSLT.Compilation.BottomUp.ColumnSelection
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Nodup

/-!
# Size of the whole column decision

Charge one branch label per distinct constructor. A row attempted
separately pays for its remaining pattern and its occurrence. Across
*all* successor groups combined, each selected row loses one constructor
and occurs in just one group. Thus branching cannot multiply the
matrix. Wildcard rows are never copied into all the groups.

This is a bound on decision structure. It excludes the size of user
bodies, the cost of building the groups and target-specific printing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Columns

open Mettapedia.GSLT.LanguageDef.OrderedPatternMatrixCompilation

universe u v
variable {H : Type u} {R : Type v} [DecidableEq H]

/-- Constructor names occur once in the decision, in first occurrence
order. Individual rows may still occur arbitrarily many times. -/
def labels (m : Matrix H R) := (rigidPrefixKeysRaw m).reverse.dedup.reverse

theorem label_iff (k : ConstructorKey H) (m : Matrix H R) :
    k ∈ labels m ↔ k ∈ rigidPrefixKeys m := by
  simp [labels, rigidPrefixKeys]

def remaining (keys : List (ConstructorKey H)) (rows : Matrix H R) : ℕ :=
  (keys.map fun k => matrixWork (specializePrefix k rows)).sum

private theorem adds (h : H) (args rest : List (Pattern H)) (r : R) (rows : Matrix H R)
    {ks : List (ConstructorKey H)} (unique : ks.Nodup) :
    remaining ks (⟨r, .node h args :: rest⟩ :: rows) =
      remaining ks rows +
        if (⟨h, args.length⟩ : ConstructorKey H) ∈ ks then
          1 + patternListWork (args ++ rest) else 0 := by
  induction ks with
  | nil => simp [remaining]
  | cons k ks ih =>
    obtain ⟨absent, nd⟩ := List.nodup_cons.mp unique
    specialize ih nd
    unfold remaining at *
    simp only [List.map_cons, List.sum_cons, ih, List.mem_cons]
    by_cases same : k = (⟨h, args.length⟩ : ConstructorKey H)
    · subst k
      simp only [specializePrefix, ↓reduceIte, matrixWork, Row.work, absent,
        true_or, eq_self]
      omega
    · simp only [specializePrefix, same, Ne.symm same, ↓reduceIte, false_or]
      omega

/-- Count a row in one group, whichever other rows have the same head. -/
private theorem partition {ks : List (ConstructorKey H)} {rows : Matrix H R}
    (unique : ks.Nodup) (all : ∀ k ∈ rigidPrefixKeysRaw rows, k ∈ ks)
    (rigid : defaultMatrix rows = []) :
    remaining ks rows + rows.length = matrixWork rows ∧
      (rigidPrefixKeysRaw rows).length = rows.length := by
  induction rows with
  | nil =>
    have zero : remaining ks ([] : Matrix H R) = 0 := by
      clear all rigid unique
      unfold remaining
      induction ks with
      | nil => rfl
      | cons k ks ih => rw [List.map_cons, List.sum_cons, ih]; rfl
    simp [zero, matrixWork, rigidPrefixKeysRaw]
  | cons row rest ih =>
    cases row with
    | mk r ps =>
      cases ps with
      | nil => simp [defaultMatrix, Row.firstKey?] at rigid
      | cons p ps =>
        cases p with
        | wildcard => simp [defaultMatrix, Row.firstKey?] at rigid
        | node h args =>
          simp only [defaultMatrix, Row.firstKey?] at rigid
          simp only [rigidPrefixKeysRaw, Row.firstKey?, List.forall_mem_cons] at all
          obtain ⟨cost, count⟩ := ih all.2 rigid
          rw [adds h args ps r rest unique, ite_eq_left all.1]
          simp only [matrixWork, Row.work, patternListWork, Pattern.work, patternListWork_append,
            List.length_cons, rigidPrefixKeysRaw, Row.firstKey?, count]
          constructor
          · omega
          · simp

theorem divided (rows : Matrix H R) (rigid : defaultMatrix rows = []) :
    remaining (labels rows) rows + rows.length = matrixWork rows ∧
      (labels rows).length ≤ rows.length := by
  have nd : (labels rows).Nodup := List.nodup_reverse.mpr (List.nodup_dedup _)
  obtain ⟨work, len⟩ := partition nd (rows := rows) (by simp [labels]) rigid
  refine ⟨work, ?_⟩
  rw [labels, List.length_reverse]
  exact Nat.le_trans (List.dedup_sublist _).length_le (by rw [List.length_reverse, len]; exact Nat.le_refl _)

/-- Count decisions on every branch, even the ones never used by a run. -/
def emitted (pick : Strategy H R) : ℕ → Matrix H R → ℕ
  | _, [] => 0
  | 0, _ :: _ => 0
  | fuel+1, r :: rs =>
    match checked pick (r :: rs) with
    | none => r.work + emitted pick fuel rs
    | some i =>
      let m := choose i.val (r :: rs)
      (labels m).length + ((labels m).map fun k =>
        emitted pick fuel (specializePrefix k m)).sum

theorem linear (pick : Strategy H R) (fuel : ℕ) (rows : Matrix H R) :
    emitted pick fuel rows ≤ matrixWork rows := by
  induction fuel generalizing rows with
  | zero => cases rows <;> exact Nat.zero_le _
  | succ n ih =>
    cases rows with
    | nil => exact Nat.zero_le _
    | cons r rs =>
      rw [emitted]
      cases choice : checked pick (r :: rs) with
      | none => exact Nat.add_le_add_left (ih rs) _
      | some i =>
        let m := choose i.val (r :: rs)
        have parts := divided m i.property
        have cost : matrixWork m = matrixWork (r :: rs) := work_choose _ _
        have sum (keys : List (ConstructorKey H)) :
            (keys.map (fun k => emitted pick n (specializePrefix k m))).sum ≤ remaining keys m := by
          unfold remaining
          induction keys with
          | nil => exact Nat.le_refl _
          | cons k ks tail => exact Nat.add_le_add (ih _) tail
        change (labels m).length + _ ≤ _
        exact Nat.le_trans (Nat.add_le_add parts.2 (sum (labels m))) (by rw [Nat.add_comm, parts.1, cost]; exact Nat.le_refl _)

end Mettapedia.GSLT.Compilation.BottomUp.Columns
