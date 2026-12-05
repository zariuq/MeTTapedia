module

public import Mathlib.Data.List.Sigma
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ReduceOption
public import Mathlib.Data.Multiset.Basic

/-!
# Ordered declarations in a bag of occurrences

An ordered field can be recovered from an unordered collection when each
occurrence carries its local position. Equal payloads at different positions
are distinct occurrences. A repeated position is not a second element of
the field, even when both payloads agree.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Data.List.PositionedOccurrences

variable {α : Type*}

def present (word : List α) : Multiset (α × Nat) := ↑word.zipIdx

def lookup (rows : List (α × Nat)) (i : Nat) : Option α :=
  (rows.find? fun row => row.2 == i).map Prod.fst

private theorem lookup_exact {rows : List (α × Nat)} {word : List α}
    (same : rows.Perm word.zipIdx) (i : Nat) : lookup rows i = word[i]? := by
  unfold lookup
  cases h : rows.find? (fun row => row.2 == i) with
  | none =>
    cases got : word[i]? with
    | none => rfl
    | some a =>
      have member := same.mem_iff.mpr (List.mk_mem_zipIdx_iff_getElem?.mpr got)
      exact False.elim ((List.find?_eq_none.mp h (a, i) member) (by simp))
  | some row =>
    obtain ⟨a, j⟩ := row
    have key : j = i := beq_iff_eq.mp (List.find?_some (p := fun row : α × Nat => row.2 == i) h)
    subst j
    exact (List.mk_mem_zipIdx_iff_getElem?.mp (same.mem_iff.mp (List.mem_of_find?_eq_some h))).symm

/-- Read any enumeration. Validation compares entire bags, so missing,
out-of-range, and repeated positions cannot be silently repaired. -/
def readEnumeration [DecidableEq α] (rows : List (α × Nat)) : Option (List α) :=
  let word := (List.ofFn fun i : Fin rows.length => lookup rows i.val).reduceOption
  if rows.Perm word.zipIdx then some word else none

theorem readEnumeration_iff [DecidableEq α] (rows : List (α × Nat)) (word : List α) :
    readEnumeration rows = some word ↔ rows.Perm word.zipIdx := by
  constructor
  · intro read
    simp only [readEnumeration] at read
    split at read
    · rename_i valid
      exact Option.some.inj read ▸ valid
    · contradiction
  · intro same
    have lengthEq : rows.length = word.length := by simpa using same.length_eq
    have recover : (List.ofFn fun i : Fin rows.length => lookup rows i.val).reduceOption = word := by
      simp only [lookup_exact same]
      rw [lengthEq]
      have pointwise : (fun i : Fin word.length => word[i.val]?) =
          fun i : Fin word.length => some word[i.val] := by
        funext i
        exact List.getElem?_eq_getElem i.isLt
      rw [pointwise, List.ofFn_getElem_eq_map word some]
      clear pointwise lengthEq same
      induction word with
      | nil => rfl
      | cons a rest ih => exact congrArg (a :: ·) ih
    simp [readEnumeration, recover, same]

theorem readEnumeration_perm [DecidableEq α] {xs ys : List (α × Nat)} (h : xs.Perm ys) :
    readEnumeration xs = readEnumeration ys := by
  cases a : readEnumeration xs with
  | some word => exact ((readEnumeration_iff ys word).mpr (h.symm.trans ((readEnumeration_iff xs word).mp a))).symm
  | none =>
    cases b : readEnumeration ys with
    | none => rfl
    | some word =>
      have impossible := (readEnumeration_iff xs word).mpr (h.trans ((readEnumeration_iff ys word).mp b))
      simp [a] at impossible

def read [DecidableEq α] (space : Multiset (α × Nat)) : Option (List α) :=
  Quot.liftOn space readEnumeration (fun _ _ h => readEnumeration_perm h)

theorem read_iff [DecidableEq α] (space : Multiset (α × Nat)) (word : List α) :
    read space = some word ↔ space = present word := by
  induction space using Quotient.inductionOn with
  | _ rows => exact (readEnumeration_iff rows word).trans Multiset.coe_eq_coe.symm

theorem read_present [DecidableEq α] (word : List α) : read (present word) = some word :=
  (read_iff _ _).mpr rfl

theorem dropping_positions_loses_order :
    (([0, 1] : List Nat) : Multiset Nat) = ↑([1, 0] : List Nat) ∧
      present [0, 1] ≠ present [1, 0] := by decide

theorem repeated_payload_not_repeated_position :
    read (α := Nat) ↑([(7, 1), (7, 0)] : List (Nat × Nat)) = some [7, 7] ∧
    read (α := Nat) ↑([(7, 0), (7, 0)] : List (Nat × Nat)) = none := by decide

#print axioms read_iff
#print axioms read_present
#print axioms dropping_positions_loses_order
#print axioms repeated_payload_not_repeated_position

end Mettapedia.Data.List.PositionedOccurrences
