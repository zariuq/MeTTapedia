module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionReplayTable
import Init.Data.Array.Extract

/-!
# Local verification of conversion traces

A proposed expansion supplies the original code at every position. Each row
checks just its declared earlier references and the code at its own position.
The checked equations compose to a witness for chronological replay.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.StructuralConversionCode.ConversionRow

variable {Head : Type} {RootCode : Nat → Type} {n : Nat}

/-- A row that refers only to the prefix can use the completed array to
resolve its references. The reference check remains a separate premise. -/
theorem expand_extract_eq (codes : Array (Code Head RootCode n)) (size : Nat)
    (within : size ≤ codes.size) (row : ConversionRow Head RootCode n)
    (prior : row.referencesBefore size = true) :
    row.expand (codes.extract 0 size) = row.expand codes := by
  have lookup {index : Nat} (bound : index < size) :
      (codes.extract 0 size)[index]? = codes[index]? := by
    rw [Array.getElem?_extract_of_lt (by omega : index < min size codes.size - 0)]
    simpa only [Nat.zero_add] using
      (Array.getElem?_eq_getElem (xs := codes) (i := index) (by omega)).symm
  cases row with
  | single _ | refl _ => rfl
  | symm index =>
      change decide (index < size) = true at prior
      simp only [expand, lookup (of_decide_eq_true prior)]
  | trans first second =>
      change (decide (first < size) && decide (second < size)) = true at prior
      simp only [Bool.and_eq_true] at prior
      obtain ⟨firstBound, secondBound⟩ := prior
      simp only [expand, lookup (of_decide_eq_true firstBound), lookup (of_decide_eq_true secondBound)]

/-- A trace supplies the two local obligations at each successive position. -/
inductive MatchesTrace (codes : Array (Code Head RootCode n)) :
    Nat → List (ConversionRow Head RootCode n) → Prop where
  | nil (start : Nat) : MatchesTrace codes start []
  | cons {start : Nat} {row : ConversionRow Head RootCode n}
      {rest : List (ConversionRow Head RootCode n)}
      (bounded : row.referencesBefore start = true)
      (rowEq : row.expand codes = codes[start]?)
      (remaining : MatchesTrace codes (start + 1) rest) :
      MatchesTrace codes start (row :: rest)

/-- Checking each row against its proposed code certifies the whole slice.
The existing chronological checker still determines the order and rejects
forward references. -/
theorem expandTable_eq_extract {rows : List (ConversionRow Head RootCode n)}
    {codes : Array (Code Head RootCode n)} {start : Nat}
    (within : start + rows.length ≤ codes.size)
    (trace : MatchesTrace codes start rows) :
    expandTable rows (codes.extract 0 start) = some (codes.extract 0 (start + rows.length)) := by
  induction trace with
  | nil => simp [expandTable]
  | @cons start row rest bounded rowEq _ ih =>
      have firstIn : start < codes.size := by
        simp only [List.length_cons] at within
        omega
      have first : row.expand (codes.extract 0 start) = some codes[start] :=
        (expand_extract_eq codes start (Nat.le_of_lt firstIn) row bounded).trans
          (rowEq.trans (Array.getElem?_eq_getElem firstIn))
      have advance : expandTable (row :: rest) (codes.extract 0 start) =
          expandTable rest (codes.extract 0 (start + 1)) := by
        simp [expandTable, first, Array.push_extract_getElem firstIn]
      have restIn : start + 1 + rest.length ≤ codes.size := by
        simp only [List.length_cons] at within
        omega
      calc
        _ = expandTable rest (codes.extract 0 (start + 1)) := advance
        _ = some (codes.extract 0 (start + 1 + rest.length)) := ih restIn
        _ = _ := by congr 2; simp; omega

private abbrev ControlRow := ConversionRow Unit (fun _ => Empty) 1
private abbrev ControlCode := Code Unit (fun _ => Empty) 1

example : expandTable ([.refl (.var 0), .symm 0] : List ControlRow) #[] =
    some (#[.refl (.var 0), .symm (.refl (.var 0))] : Array ControlCode) :=
  expandTable_eq_extract (start := 0)
    (codes := (#[.refl (.var 0), .symm (.refl (.var 0))] : Array ControlCode))
    (rows := ([.refl (.var 0), .symm 0] : List ControlRow))
    (by decide) (.cons rfl rfl (.cons rfl rfl (.nil 2)))

example : let proposed : Array ControlCode := #[.refl (.var 0)]
    (ConversionRow.symm 0 : ControlRow).expand proposed = some (.symm (.refl (.var 0))) ∧
    (ConversionRow.symm 0 : ControlRow).expand (proposed.extract 0 0) = none :=
  ⟨rfl, rfl⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.StructuralConversionCode.ConversionRow
