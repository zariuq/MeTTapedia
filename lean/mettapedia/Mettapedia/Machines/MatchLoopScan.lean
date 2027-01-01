module

public import Mettapedia.Machines.MatchInformation
public import Mettapedia.Machines.TIsa.Questions.Scan

/-!
# Relating the loop's row scan to observations of refinements

The row scan has a partial Boolean test and an optional unfinished
suffix. A positive row contributes one occurrence here. An unfinished
suffix is represented by one unknown group of arbitrary length.
The loop hands ambiguity to the evaluator, so the two internal
reasons for this handoff share one external result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery

open TIsa.Questions

variable {R : Type}

def rowFit (test : R → Option Bool) (x : R) : Fit R :=
  match test x with
  | none => .defer
  | some false => .miss
  | some true => .hit x

def reading (test : R → Option Bool) (finished : Bool) (rows : List R) :=
  rows.map (rowFit test) ++ if finished then [] else [.defer]

def deliver (result : Option (Bucket R)) : Option (List R) :=
  (take result).map Option.toList

theorem row_empty (test : R → Option Bool) (finished : Bool) (rows : List R) :
    Scan.scan false finished test rows = some [] ↔
      scan id true (reading test finished rows) = some .empty := by
  induction rows with
  | nil => cases finished <;> simp [Scan.scan, reading, scan]
  | cons x xs ih =>
    rw [Scan.scan, reading, List.map_cons, List.cons_append, scan]
    cases h : test x with
    | none => simp [rowFit, h]
    | some b =>
      cases b with
      | false => simpa [rowFit, h, reading] using ih
      | true =>
        cases e : Scan.scan false finished test xs with
        | none => simp [rowFit, h]
        | some ys => cases ys <;> simp [rowFit, h]

theorem row_scan (test : R → Option Bool) (first finished : Bool) (rows : List R) :
    Scan.scan first finished test rows =
      deliver (scan id first (reading test finished rows)) := by
  induction rows with
  | nil => cases finished <;> rfl
  | cons x xs ih =>
    rw [Scan.scan, reading, List.map_cons, List.cons_append, scan]
    cases h : test x with
    | none => simp [rowFit, h, deliver, take]
    | some b =>
      cases b with
      | false => simpa [rowFit, h, reading] using ih
      | true =>
        cases first with
        | true => simp [rowFit, h, deliver, take]
        | false =>
          have empty := row_empty test finished xs
          simp only [rowFit, h, id_eq, Bool.false_eq_true, ite_false]
          rw [← reading]
          cases g : Scan.scan false finished test xs with
          | none =>
            rw [g] at empty
            cases e : scan id true (reading test finished xs) with
            | none => rfl
            | some a => cases a <;> first | rfl | cases empty.mpr e
          | some ys =>
            rw [g] at empty
            cases ys with
            | nil => rw [empty.mp rfl]; rfl
            | cons y ys =>
              cases e : scan id true (reading test finished xs) with
              | none => rfl
              | some a => cases a <;> first | rfl | cases empty.mpr e

/-- For an ordered first answer, handing control back is necessary
exactly when the position or value of the first hit is undecided. -/
theorem first_available [Nontrivial R] (test : R → Option Bool)
    (finished : Bool) (rows : List R) :
    (Scan.scan true finished test rows).isSome = true ↔
      ∃ a, Forced (reading test finished rows) (summarize true) a := by
  rw [row_scan, scan_earliest]
  simp only [← earliest_iff]
  generalize reading test finished rows = ps
  cases h : earliest ps with
  | none => simp [deliver, take]
  | some a =>
    have valid := (earliest_iff.mp h).value
    cases a with
    | empty | one => simp [deliver, take]
    | several => cases k : known ps <;> simp [k, summarize] at valid

end Mettapedia.Machines.PreparedQuery
