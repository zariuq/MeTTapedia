module

public import Mettapedia.Machines.ReadCertifiedQueryImport

/-!
# Read receipts for a finite tcalc goal lookup

The observation follows the ordered ground-rule calibration used by the
native tcalc test. A nonempty candidate list triggers a declaration read.
An empty candidate list is itself a recorded observation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Memo.TCalcGoalReadReplayControls

open Mettapedia.Machines.ReadOnlyQuery
open Mettapedia.Machines.ReadCertifiedQueryReuse

inductive Atom where
  | known | missing | goal | other
  deriving DecidableEq

structure Rule where
  key : Nat
  premise : Atom
  conclusion : Atom
  deriving DecidableEq

inductive ReadKey where
  | candidates | declarations
  deriving DecidableEq

inductive Value where
  | rules (rows : List Rule)
  | facts (available : List Atom)
  deriving DecidableEq

private def store (catalogue : List Rule) (available : List Atom) : ReadKey → Value
  | .candidates => .rules (catalogue.filter fun row => decide (row.conclusion = .goal))
  | .declarations => .facts available

private def family (_ : Nat) (_ : Unit) : Program ReadKey Value (Option Nat) :=
  .read .candidates fun
    | .rules (first :: rest) => .read .declarations fun
        | .facts available =>
            .pure (((first :: rest).find? fun row => decide (row.premise ∈ available)).map Rule.key)
        | _ => .pure none
    | _ => .pure none

private def other : Rule := ⟨1, .known, .other⟩
private def unrelated : Rule := ⟨2, .known, .other⟩
private def first : Rule := ⟨3, .known, .goal⟩
private def later : Rule := ⟨4, .known, .goal⟩

private def before : ReadKey → Value := store [other] [.known]
private def after : ReadKey → Value := store [other, first, later] [.known]
private def recorded : Entry Nat Unit ReadKey Value (Option Nat) := populate family 7 () before
private def admitted := admitRecorded family 7 before recorded
private def replayIn (current : ReadKey → Value) : Option (Option Nat × Nat) :=
  admitted.map (Supported.reuseCaptured (programObserver family) (7, current) ())

example : recorded.value.reads = [(.candidates, .rules [])] := rfl

example : replayIn (store [other, unrelated] [.known]) = some (none, 0) := by decide

example : replayIn after = some (some 3, 1) ∧
    (run after (family 7 ())).answer = some 3 := by decide

private def recordedHit : Entry Nat Unit ReadKey Value (Option Nat) := populate family 7 () after
private def replayHitIn (current : ReadKey → Value) : Option (Option Nat × Nat) :=
  (admitRecorded family 7 after recordedHit).map
    (Supported.reuseCaptured (programObserver family) (7, current) ())

example : replayHitIn (store [other, later, first] [.known]) = some (some 4, 1) := by decide

example : replayHitIn (store [other, first, later] []) = some (none, 1) := by decide

private def forgedAnswer : Entry Nat Unit ReadKey Value (Option Nat) :=
  { recorded with value := { recorded.value with answer := some 3 } }

private def omittedQuery : Entry Nat Unit ReadKey Value (Option Nat) :=
  { recorded with value := { recorded.value with reads := [] } }

example : checkReads before forgedAnswer.value.reads = true ∧
    (admitRecorded family 7 before forgedAnswer).isSome = false := by decide

example : checkReads before omittedQuery.value.reads = true ∧
    (admitRecorded family 7 before omittedQuery).isSome = false := by decide

example : (admitRecorded family 8 before recorded).isSome = false := by decide

end Mettapedia.GSLT.Memo.TCalcGoalReadReplayControls
