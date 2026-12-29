module

public import Mettapedia.GSLT.Parsing.GrammarSearch
public import Mettapedia.Machines.MaximalPrefix

/-!
# Compiling committed single-token repetition

Each successful consuming head commits before calling the category again.
A final nullable clause returns its input position. The head tests are
predicates on a token, hence cannot suspend, bind outside the invocation or
perform an action. Search orders heads and their remaining computations
with the same operations as the general grammar search.

A partial transition table can decline on any token. Success returns the
original suffix at that position, with exactly the answer sequence that
ordinary search would produce. Only the inspected tokens need to be known
to the table.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.CommittedGrammarScan

open Mettapedia.GSLT.Parsing.CanonicalGrammar
open MaximalPrefix

variable {α : Type}

inductive Rule (α : Type) where
  | consume (test : α → Bool) (commit : Bool)
  | stop

def cut : Rule α → Bool
  | .consume _ b => b
  | .stop => false

def probe (look : Option α) : Rule α → Option (List Bool)
  | .stop => some [false]
  | .consume test _ =>
    match look with
    | none => some []
    | some x => if test x then some [true] else some []

def rules (tests : List (α → Bool)) :=
  tests.map (fun p => Rule.consume p true) ++ [Rule.stop]

def accepts (tests : List (α → Bool)) (x : α) := tests.any fun test => test x

/-- An empty input lets no consuming clause start. -/
theorem end_choice (tests : List (α → Bool)) :
    clauses (probe none) cut (rules tests) = some [false] := by
  induction tests with
  | nil => rfl
  | cons p ps ih =>
    rw [show rules (p :: ps) = .consume p true :: rules ps from rfl, clauses, ih]
    rfl

theorem next_choice (tests : List (α → Bool)) (x : α) :
    clauses (probe (some x)) cut (rules tests) = some [accepts tests x] := by
  induction tests with
  | nil => rfl
  | cons p ps ih =>
    rw [show rules (p :: ps) = .consume p true :: rules ps from rfl, clauses, ih]
    cases hit : p x <;> simp [cut, probe, hit, accepts]

/-- Search after the head's commitment. Without that commitment a
shorter suffix is still available on retry. -/
def search (program : List (Rule α)) : List α → Option (List (List α))
  | [] => do
    let choices ← clauses (probe none) cut program
    inOrder (fun advance => if advance then some [] else some [[]]) choices
  | x :: xs => do
    let choices ← clauses (probe (some x)) cut program
    inOrder (fun advance => if advance then search program xs else some [x :: xs]) choices

theorem exact_answers (tests : List (α → Bool)) (xs : List α) :
    search (rules tests) xs = some [xs.dropWhile (accepts tests)] := by
  induction xs with
  | nil => rw [search, end_choice]; rfl
  | cons x xs ih =>
    rw [search, next_choice]
    cases hit : accepts tests x <;> simp [inOrder, ih, List.dropWhile, hit]

def scan (table : α → Option Bool) : List α → Option (List α)
  | [] => some []
  | x :: xs =>
    match table x with
    | none => none
    | some false => some (x :: xs)
    | some true => scan table xs

def Agrees (tests : List (α → Bool)) (table : α → Option Bool) : Prop :=
  ∀ x b, table x = some b → accepts tests x = b

variable {table : α → Option Bool} {tests : List (α → Bool)} {xs rest : List α}

theorem scan_reads (agree : Agrees tests table) (found : scan table xs = some rest) :
    Reads (accepts tests) xs (xs.takeWhile (accepts tests)) rest := by
  induction xs with
  | nil =>
    simp [scan] at found
    subst rest
    exact .endOfInput
  | cons x xs ih =>
    cases h : table x with
    | none => simp [scan, h] at found
    | some a =>
      have hit := agree x a h
      cases a with
      | false =>
        simp [scan, h] at found
        subst rest
        simpa [List.takeWhile, hit] using Reads.stop (xs := xs) hit
      | true =>
        have later := ih (by simpa [scan, h] using found)
        simpa [List.takeWhile, hit] using Reads.step hit later

theorem ordered_suffix (agree : Agrees tests table) (found : scan table xs = some rest) :
    search (rules tests) xs = some [rest] ∧ xs.takeWhile (accepts tests) ++ rest = xs := by
  have read := scan_reads agree found
  exact ⟨by rw [exact_answers, (read_exact read).2], recombine read⟩

def run (table : α → Option Bool) (tests : List (α → Bool)) (xs : List α) :=
  match scan table xs with
  | some suffix => some [suffix]
  | none => search (rules tests) xs

theorem fallback (agree : Agrees tests table) (xs : List α) :
    run table tests xs = search (rules tests) xs := by
  unfold run
  cases h : scan table xs with
  | none => rfl
  | some suffix => exact (ordered_suffix agree h).1.symm

def restrict (tests : List (α → Bool)) (supported : α → Bool) (x : α) :=
  if supported x then some (accepts tests x) else none

theorem restricted (tests : List (α → Bool)) (supported : α → Bool) :
    Agrees tests (restrict tests supported) := by
  intro x b h
  unfold restrict at h
  split at h
  · exact Option.some.inj h
  · cases h

theorem with_cuts :
    search (rules [(· == 9), (· == 32)]) [9,32,9,65] = some [[65]] := by decide

theorem backtracking :
    search [.consume (· == 9) false, .stop] [9,9,65] =
      some [[65], [9,65], [9,9,65]] := by decide

theorem empty_first :
    search [.stop, .consume (· == 9) true] [9,65] = some [[9,65],[65]] := by decide

theorem decline_after_prefix :
    scan (restrict [(· == 32)] (· < 128)) [32,955] = none ∧
    run (restrict [(· == 32)] (· < 128)) [(· == 32)] [32,955] = some [[955]] := by decide

end Mettapedia.Machines.CommittedGrammarScan
