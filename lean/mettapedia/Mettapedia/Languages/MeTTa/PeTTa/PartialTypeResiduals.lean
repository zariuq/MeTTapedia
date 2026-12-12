module

public import Mettapedia.Languages.MeTTa.PeTTa.PartialApplicationExpansion

/-!
# Residual type requirements of a PeTTa partial application

In the rigid fragment, each argument supplies a test of the type at its
position. A saved partial retains the residual signature alternatives for
which its already-taken arguments passed. Supplying more arguments filters
those residuals; it does not ask today's declarations about the held values.

This is the type-checking part of completion. It does not choose demand,
solve scoped type variables, lift untyped fallback, or execute a body.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.PartialTypeResiduals

open PartialApplicationExpansion (Partial expand)

variable {Ty Value : Type}

/-- Independently observed tests, one per supplied argument, in call order. -/
abbrev Tests (Ty : Type) := List (Ty → Bool)

def discharge : Tests Ty → List Ty → Option (List Ty)
  | [], types => some types
  | test :: rest, ty :: types =>
      if test ty then discharge rest types else none
  | _ :: _, [] => none

def residuals (tests : Tests Ty) (signatures : List (List Ty)) : List (List Ty) :=
  signatures.filterMap (discharge tests)

theorem discharge_exact (tests : Tests Ty) (signature rest : List Ty) :
    discharge tests signature = some rest ↔
      ∃ taken, signature = taken ++ rest ∧ List.Forall₂ (fun p t => p t = true) tests taken := by
  induction tests generalizing signature with
  | nil =>
    constructor
    · intro equal
      exact ⟨[], by simpa [discharge] using equal, .nil⟩
    · rintro ⟨taken, rfl, checked⟩
      cases checked
      rfl
  | cons first later ih =>
    cases signature with
    | nil =>
      constructor
      · simp [discharge]
      · rintro ⟨taken, impossible, checked⟩
        cases checked
        cases impossible
    | cons ty types =>
      constructor
      · intro result
        by_cases pass : first ty = true
        · obtain ⟨taken, rfl, matched⟩ := (ih types).mp (by simpa [discharge, pass] using result)
          exact ⟨ty :: taken, rfl, .cons pass matched⟩
        · simp [discharge, pass] at result
      · rintro ⟨taken, equation, checked⟩
        cases checked with
        | cons pass tail =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj equation
          simpa [discharge, pass] using (ih _).mpr ⟨_, rfl, tail⟩

theorem discharge_split (earlier later : Tests Ty) (signature : List Ty) :
    discharge (earlier ++ later) signature =
      (discharge earlier signature).bind (discharge later) := by
  induction earlier generalizing signature with
  | nil => rfl
  | cons p ps ih =>
    cases signature with
    | nil => rfl
    | cons t ts =>
      cases pass : p t <;> simp [discharge, pass, ih]

/-- Staging neither loses nor duplicates successful alternatives, and
preserves their order. The later tests can come from a different world. -/
theorem residuals_split (earlier later : Tests Ty) (signatures : List (List Ty)) :
    residuals (earlier ++ later) signatures =
      residuals later (residuals earlier signatures) := by
  simp [residuals, List.filterMap_filterMap, discharge_split]

def invocation (carrier : Partial Value) (supplied : List Value)
    (tests : Tests Ty) (saved : List (List Ty)) : Option (List Value) :=
  if tests.length == supplied.length && (residuals tests saved).any List.isEmpty
  then some (expand carrier supplied) else none

/-- A preparation may discard the old tests, not the residual alternatives.
The eventual call vector still contains the original held values. -/
theorem invocation_from_saved (carrier : Partial Value) (supplied : List Value)
    (earlier later : Tests Ty) (signatures : List (List Ty)) :
    invocation carrier supplied later (residuals earlier signatures) =
      if later.length == supplied.length &&
          (residuals (earlier ++ later) signatures).any List.isEmpty
      then some (expand carrier supplied) else none := by
  rw [residuals_split]
  rfl

theorem invocation_refuses_missing_tests (carrier : Partial Value) (supplied : List Value)
    (tests : Tests Ty) (saved : List (List Ty)) (missing : tests.length ≠ supplied.length) :
    invocation carrier supplied tests saved = none := by
  simp [invocation, missing]

section Controls

inductive ExampleType where
  | a | b | num
  deriving DecidableEq

def remaining : List (List ExampleType) := [[.a, .a, .num], [.b, .b, .num]]
def capturedA : Tests ExampleType := [fun t => decide (t = .a)]
def capturedB : Tests ExampleType := [fun t => decide (t = .b)]
def newTests : Tests ExampleType := [fun t => decide (t = .a), fun t => decide (t = .num)]
def notDeclared : Tests ExampleType := [fun _ => false]
def carrier : Partial String := ⟨"f", ["held"]⟩
def supplied := ["new", "9"]

theorem saved_a_runs_after_edit :
    invocation carrier supplied newTests (residuals capturedA remaining) =
      some ["f", "held", "new", "9"] ∧
    invocation carrier supplied newTests (residuals notDeclared remaining) = none := by
  decide

theorem saved_b_refused :
    invocation carrier supplied newTests (residuals capturedB remaining) = none := by
  decide

/-- No dispatcher using only the expanded value vector can realize
both observers of these equal written partials. -/
theorem no_completion_from_written_vector_alone :
    ¬ ∃ replay : List String → Option (List String),
        replay (expand carrier supplied) =
          invocation carrier supplied newTests (residuals capturedA remaining) ∧
        replay (expand carrier supplied) =
          invocation carrier supplied newTests (residuals capturedB remaining) := by
  rintro ⟨_, a, b⟩
  rw [saved_a_runs_after_edit.1] at a
  rw [saved_b_refused] at b
  simp [b] at a

end Controls
end Mettapedia.Languages.MeTTa.PeTTa.PartialTypeResiduals
