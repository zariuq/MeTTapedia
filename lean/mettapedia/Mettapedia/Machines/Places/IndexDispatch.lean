module

public import Mettapedia.Machines.Places.IndexWorkers

/-!
# One partial index service for all application evaluators

Use the evaluator that stops at the first call as a reference for
the partial service. A completed answer then transfers to every
evaluator, including its exact debit. Interruption by that reference
cannot be transferred. A second worker may still answer, or the
client may materialize just this domain and continue in its own world.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SortSpelling.Index

open Mettapedia.Machines.Cursor Mettapedia.Machines.Cursor.LiveAdmission
open Delayed.BindingTrees

variable {N : Type}

abbrev Test (N : Type) := Tree N → Tree N → Bool
abbrev Fast (test : Test N) := PartialWorker (reference stop test)

variable {test : Test N} {q : Question N} {units rest : Nat} {b : Bool}

theorem Question.materialized (call : Apply N Nat)
    (answer : q.usual stop test units = some (b,rest)) :
    ordinary call test q.context q.index (form (fill q.args 0 q.template)) units = some (b,rest) := by
  have clear := Question.independent test answer
  have noCall := (quiet_iff ..).mp (Bool.and_eq_true _ _ |>.mp clear.2.1).1
  obtain ⟨step,again⟩ := both_keys call 0 units _ noCall
  have uniform := (Question.common test).mpr clear call
  simp only [Question.usual,ordinary,step] at uniform
  simp only [ordinary,again]
  exact uniform

/-- Neither a pass nor an interruption commits the state supplied
by the partial service. -/
def take (w : Fast test) (units : Nat) (q : Question N) : Option (Bool × Nat) := do
  let response ← w.attempt (base := ()) (index := ()) units q
  let answer ← response.1
  some (answer,response.2)

variable (w : Fast test)

theorem completed (answer : take w units q = some (b,rest)) :
    q.usual stop test units = some (b,rest) := by
  unfold take at answer
  cases h : w.attempt (base := ()) (index := ()) units q with
  | none => simp [h] at answer
  | some response =>
    rw [h,w.correct units q response h] at answer
    simp only [reference] at answer
    cases decision : q.usual stop test units with
    | none => simp [decision] at answer
    | some result =>
      obtain ⟨value,k⟩ := result
      simpa [decision] using answer

/-- A worker allowed to report interruption may otherwise suppress
a later worker in a portfolio. Filter it before composing. -/
def transfer (call : Apply N Nat) : PartialWorker (reference call test) where
  attempt units q := (take w units q).map fun p => ⟨some p.1,p.2⟩
  correct := by
    intro base index units q result hit
    change Nat at units
    change Question N at q
    obtain ⟨⟨value,k⟩,answer,rfl⟩ := Option.map_eq_some_iff.mp hit
    have usual := (Question.common test).mpr
      (Question.independent _ (completed w answer)) call
    simp only [reference]
    rw [usual]

theorem transferred (call : Apply N Nat) (q : Question N) (n : Nat) :
    ((transfer w call).attempt (base := ()) (index := ()) n q).isSome =
      (take w n q).isSome := by simp [transfer]

/-- The selected service may depend on the argument and the available
units. A miss returns to the materialized check at this argument. -/
abbrev Choose (test : Test N) := Nat → Question N → Fast test

def request (call : Apply N Nat) (test : Test N) (q : Question N) (n : Nat) :=
  ordinary call test q.context q.index (form (fill q.args 0 q.template)) n

def dispatch (choose : Choose test) (call : Apply N Nat)
    (q : Question N) (n : Nat) : Option (Bool × Nat) :=
  match take (choose n q) n q with
  | some answer => some answer
  | none => request call test q n

theorem dispatch_exact (choose : Choose test) (call : Apply N Nat) (q : Question N) (n : Nat) :
    dispatch choose call q n = request call test q n := by
  unfold dispatch
  cases h : take (choose n q) n q with
  | none => rfl
  | some answer =>
    obtain ⟨value,k⟩ := answer
    exact (Question.materialized call (completed _ h)).symm

end Mettapedia.Machines.SortSpelling.Index
