module

public import Mettapedia.GSLT.Compilation.HaltDeclarations
public import Mettapedia.GSLT.Core.StoppingMonitor

/-! # History-sensitive queries on the demand runner

Each round exposes one table. Update the monitor once at each table,
including the seed, then test for a reply. Its memory can retain a witness.
The specification mentions the observed word; execution stores only the
current table and monitor state.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.DemandMonitors

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (Relations)
open DemandExecution DemandCompletion DemandSaturation

variable {A Q Result : Type*} {R : Relations}

/-- All table observations through the named round. -/
def wordAt (table : Nat → List Expr) (read : List Expr → A) : Nat → List A
  | 0 => [read (table 0)]
  | n+1 => wordAt table read n ++ [read (table (n+1))]

def advance (src : AnswerSource R) (rules : Rules) (read : List Expr → A)
    (m : DFA A Q) (n : Nat) (state : List Expr × Q) : List Expr × Q :=
  let next := round (src.answers n) rules state.1
  (next,m.step state.2 (read next))

def run (src : AnswerSource R) (rules : Rules) (seed : List Expr) (read : List Expr → A)
    (m : DFA A Q) (reply : Q → Option Result) (fuel : Nat) : Option (Nat × Result) :=
  let initial := seed.eraseDups
  FirstObservation.scan (advance src rules read m) (fun state => reply state.2)
    fuel 0 (initial, m.step m.start (read initial))

private def stateAt (src : AnswerSource R) (rules : Rules) (seed : List Expr) (read : List Expr → A)
    (m : DFA A Q) (n : Nat) : List Expr × Q :=
  (tableAt src rules seed n, m.eval (wordAt (tableAt src rules seed) read n))

private theorem stateAt_zero (src : AnswerSource R) (rules : Rules) (seed : List Expr)
    (read : List Expr → A) (m : DFA A Q) :
    stateAt src rules seed read m 0 = (seed.eraseDups, m.step m.start (read seed.eraseDups)) := by
  simp [stateAt, wordAt, tableAt]

private theorem advance_state (src : AnswerSource R) (rules : Rules) (seed : List Expr)
    (read : List Expr → A) (m : DFA A Q) (n : Nat) :
    advance src rules read m n (stateAt src rules seed read m n) = stateAt src rules seed read m (n+1) := by
  simp [advance, stateAt, wordAt, tableAt, DFA.eval_append_singleton]

theorem run_iff (src : AnswerSource R) (rules : Rules) (seed : List Expr) (read : List Expr → A)
    (m : DFA A Q) (reply : Q → Option Result) (fuel hit : Nat) (answer : Result) :
    run src rules seed read m reply fuel = some (hit,answer) ↔
      hit ≤ fuel ∧ reply (m.eval (wordAt (tableAt src rules seed) read hit)) = some answer ∧
      ∀ k < hit, reply (m.eval (wordAt (tableAt src rules seed) read k)) = none := by
  dsimp only [run]
  rw [← stateAt_zero src rules seed read m]
  simpa only [stateAt, Nat.zero_le, Nat.zero_add, true_and, true_implies] using
    FirstObservation.scan_some_iff (advance src rules read m) (fun s => reply s.2)
      (stateAt src rules seed read m) (advance_state src rules seed read m) fuel 0 hit answer

theorem run_none_iff (src : AnswerSource R) (rules : Rules) (seed : List Expr) (read : List Expr → A)
    (m : DFA A Q) (reply : Q → Option Result) (fuel : Nat) :
    run src rules seed read m reply fuel = none ↔
      ∀ k ≤ fuel, reply (m.eval (wordAt (tableAt src rules seed) read k)) = none := by
  dsimp only [run]
  rw [← stateAt_zero src rules seed read m]
  simpa only [stateAt, Nat.zero_le, Nat.zero_add, true_implies] using
    FirstObservation.scan_none_iff (advance src rules read m) (fun s => reply s.2)
      (stateAt src rules seed read m) (advance_state src rules seed read m) fuel 0

def latest : DFA Bool Bool where
  start := false
  step _ b := b
  accept := {true}

private theorem latest_table (table : Nat → List Expr) (observe : List Expr → Bool) (k : Nat) :
    latest.eval (wordAt table observe k) = observe (table k) := by
  cases k <;> simp [wordAt, DFA.eval_append_singleton, latest]

/-- The original row test gives exactly the same time on the streaming
monitor, at every fuel, including truncated searches. -/
theorem row_specialization (src : AnswerSource R) (rules : Rules) (seed : List Expr)
    (observe : List Expr → Bool) (fuel : Nat) :
    (run src rules seed observe latest (fun b => if b then some () else none) fuel).map Prod.fst =
      DemandTarget.firstObserved src rules observe fuel 0 seed.eraseDups := by
  apply Option.ext
  intro hit
  rw [FirstObservation.time_eq_some, run_iff, show DemandTarget.firstObserved src rules observe fuel 0 seed.eraseDups = some hit ↔ _
    from DemandTarget.firstObserved_spec src rules seed observe fuel 0 hit]
  simp [latest_table]

end Mettapedia.GSLT.Compilation.DemandMonitors
