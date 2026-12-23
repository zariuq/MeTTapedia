module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Eval
public import Mettapedia.Languages.MeTTa.PeTTa.ProgramQuotation

/-!
# A state change between alternative equations

Both isolated lookups have exactly one answer and preserve the state.
Inside a caller that writes, the two strategies disagree unless the lookup
is collected first. The serial evaluator distinguishes these invocations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open scoped ProgramQuotation

def source : ProgramQuotation.QuotedProgram :=
  petta_source% "(= (pick zero) (if (== (get-state &flag) 0) first (empty)))
(= (pick zero) (if (== (get-state &flag) 1) second (empty)))
(= (write $x) (let $_ (change-state! &flag 1) $x))
" sha256 "1d1ba65dc810d4b80eedc5e8f02d4e682daa34634c23609f5d6e7118f890e358"

def initial (flag : Int) : Effects.State :=
  (Effects.loaded source.program).putCell "&flag" (.grounded (.int flag))

def call (head : String) (args : List Atom) : Atom := .expression (.symbol head :: args)

def pick := call "pick" [.symbol "zero"]
def write := call "write" [.var "x"]
def collect (e : Atom) := call "collapse" [e]
def direct := collect (call "let" [.var "x", pick, write])
def isolated := collect (call "let" [.expression [.var "x"], collect pick, write])

def batch (flag : Int) (e : Atom) : Option (List Atom × Effects.State) :=
  match Eval.evaluate source.program 128 (initial flag) e with
  | .complete state results [] [] => some (results, state)
  | _ => none

def scalar (flag : Int) (e : Atom) : Option (List Atom × Effects.State) :=
  match EagerDFS.run source.program 128 (EagerDFS.start (initial flag) e) with
  | .complete ⟨⟨state, [], []⟩, [⟨[], results, none⟩]⟩ => some (results, state)
  | _ => none

def written (state : Effects.State) := state.putCell "&flag" (.grounded (.int 1))

/-- The two relevant states each admit one read-only answer in both evaluators. -/
theorem singleton_queries :
    batch 0 pick = some ([.symbol "first"], initial 0) ∧
    scalar 0 pick = some ([.symbol "first"], initial 0) ∧
    batch 1 pick = some ([.symbol "second"], initial 1) ∧
    scalar 1 pick = some ([.symbol "second"], initial 1) := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl⟩

/-- Each complete call returns one expression. A write before the second
equation runs changes the contents of that expression. -/
theorem unprotected :
    batch 0 direct = some ([.expression [.symbol "first"]], written (initial 0)) ∧
    scalar 0 direct = some ([.expression [.symbol "first", .symbol "second"]],
      written (written (initial 0))) := by
  with_unfolding_all exact ⟨rfl, rfl⟩

theorem different : scalar 0 direct ≠ batch 0 direct := by
  rw [unprotected.1, unprotected.2]
  simp

/-- The inner `collapse` completes both equation attempts before the write. -/
theorem collected :
    batch 0 isolated = some ([.expression [.symbol "first"]], written (initial 0)) ∧
    scalar 0 isolated = some ([.expression [.symbol "first"]], written (initial 0)) := by
  with_unfolding_all exact ⟨rfl, rfl⟩

theorem uncollected_stops :
    Serial.evaluate source.program 32 (initial 0) direct = .error .competingClauses := by
  with_unfolding_all rfl

theorem collected_passes :
    Serial.evaluate source.program 32 (initial 0) isolated =
      .ok (written (initial 0), [.expression [.symbol "first"]]) := by
  with_unfolding_all rfl

theorem collected_derivation :
    DeclarativeSpec.Runs source.program (Eval.start (initial 0) isolated)
      (.complete (written (initial 0)) [.expression [.symbol "first"]] [] []) :=
  ((Serial.evaluate_exact collected_passes).1 _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩

theorem collected_completion :
    ∃ n, EagerDFS.run source.program n (EagerDFS.start (initial 0) isolated) =
      .complete (EagerDFS.closed (Serial.world (written (initial 0))) [.expression [.symbol "first"]]) :=
  ((Serial.evaluate_exact collected_passes).2 _).mpr rfl

/-- Answers that happen to be equal are still two occurrences. -/
theorem multiplicity (a : Atom) :
    eval source.program 4 .collect (initial 0)
      (.evaluate [("x", a)] (collect (call "superpose" [.expression [.var "x", .var "x"]]))) =
        .ok (initial 0, [.expression [a, a]]) := by
  with_unfolding_all rfl

theorem read_after_failed_write :
    evaluate source.program 32 (initial 0) (call "superpose" [.expression [
        call "let" [.var "_", call "write" [.symbol "unused"], call "empty" []], pick]]) =
      .ok (written (initial 0), [.symbol "second"]) := by
  with_unfolding_all rfl

theorem zero_is_an_answer_count :
    evaluate source.program 1 (initial 0) (call "empty" []) = .ok (initial 0, []) ∧
    evaluate source.program 0 (initial 0) (call "empty" []) = .error .depth := by
  exact ⟨rfl, rfl⟩

end Mettapedia.Languages.MeTTa.PeTTa.Serial.Controls
