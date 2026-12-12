module

public import Mettapedia.Languages.Erlang.ClauseDispatch
public import Mettapedia.Languages.Erlang.MachineMatching

/-!
# Clause selection, compiled and interpreted

Two views select a clause of a `case`. The compiled view (`ClauseDispatch`) has one arm per clause of a fixed program:
its patterns' constructors in the arm's shape, their literals, pinned variables and guard as questions. The interpreted
view (`MachineMatching`) has one judgment for every program: MatchFields, with the patterns as data. Both select as
Erlang does (`ClauseDispatch.select`): the interpreted match is `matchFields` (`interpreted_eq`), and first match over
the
compiled arms is clause selection with it (`compiled_eq_interpreted`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang.ClauseSelection

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control
open TermEncoding

/-- **The interpreted match**: the outcome the MatchFields group dispatches to, read back from its answer. -/
noncomputable def interpreted (environment : Environment) (arguments : List Value) (patterns : List MatchPattern) :
    Except InternalError (Option (List Value)) :=
  match firstMatch MachineJudgments.answer MachineJudgments.matchFieldsGroup.arms
      (MachineJudgments.matchFieldsQ (matchPatterns patterns) (values arguments) (TermEncoding.environment environment))
          with
  | .dispatched _ r => (decode MachineJudgments.matchedA r).getD (.ok none)
  | _ => .ok none

theorem interpreted_eq (environment : Environment) (arguments : List Value) (patterns : List MatchPattern) :
    interpreted environment arguments patterns = matchFields environment patterns arguments := by
  obtain ⟨label, fired⟩ := MachineJudgments.matchFields_dispatches environment patterns arguments
  simp only [interpreted, fired, decode_encode MachineJudgments.matchedA_injective, Option.getD_some]

/-- **Clause selection by the interpreted match.** -/
noncomputable def interpretedSelect (guardVerdict : Code → List Pattern → Option Bool) (environment : Environment)
    (arguments : List Value) : Nat → List Clause → Resolution Nat (Code × List Pattern) :=
  ClauseDispatch.selectWith guardVerdict environment (interpreted environment arguments)
    (ClauseDispatch.sharedBindings environment arguments)

/-- **The compiled view is the interpreted selection**: first match over the arms compiled from a program's clauses
selects the clause that selection by the generic MatchFields judgment selects, for any verdicts of the guards. -/
theorem compiled_eq_interpreted (guardVerdict : Code → List Pattern → Option Bool) (environment : Environment)
    (arguments : List Value) (index : Nat) (clauses : List Clause) :
    firstMatch (ClauseDispatch.answer guardVerdict) (ClauseDispatch.arms environment index clauses)
        (ClauseDispatch.selectQ (values arguments)) =
      interpretedSelect guardVerdict environment arguments index clauses := by
  rw [ClauseDispatch.dispatch_eq_select, interpretedSelect, ClauseDispatch.select]
  congr 1
  funext patterns
  exact (interpreted_eq environment arguments patterns).symm

end Mettapedia.Languages.Erlang.ClauseSelection
