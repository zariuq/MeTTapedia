module

public import Mettapedia.Languages.MM0.Formats.MMB.MachineCost

public meta import Mettapedia.Languages.MM0.Formats.MMB.MachineCost
import all Mettapedia.Languages.MM0.Formats.MMB.MachineCost
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Controls for the MMB proof machine

A provable sort with two constants `p` and `q`, an axiom `⊢ p`, and a theorem
`p, q ⊢ p`.

* Equality is identity of allocation: reusing a saved `p` lets `Refl` close
  the obligation `p =?= p`, while two separately built copies of `p` do not.
* The unify stream of a statement lists the conclusion first and then the
  hypotheses from the last to the first; the stream in the opposite order is
  rejected.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Formats.MMB.Controls

open Mettapedia.Languages.MM0.Kernel (SortInfo)

def wff : SortInfo := { provable := true }

def constant (sort : Nat) : ExprType := ⟨sort, false, ∅⟩

def tables : Tables where
  sorts := [wff]
  terms := [⟨0, [], constant 0, none⟩, ⟨0, [], constant 0, none⟩]
  thms := [⟨[], [.term 0]⟩]

/-- The axiom `⊢ p` builds the expression `p`. -/
theorem axiom_checked : checkAssertion tables ⟨[], [.term 0]⟩ [.term 0] true = true := by
  decide

/-- **Identity**: the saved `p` is reused, so the obligation is `p =?= p` for
one allocation and `Refl` closes it. -/
theorem reused_refl_checked :
    checkAssertion tables ⟨[], [.term 0]⟩ [.termSave 0, .ref 0, .thm 0, .conv, .refl] false = true := by
  decide

/-- **Identity**: two separately built copies of `p` are different
allocations, and `Refl` fails, although the expressions are structurally
equal. -/
theorem copied_refl_rejected :
    checkAssertion tables ⟨[], [.term 0]⟩ [.term 0, .term 0, .thm 0, .conv, .refl] false = false := by
  decide

/-- The theorem `p, q ⊢ p` with its unify stream in the order the reference
verifiers read: conclusion, then the hypotheses from the last. -/
def hypothesesLastFirst : ThmEntry := ⟨[], [.term 0, .hyp, .term 1, .hyp, .term 0]⟩

/-- The same theorem with the hypotheses first, as the format description
states. -/
def hypothesesFirst : ThmEntry := ⟨[], [.hyp, .term 0, .hyp, .term 1, .term 0]⟩

/-- A proof of `p, q ⊢ p`: record both hypotheses, then use the first. -/
def useFirstHypothesis : List ProofCmd := [.term 0, .hyp, .term 1, .hyp, .ref 0]

theorem lastFirst_checked :
    checkAssertion tables hypothesesLastFirst useFirstHypothesis false = true := by
  decide

theorem hypothesesFirst_rejected :
    checkAssertion tables hypothesesFirst useFirstHypothesis false = false := by
  decide

/-! ## Execution through the shared machine interface -/

def initial : State := ⟨[], [], [], [], 0, 0⟩

def pStore : List Alloc := [⟨.app 0 [], constant 0⟩]

def pResult : State := ⟨pStore, [.proof 0], [], [], 0, 0⟩

def axiomCommands : List ProofCmd := [.term 0, .thm 0]

/-- The retained residual is inside the theorem's unification, with the
    allocation identity and return continuation still present. -/
def insideUnification : Config :=
  .unify pStore .apply ⟨[0], [], [], []⟩ [.term 0]
    (.theorem ⟨pStore, [], [], [], 0, 0⟩ 0 false) []

theorem stream_result : run tables .assertion initial axiomCommands = some pResult := by
  decide

theorem pause_inside_unification :
    ((eventMachine tables .assertion).run 2 (.commands initial axiomCommands)).2 =
      .exhausted insideUnification := by
  rfl

theorem resume_inside_unification :
    ((eventMachine tables .assertion).run 4 insideUnification).2 =
      .finished (some pResult) := by
  rfl

theorem split_unification_trace :
    (eventMachine tables .assertion).run 6 (.commands initial axiomCommands) =
      (eventMachine tables .assertion).continueRun 4
        ((eventMachine tables .assertion).run 2 (.commands initial axiomCommands)) :=
  event_run_add tables .assertion 2 4 _

theorem unification_occurrences :
    ((eventMachine tables .assertion).run 6 (.commands initial axiomCommands)).1.length = 5 := by
  rfl

/-- Restarting from the input republishes the prefix; resumption does not. -/
theorem restart_repeats_occurrences :
    (((eventMachine tables .assertion).run 2 (.commands initial axiomCommands)).1 ++
      ((eventMachine tables .assertion).run 6 (.commands initial axiomCommands)).1).length = 7 := by
  rfl

/-- A theorem opcode cannot be turned into a successful result after it fails. -/
theorem missing_argument_finished_rejected :
    ((eventMachine tables .assertion).run 2 (.commands initial [.thm 0])).2 =
      .finished none := by
  rfl

/-- A cleared unification stack does not reconstruct the saved continuation. -/
theorem spliced_unification_rejected :
    ((eventMachine tables .assertion).run 2
      (.unify pStore .apply ⟨[], [], [], []⟩ [.term 0]
        (.theorem ⟨pStore, [], [], [], 0, 0⟩ 0 false) [])).2 = .finished none := by
  rfl

/-- Repeated references preserve one allocation and execute successfully. -/
theorem shared_conversion_finishes :
    ∃ fuel events, (eventMachine tables .assertion).run fuel
      (.commands initial [.termSave 0, .ref 0, .thm 0, .conv, .refl]) =
      (events, .finished (run tables .assertion initial
        [.termSave 0, .ref 0, .thm 0, .conv, .refl])) ∧
      (run tables .assertion initial [.termSave 0, .ref 0, .thm 0, .conv, .refl]).isSome := by
  obtain ⟨events, _, finished⟩ := event_run_complete tables .assertion initial
    [.termSave 0, .ref 0, .thm 0, .conv, .refl]
  exact ⟨events.length + 1, events, finished, by decide⟩

/-- Structural equality does not grant the allocation identity needed by Refl. -/
theorem copied_conversion_cannot_finish_success (state : State) :
    ¬∃ fuel events, (eventMachine tables .assertion).run fuel
      (.commands initial [.term 0, .term 0, .thm 0, .conv, .refl]) =
      (events, .finished (some state)) := by
  rw [event_finished_iff]
  have rejected : run tables .assertion initial
      [.term 0, .term 0, .thm 0, .conv, .refl] = none := by decide
  rw [rejected]
  intro impossible
  cases impossible

/-! ## Final assertion validation after resumption -/

/-- Pausing inside unification has no assertion verdict, even though the
working store already contains the proposition being proved. -/
theorem assertion_budget_is_not_refusal :
    assertionVerdict tables ⟨[], [.term 0]⟩ false
      ((assertionTrajectory tables ⟨[], [.term 0]⟩ axiomCommands).observation 2).2 = none := by
  rfl

/-- Continuing the saved unification yields the original accepted assertion. -/
theorem resumed_assertion_accepted :
    assertionVerdict tables ⟨[], [.term 0]⟩ false
      ((eventMachine tables .assertion).continueRun 4
        ((assertionTrajectory tables ⟨[], [.term 0]⟩ axiomCommands).observation 2)).2 = some true := by
  decide

/-- Resuming publishes exactly five microsteps, not a restarted prefix. -/
theorem resumed_assertion_occurrences :
    ((eventMachine tables .assertion).continueRun 4
      ((assertionTrajectory tables ⟨[], [.term 0]⟩ axiomCommands).observation 2)).1.length = 5 := by
  rfl

/-- Successful execution cannot authorize a different source conclusion. -/
theorem completed_stream_wrong_claim_refused :
    assertionVerdict tables ⟨[], [.term 1]⟩ false
      ((assertionTrajectory tables ⟨[], [.term 1]⟩ axiomCommands).observation 6).2 = some false := by
  decide

/-- A finished command stream with an unfinished conversion is a final
refusal, distinct from a paused stream waiting for more budget. -/
theorem completed_conversion_obligation_refused :
    assertionVerdict tables ⟨[], [.term 0]⟩ false
      ((assertionTrajectory tables ⟨[], [.term 0]⟩
        [.termSave 0, .ref 0, .thm 0, .conv]).observation 8).2 = some false := by
  decide

/-- Loading an undeclared argument sort fails before any proof is executed. -/
theorem undeclared_sort_loading_refused :
    (assertionTrajectory tables ⟨[constant 1], [.term 0]⟩ axiomCommands).observation 0 =
      ([], .finished none) := by
  rfl

/-- Retaining a failed theorem instruction does not make it retryable. -/
theorem failed_stream_remains_refused :
    assertionVerdict tables ⟨[], [.term 0]⟩ false
      ((eventMachine tables .assertion).continueRun 20
        ((assertionTrajectory tables ⟨[], [.term 0]⟩ [.thm 0]).observation 2)).2 = some false := by
  rfl

end Mettapedia.Languages.MM0.Formats.MMB.Controls

end
