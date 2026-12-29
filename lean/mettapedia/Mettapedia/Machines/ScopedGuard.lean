module

public import Mettapedia.Machines.ScopedCommit

/-!
# If-then-else as a delimited first-answer computation

The condition has its own cut boundary. Its failure continuation is
the else arm, with the original local state. On success the then arm
receives the selected state, the caller's ordinary alternatives and
the caller's cut boundary. This section treats finite effectful search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ScopedGuard

open ScopedCommit

variable {L W R : Type}

/-- Install the else arm both as a retry and as the condition's delimiter.
The first return discards the residual condition search. -/
def execute (test yes no : Body L W) (s : L) (success : Success L W R)
    (retry cut : Failure W R) (world : W) : R :=
  let otherwise := eval no s success retry cut
  eval test s (fun t _ => eval yes t success retry cut) otherwise otherwise world

/-- Alternatively, inspect the first observation of a standalone stream.
The observed world is passed to the selected arm in both cases. -/
def choose (yes no : Body L W) (s : L) (success : Success L W R)
    (retry cut : Failure W R) : Answers L W → R
  | .stop final => eval no s success retry cut final
  | .more value here _ => eval yes value success retry cut here

theorem first_answer (test yes no : Body L W) (s : L) (success : Success L W R)
    (retry cut : Failure W R) (world : W) :
    execute test yes no s success retry cut world =
      choose yes no s success retry cut (stream test s world) := by
  exact eval_natural (choose yes no s success retry cut) test s yieldAnswer
    (fun t _ => eval yes t success retry cut) stopAnswers stopAnswers world
    (fun _ _ _ => rfl)

theorem exhausted {test : Body L W} {s : L} {world final : W}
    (stops : stream test s world = .stop final) (yes no : Body L W)
    (success : Success L W R) (retry cut : Failure W R) :
    execute test yes no s success retry cut world = eval no s success retry cut final := by
  rw [first_answer, stops]
  rfl

theorem selected {test : Body L W} {s t : L} {world here : W} {later : W → Answers L W}
    (found : stream test s world = .more t here later) (yes no : Body L W)
    (success : Success L W R) (retry cut : Failure W R) :
    execute test yes no s success retry cut world = eval yes t success retry cut here := by
  rw [first_answer, found]
  rfl

theorem once_guard (test : Body L W) (s : L) (success : Success L W R)
    (retry cut : Failure W R) (world : W) :
    execute test .done .fail s success retry cut world =
      eval (once test) s success retry cut world := by
  rw [eval_once]
  rfl

theorem negation_success {test : Body L W} {s : L} {world final : W}
    (stops : stream test s world = .stop final)
    (success : Success L W R) (retry cut : Failure W R) :
    execute test .fail .done s success retry cut world = success s retry final :=
  exhausted stops _ _ success retry cut

theorem negation_failure {test : Body L W} {s t : L} {world here : W}
    {later : W → Answers L W} (found : stream test s world = .more t here later)
    (success : Success L W R) (retry cut : Failure W R) :
    execute test .fail .done s success retry cut world = retry here :=
  selected found _ _ success retry cut

theorem local_cut_keeps_else (rest yes no : Body L W) (s : L)
    (success : Success L W R) (retry cut : Failure W R) (w : W) :
    execute (.choice (.commit .fail) rest) yes no s success retry cut w =
      eval no s success retry cut w := by simp [execute, eval]

theorem branch_cut_uses_outer (no : Body L W) (s : L)
    (success : Success L W R) (retry cut : Failure W R) (w : W) :
    execute .done (.commit .fail) no s success retry cut w = cut w := by
  simp [execute, eval]

def observe (test yes no : Body Nat Nat) : Observation Nat Nat :=
  execute test yes no 0 collect finish finish 0

def tick (next : Body Nat Nat) : Body Nat Nat :=
  .effect (fun s w => (s + 1, w + 1)) next

theorem effect_survives_failure :
    observe (tick .fail) .fail .done = ([0],1) := by decide
theorem skips_later_effect :
    observe (.choice .done (tick .done)) .done .fail = ([0],0) := by decide
theorem cannot_return_to_else :
    observe (.choice .done .done) .fail (tick .done) = ([],0) := by decide
theorem winning_branch_keeps_retries :
    observe (tick .done) (.choice .done .done) .fail = ([1,1],1) := by decide

end Mettapedia.Machines.ScopedGuard
