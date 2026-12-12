module

public import Mettapedia.Languages.Erlang.Machine

/-! Guard attempts delimit ordinary faults. Failed attempts discard the
candidate clause's bindings and resume the remaining clauses in the outer
environment. Internal malformed-IR diagnostics are not language faults and
are never hidden by these laws. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Erlang

theorem choose_failed_pattern (arguments : List Value) (clause : Clause) (rest : List Clause)
    (environment : Environment) (continuation : Continuation)
    (failed : matchFields environment clause.patterns arguments = .ok none) :
    chooseClause arguments (clause :: rest) environment continuation =
      .ok (.choose arguments rest environment continuation) := by
  simp [chooseClause, failed, pure, Except.pure]

theorem choose_matched_pattern (arguments : List Value) (clause : Clause) (rest : List Clause)
    (environment : Environment) (continuation : Continuation) (bindings : List Value)
    (matched : matchFields environment clause.patterns arguments = .ok (some bindings)) :
    chooseClause arguments (clause :: rest) environment continuation =
      .ok (.evaluate clause.guard (extend environment bindings)
        (.guardResult arguments rest clause.body (extend environment bindings) environment :: continuation)) := by
  simp [chooseClause, matched, pure, Except.pure]

/-- Patterns that need the identity profile: the guard runs on the bindings of the patterns with their pinned
variables erased. -/
theorem choose_profile_required (arguments : List Value) (clause : Clause) (rest : List Clause)
    (environment : Environment) (continuation : Continuation) (required : InternalError) (bindings : List Value)
    (unanswered : matchFields environment clause.patterns arguments = .error required)
    (shared : matchFields environment (MatchPattern.erasePinsFields clause.patterns) arguments = .ok (some bindings)) :
    chooseClause arguments (clause :: rest) environment continuation =
      .ok (.evaluate clause.guard (extend environment bindings)
        (.guardRequired required arguments rest environment :: continuation)) := by
  simp [chooseClause, unanswered, shared, pure, Except.pure]

theorem guard_required_true (program : Program) (required : InternalError) (arguments : List Value)
    (rest : List Clause) (outer : Environment) (continuation : Continuation) :
    returnValues program [boolean true] (.guardRequired required arguments rest outer :: continuation) =
      .error required := by
  simp only [returnValues, boolean, acceptsGuard, ite_true]
  rfl

theorem guard_required_other (program : Program) (values arguments : List Value) (required : InternalError)
    (rest : List Clause) (outer : Environment) (continuation : Continuation) (notTrue : acceptsGuard values = false) :
    returnValues program values (.guardRequired required arguments rest outer :: continuation) =
      .ok (.choose arguments rest outer continuation) := by
  simp only [returnValues, notTrue, Bool.false_eq_true, ite_false]
  rfl

theorem guard_accepts_true (program : Program) (arguments : List Value) (rest : List Clause)
    (body : Code) (bound outer : Environment) (continuation : Continuation) :
    returnValues program [boolean true] (.guardResult arguments rest body bound outer :: continuation) =
      .ok (.evaluate body bound continuation) := by
  simp only [returnValues, boolean, acceptsGuard, ite_true]
  rfl

theorem guard_rejects_other (program : Program) (values arguments : List Value) (rest : List Clause)
    (body : Code) (bound outer : Environment) (continuation : Continuation)
    (notTrue : acceptsGuard values = false) :
    returnValues program values (.guardResult arguments rest body bound outer :: continuation) =
      .ok (.choose arguments rest outer continuation) := by
  simp only [returnValues, notTrue, Bool.false_eq_true, ite_false]
  rfl

theorem guard_fault_restores_outer (fault : Fault) (above : Continuation)
    (arguments : List Value) (rest : List Clause) (body : Code) (bound outer : Environment)
    (continuation : Continuation) (noGuard : guardActive above = false) :
    raiseFault fault (above ++ .guardResult arguments rest body bound outer :: continuation) =
      .choose arguments rest outer continuation := by
  induction above with
  | nil => rfl
  | cons frame frames ih =>
      unfold guardActive at noGuard
      rw [List.any_cons] at noGuard
      have remaining : guardActive frames = false := (Bool.or_eq_false_iff.mp noGuard).2
      cases frame <;> simp at noGuard
      all_goals simpa only [List.cons_append, raiseFault] using ih remaining

end Mettapedia.Languages.Erlang
