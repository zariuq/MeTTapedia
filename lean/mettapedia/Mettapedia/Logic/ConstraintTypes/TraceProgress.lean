module

public import Mettapedia.Logic.ConstraintTypes.Execution

/-! Extending a suspended observation retains its emitted prefix. A
completed observation and any non-resumable terminal fault are exact. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.ConstraintTypes.Trace

variable {A B F E : Type} {retry : F → Prop}

inductive Progress (retry : F → Prop) : Trace A F E → Trace A F E → Prop where
  | done : Progress retry .done .done
  | fault (error : F) : Progress retry (.fault error) (.fault error)
  | reopen {error : F} (canRetry : retry error) (resumed : Trace A F E) : Progress retry (.fault error) resumed
  | answer (value : A) {before after : Trace A F E} : Progress retry before after →
      Progress retry (.answer value before) (.answer value after)
  | effect (event : E) {before after : Trace A F E} : Progress retry before after →
      Progress retry (.effect event before) (.effect event after)

theorem Progress.refl (trace : Trace A F E) : Progress retry trace trace := by
  induction trace with
  | done => exact .done
  | fault error => exact .fault error
  | answer value _ ih => exact .answer value ih
  | effect event _ ih => exact .effect event ih

theorem Progress.trans {first second third : Trace A F E} (one : Progress retry first second)
    (two : Progress retry second third) : Progress retry first third := by
  induction one generalizing third with
  | done => exact two
  | fault _ => exact two
  | reopen permit _ => exact .reopen permit _
  | answer value _ ih => cases two with | answer _ later => exact .answer value (ih later)
  | effect event _ ih => cases two with | effect _ later => exact .effect event (ih later)

theorem Progress.append {first second rest later : Trace A F E}
    (head : Progress retry first second) (tail : Progress retry rest later) :
    Progress retry (first.append rest) (second.append later) := by
  induction head with
  | done => exact tail
  | fault error => exact .fault error
  | reopen permit _ => exact .reopen permit _
  | answer value _ ih => exact .answer value ih
  | effect event _ ih => exact .effect event ih

theorem Progress.bind {first second : Trace A F E} {next next' : A → Trace B F E}
    (reached : Progress retry first second) (continuations : ∀ a, Progress retry (next a) (next' a)) :
    Progress retry (first.bind next) (second.bind next') := by
  induction reached with
  | done => exact .done
  | fault error => exact .fault error
  | reopen permit _ => exact .reopen permit _
  | answer value _ ih => exact (continuations value).append ih
  | effect event _ ih => exact .effect event ih

theorem Progress.map {first second : Trace A F E} (reached : Progress retry first second)
    (project : A → B) : Progress retry (first.map project) (second.map project) := by
  induction reached with
  | done => exact .done
  | fault error => exact .fault error
  | reopen permit resumed => exact .reopen permit (resumed.map project)
  | answer value _ ih => exact .answer (project value) ih
  | effect event _ ih => exact .effect event ih

theorem Progress.filterMap {first second : Trace A F E} (reached : Progress retry first second)
    (project : A → Option B) : Progress retry (first.filterMap project) (second.filterMap project) := by
  induction reached with
  | done => exact .done
  | fault error => exact .fault error
  | reopen permit resumed => exact .reopen permit (resumed.filterMap project)
  | answer value more ih =>
    cases chosen : project value with
    | none => simpa only [Trace.filterMap, chosen] using ih
    | some kept => simpa only [Trace.filterMap, chosen] using Progress.answer kept ih
  | effect event _ ih => exact .effect event ih

theorem Progress.answers_extend {first second : Trace A F E} (reached : Progress retry first second) :
    ∃ suffix, second.answers = first.answers ++ suffix := by
  induction reached with
  | done => exact ⟨[], rfl⟩
  | fault _ => exact ⟨[], rfl⟩
  | reopen _ resumed => exact ⟨resumed.answers, rfl⟩
  | answer value _ ih =>
    obtain ⟨suffix, equal⟩ := ih
    exact ⟨suffix, congrArg (List.cons value) equal⟩
  | effect _ _ ih => exact ih

theorem Progress.completed_exact {first second : Trace A F E} (reached : Progress retry first second)
    (complete : first.terminalFault = none) : first = second := by
  induction reached with
  | done => rfl
  | fault _ => cases complete
  | reopen _ _ => cases complete
  | answer value _ ih => exact congrArg (Trace.answer value) (ih complete)
  | effect event _ ih => exact congrArg (Trace.effect event) (ih complete)

end Mettapedia.Logic.ConstraintTypes.Trace
