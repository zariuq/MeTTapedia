module

public import Mettapedia.GSLT.LanguageDef.GuardedEvaluation

/-! A terminal observation after a guarded finite evaluation prefix. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.GuardedEvaluation

open MeTTaIL

def GuardedReach (p : Presentation) (guard outcome : AST → Prop) (source : AST) : Prop :=
  ∃ fuel, outcome (eval p fuel source) ∧ ∀ k, k < fuel → guard (eval p k source)

namespace GuardedReach

variable {p : Presentation} {guard outcome : AST → Prop}

theorem zero {state : AST} (accepted : outcome state) : GuardedReach p guard outcome state :=
  ⟨0, accepted, fun _ before => (Nat.not_lt_zero _ before).elim⟩

theorem prepend_eval {call next : AST} {m : Nat} (reaches : eval p m call = next)
    (active : ∀ k, k < m → guard (eval p k call))
    (finished : GuardedReach p guard outcome next) : GuardedReach p guard outcome call := by
  obtain ⟨n, result, tail⟩ := finished
  refine ⟨m + n, ?_, eval_guard_append p reaches active tail⟩
  rwa [eval_add, reaches]

theorem prepend {call next : AST} (step : eval p 1 call = next) (active : guard call)
    (finished : GuardedReach p guard outcome next) : GuardedReach p guard outcome call := by
  apply prepend_eval step _ finished
  intro k before
  obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ before)
  exact active

theorem one {call answer : AST} (step : eval p 1 call = answer) (result : outcome answer)
    (active : guard call) : GuardedReach p guard outcome call :=
  prepend step active (zero result)

/-- The continuation is admitted by the same terminal state reached by the
source execution. Both guarded prefixes retain their original observations. -/
theorem bind {q : Presentation} {accepted targetGuard : AST → Prop} {call : AST}
    (wrap : AST → AST) (active : ∀ s, guard s → targetGuard (wrap s))
    (step : ∀ s t, guard s → oneStep p s = some t → oneStep q (wrap s) = some (wrap t))
    (finished : GuardedReach p guard outcome call)
    (resume : ∀ {v}, outcome v → GuardedReach q targetGuard accepted (wrap v)) :
    GuardedReach q targetGuard accepted (wrap call) := by
  obtain ⟨n, readout, guardedPrefix⟩ := finished
  obtain ⟨m, reached, guarded⟩ :=
    eval_with_guard p q wrap guard targetGuard active step n rfl guardedPrefix
  exact prepend_eval reached guarded (resume readout)

theorem map {accepted : AST → Prop} {call : AST}
    (project : ∀ {v}, outcome v → accepted v)
    (run : GuardedReach p guard outcome call) : GuardedReach p guard accepted call := by
  obtain ⟨fuel, result, active⟩ := run
  exact ⟨fuel, project result, active⟩

end GuardedReach

end Mettapedia.GSLT.LanguageDef.GuardedEvaluation
