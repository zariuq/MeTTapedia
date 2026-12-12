module

public import Mettapedia.Logic.LP.TotalUnificationStructural
public import Mettapedia.Logic.LP.RuntimeUnification

/-! A finite substitution is useful at boundaries whose continuation
accepts finite terms. An occurs-check failure alone cannot authorize
logical refusal when the source unifier also accepts rational trees.
The existing graph execution supplies an independent refusal witness or
leaves the branch unresolved. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.FiniteUnificationBoundary

open RuntimeTerm (BuildState Addr Memory)

variable {σ : LPSignature} [DecidableEq σ.vars] [DecidableEq σ.constants]
  [DecidableEq σ.functionSymbols]

abbrev Equations (σ : LPSignature) := List (Term σ × Term σ)

def agenda (equations : Equations σ) : StateM (BuildState σ) (List (Addr × Addr)) :=
  equations.mapM fun (left, right) => do
    let source ← BuildState.embedAux left
    let target ← BuildState.embedAux right
    pure (source, target)

def graphRun (fuel : Nat) (equations : Equations σ) : RuntimeUnification.Machine σ :=
  let built := (agenda equations).run (BuildState.empty σ)
  let initial := {Memory.empty σ with heap := built.2.heap}
  RuntimeUnification.runSteps fuel (RuntimeUnification.startMany initial built.1)

inductive Delay where
  | graphStillRunning
  | graphReadbackNeeded
  | graphError (error : RuntimeTerm.MemoryError)

inductive Result (σ : LPSignature) where
  | solved (bindings : Subst σ)
  | refused
  | delayed (reason : Delay)

def check (fuel : Nat) (equations : Equations σ) : Result σ :=
  match unifyTotalStructural equations with
  | some bindings => .solved bindings
  | none =>
    match graphRun fuel equations with
    | .running _ => .delayed .graphStillRunning
    | .terminal (.success _) => .delayed .graphReadbackNeeded
    | .terminal (.failure _) => .refused
    | .terminal (.runtimeError error _) => .delayed (.graphError error)

theorem solved_iff {fuel : Nat} {equations : Equations σ} {bindings : Subst σ} :
    check fuel equations = .solved bindings ↔ unifyTotal equations = some bindings := by
  unfold check
  rw [unifyTotalStructural_eq_unifyTotal]
  cases unifyTotal equations with
  | some answer => simp
  | none =>
    cases graphRun fuel equations with
    | running _ => simp
    | terminal result => cases result <;> simp

theorem solved_sound {fuel : Nat} {equations : Equations σ} {bindings : Subst σ}
    (answered : check fuel equations = .solved bindings) :
    Unifies bindings equations ∧ ∀ later, Unifies later equations → bindings.moreGeneral later := by
  have backed := solved_iff.mp answered
  exact ⟨unifyTotal_sound _ _ backed, unifyTotal_mgu _ _ backed⟩

theorem refusal_has_a_failed_graph_run {fuel : Nat} {equations : Equations σ}
    (refusal : check fuel equations = .refused) : ∃ memory, graphRun fuel equations = .terminal (.failure memory) := by
  unfold check at refusal
  cases finite : unifyTotalStructural equations with
  | some answer => simp [finite] at refusal
  | none =>
    simp only [finite] at refusal
    cases reached : graphRun fuel equations with
    | running _ => simp [reached] at refusal
    | terminal result =>
      cases result with
      | success _ => simp [reached] at refusal
      | runtimeError _ _ => simp [reached] at refusal
      | failure memory => exact ⟨memory, rfl⟩

theorem rational_success_is_not_refusal {fuel : Nat} {equations : Equations σ} {memory : Memory σ}
    (noFinite : unifyTotal equations = none) (graph : graphRun fuel equations = .terminal (.success memory)) :
    check fuel equations = .delayed .graphReadbackNeeded := by
  simp only [check, unifyTotalStructural_eq_unifyTotal, noFinite, graph]

end Mettapedia.Logic.LP.FiniteUnificationBoundary
