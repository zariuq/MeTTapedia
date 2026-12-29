module

public import Mettapedia.Machines.OrderedGuardPipeline

/-!
# Rejecting a pure prefix of an ordered search

A partial inspector may overestimate a guard's possible local states.
It can reject a clause only when every path through the inspected prefix
dies. This works even when no successful return can be compiled.
An unknown inspection, including an exhausted inspection allowance, is
distinct from a successful inspection returning no states.

A call either fails outright, resumes at its original last clause, or
retains the original search. The resume decision belongs to this list
of clauses. A decision in a nested search cannot justify it. The theorem
ranges over the existing success, failure and cut continuations. It does
not authorize discarding observable choice points, performing an effect
during inspection or inspecting a different revision of the inputs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RejectingPrefixes

open ScopedCommit OrderedGuardPipeline

variable {Local World Result : Type}

structure Probe (Local : Type) where
  actual : Guard Local
  inspect : Local → Option (List Local)
  covers : ∀ s xs, inspect s = some xs → ∀ t ∈ actual s, t ∈ xs

def rejects : List (Probe Local) → Local → Bool
  | [], _ => false
  | first :: rest, s =>
    match first.inspect s with
    | none => false
    | some xs => xs.all (rejects rest)

theorem rejects_empty (tests : List (Probe Local)) (s : Local)
    (rejected : rejects tests s = true) :
    refinements (tests.map Probe.actual) s = [] := by
  induction tests generalizing s with
  | nil => simp [rejects] at rejected
  | cons first rest ih =>
    cases seen : first.inspect s with
    | none => simp [rejects, seen] at rejected
    | some xs =>
      have each : ∀ t ∈ xs, rejects rest t = true := by
        simpa [rejects, seen] using rejected
      simp only [List.map_cons, refinements]
      apply List.flatMap_eq_nil_iff.mpr
      intro t member
      exact ih t (each t (first.covers s xs seen t member))

structure Clause (Local World : Type) where
  tests : List (Probe Local)
  body : Body Local World

def Clause.original (clause : Clause Local World) : Body Local World :=
  pipeline (clause.tests.map Probe.actual) clause.body

theorem rejected_continuation (clause : Clause Local World) (s : Local)
    (success : Success Local World Result) (failure saved : Failure World Result)
    (world : World) (proof : rejects clause.tests s = true) :
    eval clause.original s success failure saved world = failure world := by
  unfold Clause.original
  rw [pipeline_fusion]
  simp [OrderedGuardPipeline.guard, eval, rejects_empty _ _ proof]

def alternatives : List (Clause Local World) → Body Local World
  | [] => .fail
  | first :: rest => .choice first.original (alternatives rest)

inductive Decision (Local World : Type)
  | empty
  | last (clause : Clause Local World)
  | unknown

def inspect : List (Clause Local World) → Local → Decision Local World
  | [], _ => .empty
  | [last], s => if rejects last.tests s then .empty else .last last
  | first :: second :: rest, s =>
    if rejects first.tests s then inspect (second :: rest) s else .unknown

def resume (original : List (Clause Local World)) : Decision Local World → Body Local World
  | .unknown => alternatives original
  | .empty => .fail
  | .last clause => clause.original

/-- Body effects and commitment operate on the original continuations.
No skipped prefix binds a variable in the caller's state. -/
theorem resume_exact (clauses : List (Clause Local World)) (s : Local)
    (success : Success Local World Result) (failure saved : Failure World Result)
    (world : World) :
    eval (resume clauses (inspect clauses s)) s success failure saved world =
      eval (alternatives clauses) s success failure saved world := by
  induction clauses with
  | nil => rfl
  | cons first rest ih =>
    cases rest with
    | nil =>
      simp only [inspect, alternatives, eval]
      split
      · rename_i rejected
        rw [rejected_continuation _ _ _ _ _ _ rejected]
        rfl
      · rfl
    | cons second tail =>
      rw [inspect]
      split
      · rename_i rejected
        rw [alternatives, eval,
          rejected_continuation _ _ _ _ _ _ rejected]
        cases decision : inspect (second :: tail) s <;>
          rw [decision] at ih
        · exact ih
        · exact ih
        · rw [resume, alternatives, eval, rejected_continuation _ _ _ _ _ _ rejected]
      · rfl

theorem empty_exact (clauses : List (Clause Local World)) (s : Local)
    (success : Success Local World Result) (failure saved : Failure World Result)
    (world : World) (proof : inspect clauses s = .empty) :
    eval (alternatives clauses) s success failure saved world = failure world := by
  rw [← resume_exact, proof]
  rfl

theorem last_exact (clauses : List (Clause Local World)) (s : Local)
    (last : Clause Local World) (success : Success Local World Result)
    (failure saved : Failure World Result) (world : World)
    (proof : inspect clauses s = .last last) :
    eval (alternatives clauses) s success failure saved world =
      eval last.original s success failure saved world := by
  rw [← resume_exact, proof]
  rfl

theorem last_is_final (clauses : List (Clause Local World)) (s : Local)
    (last : Clause Local World) (proof : inspect clauses s = .last last) :
    ∃ earlier, clauses = earlier ++ [last] ∧ ∀ c ∈ earlier, rejects c.tests s = true := by
  induction clauses with
  | nil => simp [inspect] at proof
  | cons first rest ih =>
    cases rest with
    | nil =>
      simp only [inspect] at proof
      split at proof
      · contradiction
      injection proof with eq
      exact ⟨[], by simp [eq], by simp⟩
    | cons second tail =>
      rw [inspect] at proof
      split at proof
      · rename_i rejected
        obtain ⟨earlier, eq, all⟩ := ih proof
        exact ⟨first :: earlier, by simp only [List.cons_append, ← eq],
          List.forall_mem_cons.mpr ⟨rejected, all⟩⟩
      · contradiction

/-- A guard known to fail on odd inputs and otherwise left to the caller. -/
def evenOnly : Probe Nat where
  actual := fun n => if n % 2 = 0 then [n, n] else []
  inspect := fun n => if n % 2 = 0 then none else some []
  covers := by
    intro n xs seen
    by_cases even : n % 2 = 0 <;> simp [even] at seen ⊢

def emitTwice : Clause Nat Nat :=
  ⟨[], .effect (fun n w => (n + 1, w + 1)) (.choice .done .done)⟩

def guarded : Clause Nat Nat := ⟨[evenOnly], .commit .done⟩

theorem repeated_answers_one_effect :
    run (resume [guarded, emitTwice] (inspect [guarded, emitTwice] 3)) 3 0 =
      ([4, 4], 1) := by rfl

theorem rejecting_unknown_loses_a_cut :
    inspect [guarded, emitTwice] 2 = .unknown ∧
    run (alternatives [guarded, emitTwice]) 2 0 ≠ run emitTwice.original 2 0 := by
  exact ⟨rfl, by decide +kernel⟩

theorem nested_last_does_not_transfer :
    inspect [emitTwice] 2 = .last emitTwice ∧
    inspect [guarded, emitTwice] 2 ≠ .last emitTwice := by
  exact ⟨rfl, fun h => by change Decision.unknown = Decision.last emitTwice at h; contradiction⟩

theorem skipping_a_failed_effect_changes_the_world :
    run (.choice (.effect (fun n w => (n, w + 1)) .fail) emitTwice.original) 3 0 ≠
      run emitTwice.original 3 0 := by decide +kernel

end Mettapedia.Machines.RejectingPrefixes
