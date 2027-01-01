module

public import Mettapedia.GSLT.Parsing.ScopedGrammarMachine

/-!
# Execution and reflection at named grammar sections

A document may contain any interleaving of section boundaries,
declarations and file changes. Both readings return the same first
fault or the same visible grammar together with all saved grammars.
The log representation itself stays private to the updater.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ScopedGrammar

variable {N P S : Type}

def execute (step : S → Event N P → Except (Fault N) S) :
    S → List (Event N P) → Except (Fault N) S
  | s,[] => .ok s
  | s,e :: rest =>
    match step s e with
    | .error fault => .error fault
    | .ok next => execute step next rest

theorem append (step : S → Event N P → Except (Fault N) S) (s : S)
    (xs ys : List (Event N P)) :
    execute step s (xs ++ ys) =
      match execute step s xs with
      | .error fault => .error fault
      | .ok next => execute step next ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    rw [List.cons_append,execute,execute]
    cases step s e with
    | error => rfl
    | ok => exact ih _

variable [DecidableEq N]

abbrev run (g : Limits) := execute (Machine.next (N := N) (P := P) g)
abbrev reference (g : Limits) := execute (Snapshot.next (N := N) (P := P) g)

theorem exact_result (g : Limits) (s : Machine N P) (events : List (Event N P)) :
    (run g s events).map Machine.view = reference g s.view events := by
  unfold run reference
  induction events generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [execute,execute,← Machine.view_next]
    cases Machine.next g s e with
    | error => rfl
    | ok => exact ih _

variable {g : Limits} {s : Machine N P} {events : List (Event N P)}

theorem accepted_iff {after : Snapshot N P} :
    reference g s.view events = .ok after ↔
      ∃ result, run g s events = .ok result ∧ result.view = after := by
  rw [← exact_result]
  cases run g s events <;> simp [Except.map]

theorem refused_iff {fault : Fault N} :
    run g s events = .error fault ↔ reference g s.view events = .error fault := by
  rw [← exact_result]
  cases run g s events <;> simp [Except.map]

theorem named {n expected : N} {t : Stacks N P} {old : Patch N}
    {rest : List (N × Patch N)} (wrong : expected ≠ n) (more : List (Event N P)) :
    run g ⟨t,(expected,old) :: rest⟩ (.leave n :: more) = .error (.wrongEnd expected n) := by
  simp [run,execute,Machine.next,Machine.close,wrong,Except.map]

theorem no_open (g : Limits) (t : Stacks N P) (n : N) (more : List (Event N P)) :
    run g ⟨t,[]⟩ (.leave n :: more) = .error (.noSection n) := rfl

theorem refused_declaration {d : Declaration N P} {e : Fault N}
    (bad : error g s.current.observe d = some e) (more : List (Event N P)) :
    run g s (.add d :: more) = .error e := by
  rw [run,execute,Machine.next,bad]

theorem file (g : Limits) (s : Machine N P) (more : List (Event N P)) :
    run g s (.newFile :: more) = run g ⟨s.current,[]⟩ more := rfl

theorem declared {d : Declaration N P} (good : error g s.current.observe d = none)
    (more : List (Event N P)) :
    run g s (.add d :: more) = run g (s.add d) more := by
  rw [run,execute,Machine.next,good]

/-- Two concrete log histories with the same snapshot are
interchangeable for every suffix, including a sequence of Ends. -/
theorem continuation {t : Machine N P} (same : s.view = t.view) (g : Limits)
    (more : List (Event N P)) :
    (run g s more).map Machine.view = (run g t more).map Machine.view := by
  rw [exact_result,same,exact_result]

end Mettapedia.GSLT.Parsing.ScopedGrammar
