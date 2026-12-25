module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.BranchSimulation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.ClausesWithControl

/-!
# Compiled clauses go on for Prolog's search, in time

`ClausesWithControl` shows that clauses with control, run as compiled equations, give their caller
what Prolog's search gives. Here the same is a simulation with credit, so it can be composed with
others: with machines that keep their data in other ways, and with changes of the machine in the
middle of a run.

## What is proved

* `equations_simulate`: the search with tasks simulates Prolog's search without names.
* `equations_go_on_for_prolog`: the machine on a stack goes on for Prolog's search on the tree, from
  the start of every query. It is slower by at most the factor four.

## What is assumed

All code is code of value `true`, as the code of clauses is (`compile_clausal`).

## What is not covered

What one step of either machine costs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies

namespace ISOProlog.ClausesWithControl

open Mettapedia.GSLT.LanguageDef.DefunctionalizedEquationBodies (TemplateLanguage StoreAlgebra)
open Search.Commitment
open ClausesAsEquations (Truth)
open Mettapedia.Machines.CreditSimulation (Machine Simulates GoesOnFor)

variable {Term Store Rel Op ε : Type}

/-- What the machine shows, without the values that are returned: the stores of the answers, and the
error. -/
def storesOnly (shown : List (Term × Store) × Option ε) : List Store × Option ε :=
  (shown.1.map Prod.snd, shown.2)

variable {L : TemplateLanguage Term} (S : StoreAlgebra Term Store Op)

/-- A step that is about to be made and is no step of Prolog's search has to be paid for. -/
def owed (W : World L Store Rel Op ε (Code L Rel Op))
    (v : Seen (Task L Rel Op Store) (Term × Store) ε) : ℕ :=
  match v.waiting with
  | .inr t :: _ => if t.steps S (W.errors (v.found.map Prod.snd)) = 0 then 1 else 0
  | _ => 0

theorem owed_le (W : World L Store Rel Op ε (Code L Rel Op))
    (v : Seen (Task L Rel Op Store) (Term × Store) ε) : owed S W v ≤ 1 := by
  simp only [owed]
  split
  · split <;> omega
  · exact Nat.zero_le 1

variable {S} [Inhabited Term] [DecidableEq Rel]

/-- **Compiled clauses with control simulate Prolog's search.** Only the return of `true` to a `let`
is no step of the search, and never twice in a row. -/
theorem equations_simulate (T : Truth L S) {W : World L Store Rel Op ε (Code L Rel Op)}
    (program : W.All (Code.HereClausal T)) :
    Simulates ((searchMachine (equationRules L S W)).watch storesOnly)
      (searchMachine (prologRules L S W.clauses)) 2 fun k v w =>
        (∀ t, .inr t ∈ v.waiting → t.All (Code.HereClausal T)) ∧
          v.map (reading L) Prod.snd = w ∧ owed S W v ≤ k where
  seen := by
    rintro k v _ ⟨-, rfl, -⟩
    rfl
  next := by
    rintro k ⟨found, waiting, raised⟩ _ v' ⟨clausal, rfl, enough⟩ one
    rcases waiting with _ | ⟨a | t, rest⟩
    · simp [Machine.watch, searchMachine] at one
    · have moved : (⟨found ++ [a], rest, raised⟩ : Seen (Task L Rel Op Store) (Term × Store) ε) =
          v' := by simpa [Machine.watch, searchMachine, viewStep] using one
      subst moved
      refine ⟨1, _, 1, by rw [Machine.run_one]; rfl,
        ⟨fun t member => clausal t (List.mem_cons_of_mem _ member), ?_, owed_le S W _⟩, by omega⟩
      simp [Seen.map, viewStep]
    · have moved : viewStep (equationRules L S W) ⟨found, .inr t :: rest, raised⟩ = v' := by
        simpa [Machine.watch, searchMachine] using one
      subst moved
      have front := clausal t (List.mem_cons_self ..)
      have kept := all_viewStep (P := Task.All (Code.HereClausal T)) Task.all_rename
        (rules := equationRules L S W) ⟨found, .inr t :: rest, raised⟩
        (fun t all => runCode_all (program _) _ _ _ all.returns _ _ all.code all.later) clausal
      have same : (viewStep (equationRules L S W) ⟨found, .inr t :: rest, raised⟩).map
          (reading L) Prod.snd = (viewStep (prologRules L S W.clauses))^[t.steps S
            (W.errors (found.map Prod.snd))]
          (Seen.map (reading L) Prod.snd ⟨found, .inr t :: rest, raised⟩) :=
        runCode_simulates T (E := W.program (found.map Prod.snd))
          (R := W.errors (found.map Prod.snd)) (rules := prologRules L S W.clauses) rfl raised rest
          t.frame t.store t.returns front.returns t.code t.cutTo t.later front.code front.later
      obtain ⟨m, less, ran, moves⟩ := searchMachine_run (prologRules L S W.clauses)
        (t.steps S (W.errors (found.map Prod.snd)))
        (Seen.map (reading L) Prod.snd ⟨found, .inr t :: rest, raised⟩)
      rw [← same] at ran
      refine ⟨m, _, _, ran, ⟨kept, rfl, le_rfl⟩, ?_⟩
      rcases Nat.eq_zero_or_pos (t.steps S (W.errors (found.map Prod.snd))) with free | busy
      · have due : owed S W ⟨found, .inr t :: rest, raised⟩ = 1 := by simp only [owed, free, ite_true]
        obtain ⟨t', next, runs, clausal'⟩ := runCode_free (W.program (found.map Prod.snd))
          (W.errors (found.map Prod.snd)) t.frame t.store t.returns front.returns t.code t.cutTo
          t.later front.code front.later free
        have goes : viewStep (equationRules L S W) ⟨found, .inr t :: rest, raised⟩ =
            ⟨found, .inr t' :: rest, raised⟩ := by
          change Seen.act found raised rest (runCode L S _ _ t.frame t.store t.returns t.code t.cutTo
            t.later) = _
          rw [next]
          rfl
        have pays := Code.steps_pos S (W.errors (found.map Prod.snd)) t'.frame t'.store t'.returns
          t'.code runs clausal' t'.cutTo t'.later
        have none_due : owed S W ⟨found, .inr t' :: rest, raised⟩ = 0 := by
          simp only [owed, Task.steps, Nat.pos_iff_ne_zero.mp pays, ite_false]
        rw [goes, none_due]
        omega
      · have some_step := moves (by simp [Seen.map]) busy
        have small := owed_le S W (viewStep (equationRules L S W) ⟨found, .inr t :: rest, raised⟩)
        omega
  stop := by
    rintro k ⟨found, waiting, raised⟩ _ ⟨-, rfl, -⟩ stopped
    refine ⟨0, _, rfl, ?_, rfl⟩
    rcases waiting with _ | ⟨x, rest⟩
    · rfl
    · simp [Machine.watch, searchMachine] at stopped

/-- A task goes on for a branch of Prolog's search in the search without names as well as at the
start of a query. -/
theorem tasks_go_on_for_prolog (T : Truth L S) {W : World L Store Rel Op ε (Code L Rel Op)}
    (program : W.All (Code.HereClausal T)) {q : Query Term Store (Code L Rel Op)}
    (query : q.body.Clausal T) :
    GoesOnFor ((searchMachine (equationRules L S W)).watch storesOnly)
      (progressMachine addresses (prologRules L S W.clauses)) 2 1
      (heights.view (equationStart q : EquationState L Rel Op Store ε).search)
      (prologStart q.clauses) := by
  have search : GoesOnFor ((searchMachine (equationRules L S W)).watch storesOnly)
      (searchMachine (prologRules L S W.clauses)) 2 1
      (heights.view (equationStart q : EquationState L Rel Op Store ε).search)
      (seen (equationStart q)) := by
    refine (equations_simulate T program).goesOnFor ⟨fun t member => ?_, rfl, owed_le S W _⟩
    have sound := sound_start (ε := ε) T query
    simp only [equationStart, Stack.search, tagged, Naming.view, Naming.viewPending, List.map_nil,
      List.length_nil, renameItem_inr, List.mem_singleton, Sum.inr.injEq] at member
    rw [member]
    exact (Task.all_rename _ _).mpr (sound.clausal _ (List.mem_singleton.mpr rfl))
  have names : GoesOnFor (searchMachine (prologRules L S W.clauses))
      (progressMachine addresses (prologRules L S W.clauses)) 1 0
      (seen (equationStart q : EquationState L Rel Op Store ε)) (prologStart q.clauses) :=
    (search_simulates_progress addresses_lawful (prologRules_natural W.clauses)
      (addresses_keep (prologRules_natural W.clauses))).goesOnFor
      ⟨apart_prologStart q.clauses, (seen_start q).symm⟩
  exact search.trans names

/-- **Compiled clauses with control go on for Prolog's search**, on a stack of branches. -/
theorem equations_go_on_for_prolog (T : Truth L S)
    {W : World L Store Rel Op ε (Code L Rel Op)} (program : W.All (Code.HereClausal T))
    {q : Query Term Store (Code L Rel Op)} (query : q.body.Clausal T) :
    GoesOnFor ((stackMachine (equationRules L S W)).watch storesOnly)
      (progressMachine addresses (prologRules L S W.clauses)) 4 2 (equationStart q)
      (prologStart q.clauses) := by
  have stack : GoesOnFor (stackMachine (equationRules L S W)) (searchMachine (equationRules L S W))
      2 0 (equationStart q : EquationState L Rel Op Store ε)
      (heights.view (equationStart q).search) :=
    (stack_simulates (equationRules_natural W) (equationRules_nesting W)).goesOnFor
      ⟨(sound_start (ε := ε) T query).nested, rfl, by simp [equationStart, dead]⟩
  exact (stack.watch storesOnly).trans (tasks_go_on_for_prolog T program query)

/-! ## Axioms -/

#print axioms equations_simulate
#print axioms tasks_go_on_for_prolog
#print axioms equations_go_on_for_prolog

end ISOProlog.ClausesWithControl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies
