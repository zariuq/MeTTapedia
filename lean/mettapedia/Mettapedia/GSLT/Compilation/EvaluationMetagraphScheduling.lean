module

public import Mettapedia.GSLT.Compilation.EvaluationMetagraphRuns

/-! # Universal eventual observations under interleaved root firings

A physical firing at another root preserves the entire value at the observed
root. An unrestricted scheduler can nevertheless keep choosing such firings.
Local must-reachability lifts exactly when no pre-hit reachable world starts an
infinite sequence of foreign firings. No bound on a finite delay is required.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositionedEvaluation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Control.AuthoredEvaluation (Machine SourceStep)
open EvaluationMetagraphValues (tree tree_injective)
open InevitableObservation (Inevitable before)
variable {O : Type} [DecidableEq O] (m : Machine) (env : RelationEnv)

/-- A different occurrence can fire even if its value or its heap node
is shared with the observed occurrence. The firing supplies the root identity. -/
def foreignStep (o : O) (w v : World O) : Prop := ∃ q, q ≠ o ∧ rootStep m env q w v

theorem foreign_read {o : O} {w v : World O} (h : foreignStep m env o w v) : v.sees o = w.sees o := by
  obtain ⟨q,apart,p,move⟩ := h
  exact (other_roots m.spec.declaration move).2 o apart.symm

private theorem goal_iff {o : O} {w : World O} {s : Pattern} (P : Pattern → Prop)
    (view : w.sees o = some (tree s)) : atRoot o P w ↔ P s := by
  refine ⟨?_,fun hit => ⟨s,view,hit⟩⟩
  rintro ⟨t,view',hit⟩
  exact tree_injective (Option.some.inj (view'.symm.trans view)) ▸ hit

/-- All prefixes and delays here are on a single physical execution. The
restriction to times before the first hit allows arbitrary subsequent behavior. -/
def NoForeignDivergence (o : O) (P : Pattern → Prop) (w : World O) : Prop :=
  ∀ v, Relation.ReflTransGen (before (worldStep m env) (atRoot o P)) w v → ¬atRoot o P v →
    ¬ ∃ path : Nat → World O, path 0 = v ∧ ∀ n, foreignStep m env o (path n) (path (n+1))

private theorem source_of_world {o : O} {P : Pattern → Prop} {w : World O}
    (must : Inevitable (worldStep m env) (atRoot o P) w) {s : Pattern} (view : w.sees o = some (tree s)) :
    Inevitable (SourceStep env m.language m.spec) P s := by
  induction must generalizing s with
  | hit satisfied => exact .hit ((goal_iff P view).mp satisfied)
  | @progress w enabled _ ih =>
    by_cases active : ∃ t, SourceStep env m.language m.spec s t
    · refine .progress active fun t e => ?_
      obtain ⟨v,fired,get⟩ := realize m env view e
      exact ih v ⟨o,fired⟩ get
    · obtain ⟨v,q,fired⟩ := enabled
      by_cases same : q = o
      · subst q
        obtain ⟨t,e,_⟩ := read_step m env view fired
        exact (active ⟨t,e⟩).elim
      · exact ih v ⟨q,fired⟩ ((foreign_read m env ⟨q,same,fired⟩).trans view)

private theorem foreign_of_world {o : O} {P : Pattern → Prop} {w : World O}
    (must : Inevitable (worldStep m env) (atRoot o P) w) : NoForeignDivergence m env o P w := by
  rintro v reach unhit ⟨path,init,edges⟩
  have mustV : Inevitable (worldStep m env) (atRoot o P) v := by
    clear unhit init
    induction reach with
    | refl => exact must
    | tail _ e ih => exact InevitableObservation.next ih e
  apply (InevitableObservation.maximal_runs_iff _ |>.mp mustV).1
  refine ⟨path,init,fun n => ⟨?_,?_⟩⟩
  · have read (k : Nat) : (path k).sees o = v.sees o := by
      induction k with
      | zero => rw [init]
      | succ k ih => exact (foreign_read m env (edges k)).trans ih
    rintro ⟨s,get,hit⟩
    exact unhit ⟨s,(read n).symm.trans get,hit⟩
  · obtain ⟨q,_,move⟩ := edges n
    exact ⟨q,move⟩

private theorem world_of_source {o : O} {P : Pattern → Prop} {initial : World O} {s : Pattern}
    (finiteDelay : NoForeignDivergence m env o P initial)
    (must : Inevitable (SourceStep env m.language m.spec) P s) :
    ∀ w, Relation.ReflTransGen (before (worldStep m env) (atRoot o P)) initial w →
      w.sees o = some (tree s) → Inevitable (worldStep m env) (atRoot o P) w := by
  induction must with
  | hit hit => exact fun _ _ view => .hit ⟨_,view,hit⟩
  | @progress s active _ own =>
    intro w reach view
    by_cases hit : P s
    · exact .hit ⟨s,view,hit⟩
    have access : Acc (fun y x => foreignStep m env o x y) w :=
      Classical.byContradiction fun failed =>
        finiteDelay w reach (fun h => hit ((goal_iff P view).mp h)) (not_acc_iff_exists_descending_chain.mp failed)
    induction access with
    | intro w _ delayed =>
      have miss : ¬atRoot o P w := fun h => hit ((goal_iff P view).mp h)
      obtain ⟨t,localMove⟩ := active
      obtain ⟨v,fire,_⟩ := realize m env view localMove
      refine .progress ⟨v,o,fire⟩ ?_
      rintro v ⟨q,fire⟩
      have reach' := reach.tail (show before (worldStep m env) (atRoot o P) w v from ⟨miss,q,fire⟩)
      by_cases same : q = o
      · subst q
        obtain ⟨t,e,get⟩ := read_step m env view fire
        exact own t e v reach' get
      · have other : foreignStep m env o w v := ⟨q,same,fire⟩
        exact delayed v other reach' ((foreign_read m env other).trans view)

/-- Exact transfer of an eventual observation to *all* global maximal
executions. This characterizes the unconstrained interleaving relation. -/
theorem world_must_iff {o : O} {w : World O} {s : Pattern} (view : w.sees o = some (tree s)) (P : Pattern → Prop) :
    Inevitable (worldStep m env) (atRoot o P) w ↔
      Inevitable (SourceStep env m.language m.spec) P s ∧ NoForeignDivergence m env o P w :=
  ⟨fun h => ⟨source_of_world m env h view, foreign_of_world m env h⟩,
   fun ⟨must,delay⟩ => world_of_source m env delay must w .refl view⟩

/-- Along a particular physical run, recurring selections of this root suffice.
Other physical runs need not satisfy the same scheduling restriction. -/
theorem recurring_selection_hits {o : O} {P : Pattern → Prop} (path : Nat → World O) (which : Nat → O)
    (edges : ∀ n, rootStep m env (which n) (path n) (path (n+1)))
    (recurs : ∀ n, ∃ d, which (n+d) = o) {s : Pattern} (must : Inevitable (SourceStep env m.language m.spec) P s)
    (view : (path 0).sees o = some (tree s)) : ∃ n, atRoot o P (path n) := by
  classical
  suffices advance : ∀ n, (path n).sees o = some (tree s) → ∃ j, atRoot o P (path j) from advance 0 view
  clear view
  induction must with
  | hit h => exact fun n get => ⟨n,_,get,h⟩
  | @progress s _ _ smaller =>
    intro n get
    let d := Nat.find (recurs n)
    have selected : which (n+d) = o := Nat.find_spec (recurs n)
    have stable (j : Nat) (le : j ≤ d) : (path (n+j)).sees o = (path n).sees o := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have foreign : which (n+j) ≠ o := Nat.find_min (recurs n) (show j < d by omega)
        exact (foreign_read m env ⟨_,foreign,edges (n+j)⟩).trans (ih (by omega))
    obtain ⟨t,took,read⟩ := read_step m env ((stable d le_rfl).trans get) (selected ▸ edges (n+d))
    exact smaller t took (n+d+1) read

end Mettapedia.GSLT.Compilation.PositionedEvaluation
