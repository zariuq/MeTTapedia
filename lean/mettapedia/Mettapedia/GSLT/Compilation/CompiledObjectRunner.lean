module

public import Mettapedia.GSLT.Core.PrefixVerdicts
public import Mettapedia.GSLT.Compilation.CompiledDemandRunner
public import Mettapedia.GSLT.Compilation.DemandFrontier
public import Mettapedia.GSLT.Compilation.CompiledMoveObservations

/-! # Executing a sorted object query on stored compiled clauses

One fuel bound controls the demand computation for each move. A second
bounds the number of committed object moves explored. A target already
listed is witnessed even when more answers are pending. Exclusion requires
a completed move query for every visited row and closure under its answers.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.CompiledObjectRunner
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm objectGSLT objectEquations collectionFreeContexts)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.Uniform
open DemandTransformation (Clause Moves)
open EquationRules (moves)
open CompiledMoveObservations.Language (row)
open CompiledGSLT (RunsAsSortedGSLT)

def ObjectReaches (env : RelationEnv) (canonical : LanguageDef.Source) (bound : List TypeExpr) (type : TypeExpr)
    (s t : ObjectTerm canonical bound type) : Prop :=
  ∃ u, Relation.ReflTransGen (objectGSLT (engineBasePremises env) canonical bound type).Step s u ∧
    (objectEquations (engineBasePremises env) canonical bound type).r u t

def frontier (env : RelationEnv) (canonical : LanguageDef.Source) (program : List Clause) (input : Expr)
    (fuel depth : Nat) : List Expr :=
  DemandReachability.explore (DemandPremises.source env canonical) program moves fuel input depth

def classify (env : RelationEnv) (canonical : LanguageDef.Source) (program : List Clause) (input target : Expr)
    (fuel depth : Nat) : PrefixVerdicts.Verdict :=
  let states := frontier env canonical program input fuel depth
  if target ∈ states then .yes
  else if DemandReachability.graphClosed (DemandPremises.source env canonical) program moves fuel states then .no
  else .pending

theorem classify_reached_iff_mem (env : RelationEnv) (canonical : LanguageDef.Source) (program : List Clause)
    (input target : Expr) (fuel depth : Nat) :
    classify env canonical program input target fuel depth = .yes ↔ target ∈ frontier env canonical program input fuel depth := by
  by_cases seen : target ∈ frontier env canonical program input fuel depth
  · simp [classify,seen]
  · simp only [classify,seen,↓reduceIte]
    split <;> simp

variable {env : RelationEnv} {authored canonical : LanguageDef.Source} {supply : List String} {type : TypeExpr}
variable {program : List Clause} {bound : List TypeExpr}
variable (verified : RunsAsSortedGSLT env authored canonical type supply) (stored : EquationRules.clausesOf canonical supply = .ok program)
variable (context : bound ∈ collectionFreeContexts FreeTypeContext.empty)

include verified stored context
private theorem objects :
    (∀ (s : ObjectTerm canonical bound type) (out : Expr),
      Moves (DemandRules.premiseRelations env canonical) program moves (row canonical bound type s) out ↔
        ∃ t, out = row canonical bound type t ∧ TypedEquations.ObjectMove env canonical bound type s t) ∧
    (∀ s t : ObjectTerm canonical bound type,
      Relation.ReflTransGen (Moves (DemandRules.premiseRelations env canonical) program moves)
        (row canonical bound type s) (row canonical bound type t) ↔ ObjectReaches env canonical bound type s t) := by
  obtain ⟨p,emitted,_,semantics⟩ := verified
  obtain rfl : p = program := Except.ok.inj (emitted.symm.trans stored)
  exact ⟨(semantics context).1,(semantics context).2.1⟩

theorem successors_iff (s : ObjectTerm canonical bound type) (out : Expr) :
    (∃ fuel, out ∈ DemandRunner.successors (DemandPremises.source env canonical) program moves (row canonical bound type s) fuel) ↔
      ∃ t, out = row canonical bound type t ∧ TypedEquations.ObjectMove env canonical bound type s t :=
  (DemandRunner.moves_iff _ (EquationRules.clausesOf_spec stored).2.2.2 ..).trans ((objects verified stored context).1 s out)

theorem completed_successors_iff (s : ObjectTerm canonical bound type) (out : Expr) {fuel : Nat} {table : List Expr}
    (complete : DemandRunner.runQuery (DemandPremises.source env canonical) program moves (row canonical bound type s) fuel = .complete table) :
    out ∈ DemandRunner.outputs moves (row canonical bound type s) table ↔
      ∃ t, out = row canonical bound type t ∧ TypedEquations.ObjectMove env canonical bound type s t :=
  (DemandRunner.completed_moves_iff _ (EquationRules.clausesOf_spec stored).2.2.2 complete).trans
    ((objects verified stored context).1 s out)

theorem authored_run_iff (canonicalIs : authored.eraseBinderMetadata = canonical) (s : ObjectTerm canonical bound type) (out : Expr) :
    (∃ fuel table answers, CompiledDemandRunner.run env authored supply (row canonical bound type s) fuel = .ok (table,answers) ∧
      out ∈ answers) ↔ ∃ t, out = row canonical bound type t ∧ TypedEquations.ObjectMove env canonical bound type s t := by
  subst canonical
  exact (CompiledDemandRunner.run_iff stored env _ out).2.trans ((objects verified stored context).1 s out)

/-- Even a partial frontier contains only rows of typed objects reached
from this same source by a finite sequence of object moves. -/
theorem frontier_typed (s : ObjectTerm canonical bound type) {out : Expr} {fuel depth : Nat}
    (seen : out ∈ frontier env canonical program (row canonical bound type s) fuel depth) :
    ∃ t, out = row canonical bound type t ∧ Relation.ReflTransGen (TypedEquations.ObjectMove env canonical bound type) s t :=
  RunsAsSortedGSLT.reached_rows (objects verified stored context).1
    (DemandReachability.explore_sound _ (EquationRules.clausesOf_spec stored).2.2.2 _ _ _ _ _ seen)

theorem reach_iff (s t : ObjectTerm canonical bound type) :
    (∃ depth fuel, row canonical bound type t ∈ frontier env canonical program (row canonical bound type s) fuel depth) ↔
      ObjectReaches env canonical bound type s t :=
  (DemandReachability.explore_iff _ (EquationRules.clausesOf_spec stored).2.2.2 ..).trans ((objects verified stored context).2 s t)

theorem reached_iff (s t : ObjectTerm canonical bound type) :
    (∃ depth fuel, classify env canonical program (row canonical bound type s) (row canonical bound type t) fuel depth = .yes) ↔
      ObjectReaches env canonical bound type s t := by
  simp only [classify_reached_iff_mem]
  exact reach_iff verified stored context s t

omit verified stored context in
private theorem retain {input endpoint : Expr} {fuel depth later : Nat}
    (seen : endpoint ∈ frontier env canonical program input fuel depth) (le : depth ≤ later) :
    endpoint ∈ frontier env canonical program input fuel later := by
  induction later, le using Nat.le_induction with
  | base => exact seen
  | succ later _ ih =>
    simp only [frontier,DemandReachability.explore,List.mem_eraseDups,List.mem_append]
    exact .inl ih

omit verified stored context in
/-- A positive answer at any pair of budgets is eventually present at
every larger diagonal budget for the same provider. -/
theorem found_on_diagonal (env : RelationEnv) (canonical : LanguageDef.Source) (program : List Clause)
    (moded : ∀ c ∈ program, DemandTransformation.Moded c) (input goal : Expr) {fuel depth : Nat}
    (found : classify env canonical program input goal fuel depth = .yes) :
    ∃ k, ∀ n ≥ k, classify env canonical program input goal n n = .yes := by
  have seen := (classify_reached_iff_mem ..).mp found
  have path := DemandReachability.explore_sound (DemandPremises.source env canonical) moded moves fuel input depth goal seen
  obtain ⟨steps,work,stable⟩ := DemandReachability.explore_eventual (DemandPremises.source env canonical) moded moves path
  exact ⟨max steps work,fun n le => (classify_reached_iff_mem ..).mpr
    (retain (stable n ((Nat.le_max_right ..).trans le)) ((Nat.le_max_left ..).trans le))⟩

/-- Raising both bounds together is a single fair schedule for positive
reachability. Every sufficiently large common budget then reports the target. -/
theorem diagonal_iff (s t : ObjectTerm canonical bound type) :
    ObjectReaches env canonical bound type s t ↔ ∃ k, ∀ n ≥ k,
      classify env canonical program (row canonical bound type s) (row canonical bound type t) n n = .yes := by
  constructor
  · intro reaches
    obtain ⟨depth,fuel,stable⟩ := DemandReachability.explore_eventual (DemandPremises.source env canonical)
      (EquationRules.clausesOf_spec stored).2.2.2 moves (((objects verified stored context).2 s t).mpr reaches)
    refine ⟨max depth fuel,fun n bound => (classify_reached_iff_mem ..).mpr ?_⟩
    exact retain (stable n ((Nat.le_max_right ..).trans bound)) ((Nat.le_max_left ..).trans bound)
  · rintro ⟨k,settled⟩
    exact (reached_iff verified stored context s t).mp ⟨k,k,settled k le_rfl⟩

theorem closed_frontier_iff (s t : ObjectTerm canonical bound type) (fuel depth : Nat)
    (closed : DemandReachability.graphClosed (DemandPremises.source env canonical) program moves fuel
      (frontier env canonical program (row canonical bound type s) fuel depth) = true) :
    row canonical bound type t ∈ frontier env canonical program (row canonical bound type s) fuel depth ↔
      ObjectReaches env canonical bound type s t :=
  (DemandReachability.closed_explore_iff _ (EquationRules.clausesOf_spec stored).2.2.2 _ _ _ _ _ closed).trans
    ((objects verified stored context).2 s t)

theorem excluded_sound (s t : ObjectTerm canonical bound type) (fuel depth : Nat)
    (excluded : classify env canonical program (row canonical bound type s) (row canonical bound type t) fuel depth = .no) :
    ¬ ObjectReaches env canonical bound type s t := by
  simp only [classify] at excluded
  split at excluded
  · contradiction
  · rename_i missing
    split at excluded
    · rename_i closed
      exact fun yes => missing ((closed_frontier_iff verified stored context s t fuel depth closed).mpr yes)
    · contradiction

/-- A closed frontier decides both polarities on the source objects. -/
theorem closed_exclusion_iff (s t : ObjectTerm canonical bound type) (fuel depth : Nat)
    (closed : DemandReachability.graphClosed (DemandPremises.source env canonical) program moves fuel
      (frontier env canonical program (row canonical bound type s) fuel depth) = true) :
    classify env canonical program (row canonical bound type s) (row canonical bound type t) fuel depth = .no ↔
      ¬ ObjectReaches env canonical bound type s t := by
  refine ⟨excluded_sound verified stored context s t fuel depth,?_⟩
  intro no
  have absent := mt (closed_frontier_iff verified stored context s t fuel depth closed).mp no
  simp [classify,absent,closed]

end Mettapedia.GSLT.Compilation.CompiledObjectRunner
