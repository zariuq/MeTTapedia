module

public import Mettapedia.GSLT.Compilation.DemandPremises
public import Mettapedia.GSLT.Compilation.DemandRunner
public import Mettapedia.GSLT.Compilation.Uniform.EquationRules

/-!
# Running a compiled language

The compiler and the reference runner share the same computed clauses.
The runner uses the compiler's premise relation and the same selected move
relations. A refusal from the compiler is returned to the caller.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.CompiledDemandRunner

open Mettapedia.GSLT.Compilation.Uniform
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation (Clause Moves runRules)
open Mettapedia.GSLT.Compilation.Uniform.DemandRules (Refusal premiseRelations)
open Mettapedia.GSLT.Compilation.DemandCompletion (RunResult)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)

/-- Run one demanded move query on the exact clauses used by the public
compiler. The table retains a continuation when more fuel is needed. -/
def run (relEnv : RelationEnv) (language : LanguageDef.Source) (supply : List String)
    (input : Expr) (fuel : ℕ) : Except Refusal (RunResult × List Expr) :=
  let canonical := language.eraseBinderMetadata
  (EquationRules.clausesOf canonical supply).map fun program =>
    let table := DemandRunner.runQuery (DemandPremises.source relEnv canonical)
      program EquationRules.moves input fuel
    (table, DemandRunner.outputs EquationRules.moves input table.rows)

theorem run_iff {language : LanguageDef.Source} {supply : List String} {program : List Clause}
    (computed : EquationRules.clausesOf language.eraseBinderMetadata supply = .ok program)
    (relEnv : RelationEnv) (input output : Expr) :
    EquationRules.compile language supply = .ok (runRules program EquationRules.moves) ∧
      ((∃ fuel table answers, run relEnv language supply input fuel = .ok (table, answers) ∧ output ∈ answers) ↔
        Moves (premiseRelations relEnv language.eraseBinderMetadata) program EquationRules.moves input output) := by
  refine ⟨by simp [EquationRules.compile_eq, computed, Except.map], ?_⟩
  have exactMoves := DemandRunner.moves_iff (DemandPremises.source relEnv language.eraseBinderMetadata)
    (EquationRules.clausesOf_spec computed).2.2.2 EquationRules.moves input output
  constructor
  · rintro ⟨fuel, table, answers, returned, member⟩
    simp only [run, computed, Except.map, Except.ok.injEq, Prod.mk.injEq] at returned
    exact exactMoves.mp ⟨fuel, by
      unfold DemandRunner.successors
      rw [returned.2]
      exact member⟩
  · intro moved
    obtain ⟨fuel, member⟩ := exactMoves.mpr moved
    exact ⟨fuel, _, _, by rw [run, computed]; rfl, member⟩

end Mettapedia.GSLT.Compilation.CompiledDemandRunner
