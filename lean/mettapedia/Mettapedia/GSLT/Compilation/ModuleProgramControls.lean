module

public import Mettapedia.GSLT.Compilation.ModuleReachability
public import Mettapedia.GSLT.Compilation.CompiledObjectRunnerControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-! # Admitting and running the retry process from its source file

The independent five-row presentation fixes the expected transitions.
Only the enclosing theory's qualified display name is supplied by the
module loader. The same compiled value answers all three queries.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.ModuleProgramControls

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

section
#module_file "../../../../../metta/gslt/examples/RetryProcess.module"
end

def state : TypeExpr := .base "State"
def program := ModuleProgram.compileAt RetryProcess.library RetryProcess.module state []
def node (s : String) : Pattern := .apply s []

theorem source_is_five_rows : RetryProcess.language.toOption =
    some {FiniteInference.RetryProcess.language with name := "RetryProcess.Machine"} := by decide +kernel

theorem admitted : program.isOk = true := by decide +kernel

def answers := program.toOption.map fun p =>
  (p.reach RelationEnv.empty [] (node "Retry") (node "Arrived") 8 1,
   p.reach RelationEnv.empty [] (node "Trap") (node "Arrived") 8 0,
   p.reach RelationEnv.empty [] (node "Trap") (node "Arrived") 0 0)

open Mettapedia.GSLT.Compilation.Uniform

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- Identify the emitted clauses once, so the library and authored entry
share a single checked execution of the three query controls. -/
private theorem same_queries :
    answers = some (CompiledObjectRunner.Controls.Retry.check 0 1 8 1,
      CompiledObjectRunner.Controls.Retry.check 2 1 8 0,
      CompiledObjectRunner.Controls.Retry.check 2 1 0 0) := by
  have yes := admitted
  unfold answers
  cases h : program with
  | error e => rw [h] at yes; cases yes
  | ok p =>
    obtain ⟨reading,_,stored⟩ := (ModuleProgram.compileAt_iff ..).mp h
    obtain ⟨total,_,_⟩ := (ModuleProgram.read_iff ..).mp reading
    let language := FiniteInference.RetryProcess.language
    have lang : p.entry.language = {language with name := "RetryProcess.Machine"} := by
      have actual := source_is_five_rows
      change ((LanguageDef.ModuleSource.elaborateWithLogic RetryProcess.library RetryProcess.module).map Sigma.fst).toOption = _ at actual
      rw [total] at actual
      exact Option.some.inj actual
    have canonical : p.entry.language.eraseBinderMetadata = {language with name := "RetryProcess.Machine"} := by
      rw [lang]; rfl
    rw [canonical] at stored
    have same : p.clauses = CompiledObjectRunner.Controls.Retry.program :=
      Except.ok.inj (stored.symm.trans CompiledObjectRunner.Controls.Retry.stored)
    simp only [Except.toOption, Option.map, ModuleProgram.Output.reach,canonical,same]
    rfl

theorem answers_from_source : answers = some (.yes,.no,.pending) := by
  obtain ⟨pending,_,excludes,hit⟩ := CompiledObjectRunner.Controls.Retry.finite_controls
  rw [same_queries,hit,excludes,pending]

end Mettapedia.GSLT.Compilation.ModuleProgramControls
