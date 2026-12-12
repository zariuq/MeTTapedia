module

public import Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus
public import Mettapedia.GSLT.Corpus.PythonSemantics
public import Mettapedia.GSLT.Corpus.Radix16
public import Mettapedia.GSLT.Corpus.ErlangData
public import Mettapedia.GSLT.Corpus.ErlangMailbox
public import Mettapedia.GSLT.Corpus.ErlangChannel
public import Mettapedia.GSLT.Corpus.OCamlIR
public import Mettapedia.GSLT.Corpus.OCamlMachine
public import Mettapedia.GSLT.Corpus.NetworkBackpressure

/-!
# The checks on the authored corpus: the Python, Erlang and OCaml machines, and the events of tcalc

At every sort it declares, each presentation here passes the checks (`CompiledGSLT.checks`), so the compiler's output
for it runs as its sorted GSLT there (`CompiledGSLT.compile_correct_at`): `pythonSemantics`, `radix16`, `erlangData`,
`erlangMailbox`, `erlangChannel`, `ocamlIR`, `ocamlMachine`, `tcalcEvents` and `networkService`. The census of the whole corpus is in `TotalityCorpus`.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.Compilation.Uniform.CorpusMachines

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (RowSorted relationArgTypes? bodyLocalNames premiseContext
  instanceContext)
open QueryPremises (DataRows)
open CompiledGSLT (RunsAsSortedGSLT compile_correct_at)
open TypedCorrespondenceControls (empty_rows)
open TotalityCorpus (declaredSorts)
open Mettapedia.GSLT.Corpus (pythonSemantics pythonSemantics_canonical radix16 radix16_canonical erlangData
  erlangData_canonical erlangMailbox erlangMailbox_canonical erlangChannel erlangChannel_canonical ocamlIR
  ocamlIR_canonical ocamlMachine ocamlMachine_canonical ocamlMachineSignatures tcalcEvents
  tcalcEvents_canonical tcalcSignatures networkService networkService_canonical)

/-- **The semantics of the Python fragment**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem pythonSemantics_compiledGSLT :
    ∀ type ∈ declaredSorts pythonSemantics,
      RunsAsSortedGSLT RelationEnv.empty pythonSemantics pythonSemantics type [] :=
  compile_correct_at pythonSemantics_canonical (by decide_presentation_checks) (by decide_by_evaluation)
    (empty_rows _ _) (EquationRules.Controls.empty_dataRows _)

/-- **Radix-16 numerals**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem radix16_compiledGSLT :
    ∀ type ∈ declaredSorts radix16, RunsAsSortedGSLT RelationEnv.empty radix16 radix16 type [] :=
  compile_correct_at radix16_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **The data of Erlang**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem erlangData_compiledGSLT :
    ∀ type ∈ declaredSorts erlangData, RunsAsSortedGSLT RelationEnv.empty erlangData erlangData type [] :=
  compile_correct_at erlangData_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **The Erlang mailbox machine**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem erlangMailbox_compiledGSLT :
    ∀ type ∈ declaredSorts erlangMailbox, RunsAsSortedGSLT RelationEnv.empty erlangMailbox erlangMailbox type [] :=
  compile_correct_at erlangMailbox_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **The Erlang channel machine**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem erlangChannel_compiledGSLT :
    ∀ type ∈ declaredSorts erlangChannel, RunsAsSortedGSLT RelationEnv.empty erlangChannel erlangChannel type [] :=
  compile_correct_at erlangChannel_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **The intermediate representation of OCaml**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem ocamlIR_compiledGSLT :
    ∀ type ∈ declaredSorts ocamlIR, RunsAsSortedGSLT RelationEnv.empty ocamlIR ocamlIR type [] :=
  compile_correct_at ocamlIR_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **The OCaml machine, with its primitive and pattern-failure queries**: at every sort it declares, in every relation
environment whose rows are sorted by its signatures and which answers queries asked with data with data, the compiled
run is its sorted GSLT. -/
theorem ocamlMachine_compiledGSLT (relEnv : RelationEnv)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? ocamlMachineSignatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted ocamlMachine FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv ocamlMachine) :
    ∀ type ∈ declaredSorts ocamlMachine, RunsAsSortedGSLT relEnv ocamlMachine ocamlMachine type [] :=
  compile_correct_at ocamlMachine_canonical (by decide_presentation_checks) (by decide_by_evaluation) envRows dataRows

/-- **The events of tcalc, with their preparation and permission queries**: at every sort it declares, in every
relation environment whose rows are sorted by its signatures and which answers queries asked with data with data, the
compiled run is its sorted GSLT. -/
theorem tcalcEvents_compiledGSLT (relEnv : RelationEnv)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? tcalcSignatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted tcalcEvents FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv tcalcEvents) :
    ∀ type ∈ declaredSorts tcalcEvents, RunsAsSortedGSLT relEnv tcalcEvents tcalcEvents type [] :=
  compile_correct_at tcalcEvents_canonical (by decide_presentation_checks) (by decide_by_evaluation) envRows dataRows

/-- **The network service at the tcalc boundary**, with the queries of tcalc: at every sort it declares, in every
relation environment whose rows are sorted by its signatures and which answers queries asked with data with data, the
compiled run is its sorted GSLT. -/
theorem networkService_compiledGSLT (relEnv : RelationEnv)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? tcalcSignatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted networkService FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv networkService) :
    ∀ type ∈ declaredSorts networkService, RunsAsSortedGSLT relEnv networkService networkService type [] :=
  compile_correct_at networkService_canonical (by decide_presentation_checks) (by decide_by_evaluation) envRows
    dataRows

end Mettapedia.GSLT.Compilation.Uniform.CorpusMachines

#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusMachines.pythonSemantics_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusMachines.radix16_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusMachines.erlangData_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusMachines.erlangMailbox_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusMachines.erlangChannel_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusMachines.ocamlIR_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusMachines.ocamlMachine_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusMachines.tcalcEvents_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusMachines.networkService_compiledGSLT
