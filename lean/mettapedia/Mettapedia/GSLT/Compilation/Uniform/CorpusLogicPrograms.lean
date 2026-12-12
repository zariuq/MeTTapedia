module

public import Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus
public import Mettapedia.GSLT.Corpus.DatalogIR
public import Mettapedia.GSLT.Corpus.DatalogIRLookup
public import Mettapedia.GSLT.Corpus.DatalogIRJoin
public import Mettapedia.GSLT.Corpus.SouffleGroundKernel
public import Mettapedia.GSLT.Corpus.CHRIR
public import Mettapedia.GSLT.Corpus.CHRGroundKernel
public import Mettapedia.GSLT.Corpus.LocalAssumptionSearch

/-!
# The checks on the authored corpus: Datalog, Soufflé, constraint handling rules and search under local assumptions

At every sort it declares, each presentation here passes the checks (`CompiledGSLT.checks`), so the compiler's output
for it runs as its sorted GSLT there (`CompiledGSLT.compile_correct_at`): `datalogIR`, `datalogLookup`, `datalogJoin`,
`souffleGround`, `chrIR`, `chrGround` and `localSearch`. The census of the whole corpus is in `TotalityCorpus`.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.Compilation.Uniform.CorpusLogicPrograms

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (RowSorted relationArgTypes? bodyLocalNames premiseContext
  instanceContext)
open QueryPremises (DataRows)
open CompiledGSLT (RunsAsSortedGSLT compile_correct_at)
open TypedCorrespondenceControls (empty_rows)
open TotalityCorpus (declaredSorts)
open Mettapedia.GSLT.Corpus (datalogIR datalogIR_canonical datalogLookup datalogLookup_canonical datalogJoin
  datalogJoin_canonical souffleGround souffleGround_canonical chrIR chrIR_canonical chrGround chrGround_canonical localSearch
  localSearch_canonical)

/-- **The intermediate representation of Datalog**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem datalogIR_compiledGSLT :
    ∀ type ∈ declaredSorts datalogIR, RunsAsSortedGSLT RelationEnv.empty datalogIR datalogIR type [] :=
  compile_correct_at datalogIR_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **A lookup in the intermediate representation of Datalog**: at every sort it declares, the compiled run is its
sorted GSLT. -/
theorem datalogLookup_compiledGSLT :
    ∀ type ∈ declaredSorts datalogLookup, RunsAsSortedGSLT RelationEnv.empty datalogLookup datalogLookup type [] :=
  compile_correct_at datalogLookup_canonical (by decide_presentation_checks) (by decide +kernel) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **A join of the intermediate representation of Datalog**: at every sort it declares, the compiled run is its sorted
GSLT. -/
theorem datalogJoin_compiledGSLT :
    ∀ type ∈ declaredSorts datalogJoin, RunsAsSortedGSLT RelationEnv.empty datalogJoin datalogJoin type [] :=
  compile_correct_at datalogJoin_canonical (by decide_presentation_checks) (by decide +kernel) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **The ground kernel of Soufflé, whose rule tests every fact of a body under a quantified step premise**: at every
sort it declares, the compiled run is its sorted GSLT. -/
theorem souffleGround_compiledGSLT :
    ∀ type ∈ declaredSorts souffleGround, RunsAsSortedGSLT RelationEnv.empty souffleGround souffleGround type [] :=
  compile_correct_at souffleGround_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **The intermediate representation of constraint handling rules**: at every sort it declares, the compiled run is its
sorted GSLT. -/
theorem chrIR_compiledGSLT : ∀ type ∈ declaredSorts chrIR, RunsAsSortedGSLT RelationEnv.empty chrIR chrIR type [] :=
  compile_correct_at chrIR_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **The ground kernel of constraint handling rules**: at every sort it declares, the compiled run is its sorted
GSLT. -/
theorem chrGround_compiledGSLT :
    ∀ type ∈ declaredSorts chrGround, RunsAsSortedGSLT RelationEnv.empty chrGround chrGround type [] :=
  compile_correct_at chrGround_canonical (by decide_presentation_checks) (by decide +kernel) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **Search under local assumptions**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem localSearch_compiledGSLT :
    ∀ type ∈ declaredSorts localSearch, RunsAsSortedGSLT RelationEnv.empty localSearch localSearch type [] :=
  compile_correct_at localSearch_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

end Mettapedia.GSLT.Compilation.Uniform.CorpusLogicPrograms

#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusLogicPrograms.datalogIR_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusLogicPrograms.datalogLookup_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusLogicPrograms.datalogJoin_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusLogicPrograms.souffleGround_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusLogicPrograms.chrIR_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusLogicPrograms.chrGround_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusLogicPrograms.localSearch_compiledGSLT
