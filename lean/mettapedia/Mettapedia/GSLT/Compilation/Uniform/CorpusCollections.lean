module

public import Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus
public import Mettapedia.GSLT.Corpus.FullLambda
public import Mettapedia.GSLT.Corpus.Aliased
public import Mettapedia.GSLT.Corpus.CollectionPetri
public import Mettapedia.GSLT.Corpus.CollectionNestedGuardedPetri
public import Mettapedia.GSLT.Corpus.CollectionQuantifiedWorkflow
public import Mettapedia.GSLT.Corpus.CollectionNamedSets
public import Mettapedia.GSLT.Corpus.UnivAlg
public import Mettapedia.GSLT.Corpus.Rholang

/-!
# The checks on the authored corpus: the λ-calculus, collection presentations and two upstream presentations

At every sort it declares, each presentation here passes the checks (`CompiledGSLT.checks`), so the compiler's output
for it runs as its sorted GSLT there (`CompiledGSLT.compile_correct_at`): `fullLambda`, `aliased`, `petri`,
`guardedPetri`, `quantifiedWorkflow`, `namedSets`, `univAlg`, `rholang`. The census of the whole corpus is in
`TotalityCorpus`.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.Compilation.Uniform.CorpusCollections

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (RowSorted relationArgTypes? bodyLocalNames premiseContext
  instanceContext)
open QueryPremises (DataRows)
open CompiledGSLT (RunsAsSortedGSLT compile_correct_at)
open TypedCorrespondenceControls (empty_rows)
open TotalityCorpus (declaredSorts)
open Mettapedia.GSLT.Corpus (fullLambda fullLambda_canonical aliased aliased_canonical petri petri_canonical
  guardedPetri guardedPetri_canonical guardedPetriSignatures quantifiedWorkflow quantifiedWorkflow_canonical
  quantifiedWorkflowSignatures namedSets namedSets_canonical univAlg univAlg_canonical rholang rholang_canonical
  rholangCanonical)

/-- **The λ-calculus with its congruences, one of them under the binder**: at every sort it declares, the compiled run
is its sorted GSLT. -/
theorem fullLambda_compiledGSLT :
    ∀ type ∈ declaredSorts fullLambda, RunsAsSortedGSLT RelationEnv.empty fullLambda fullLambda type [] :=
  compile_correct_at fullLambda_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **A presentation equating `A` with `B` and stepping `B` to `C`**: at every sort it declares, the compiled run is its
sorted GSLT. -/
theorem aliased_compiledGSLT :
    ∀ type ∈ declaredSorts aliased, RunsAsSortedGSLT RelationEnv.empty aliased aliased type [] :=
  compile_correct_at aliased_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **A Petri net over a bag of places**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem petri_compiledGSLT : ∀ type ∈ declaredSorts petri, RunsAsSortedGSLT RelationEnv.empty petri petri type [] :=
  compile_correct_at petri_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **A transition inside a nested bag, guarded by a query**: at every sort it declares, in every relation environment
whose rows are sorted by its signatures and which answers queries asked with data with data, the compiled run is its
sorted GSLT. -/
theorem guardedPetri_compiledGSLT (relEnv : RelationEnv)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? guardedPetriSignatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted guardedPetri FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv guardedPetri) :
    ∀ type ∈ declaredSorts guardedPetri, RunsAsSortedGSLT relEnv guardedPetri guardedPetri type [] :=
  compile_correct_at guardedPetri_canonical (by decide_presentation_checks) (by decide_by_evaluation) envRows dataRows

/-- **A workflow whose rules quantify a query over the elements of a vector**: at every sort it declares, in every
relation environment whose rows are sorted by its signatures and which answers queries asked with data with data, the
compiled run is its sorted GSLT. -/
theorem quantifiedWorkflow_compiledGSLT (relEnv : RelationEnv)
    (envRows : ∀ {relation : String} {asked row : List Pattern} {argTypes : List TypeExpr},
      relationArgTypes? quantifiedWorkflowSignatures relation asked.length = some argTypes →
      row ∈ relEnv.tuples relation asked → RowSorted quantifiedWorkflow FreeTypeContext.empty argTypes row)
    (dataRows : DataRows relEnv quantifiedWorkflow) :
    ∀ type ∈ declaredSorts quantifiedWorkflow, RunsAsSortedGSLT relEnv quantifiedWorkflow quantifiedWorkflow type [] :=
  compile_correct_at quantifiedWorkflow_canonical (by decide_presentation_checks) (by decide_by_evaluation)
    envRows dataRows

/-- The witness `Y` of the workflow's quantified query is local to the quantified body: bound inside it once per
element, it is no variable of the rule's instances. -/
theorem quantifiedWorkflow_witness_local : ∀ rule ∈ quantifiedWorkflow.rewrites,
    "Y" ∈ bodyLocalNames rule ∧ ("Y", TypeExpr.base "Term") ∈ premiseContext rule ∧
      "Y" ∉ (instanceContext rule).map Prod.fst := by
  decide +kernel

/-- **A rule over sets of nodes written as set literals**: at every sort it declares, the compiled run is its sorted
GSLT. -/
theorem namedSets_compiledGSLT :
    ∀ type ∈ declaredSorts namedSets, RunsAsSortedGSLT RelationEnv.empty namedSets namedSets type [] :=
  compile_correct_at namedSets_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **The universal algebra tower, as quoted**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem univAlg_compiledGSLT :
    ∀ type ∈ declaredSorts univAlg,
      RunsAsSortedGSLT RelationEnv.empty univAlg univAlg type (univAlg.terms.map (·.label)) :=
  compile_correct_at univAlg_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **The empty supply is refused** for the universal algebra tower: an equation of it has a name on one side only,
which its converse chooses. -/
theorem univAlg_emptySupply_refused : CompiledGSLT.checkSuppliesChoices univAlg [] = false := by decide +kernel

/-- **Rholang, as quoted**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem rholang_compiledGSLT :
    ∀ type ∈ declaredSorts rholang, RunsAsSortedGSLT RelationEnv.empty rholang rholangCanonical type [] :=
  compile_correct_at rholang_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

end Mettapedia.GSLT.Compilation.Uniform.CorpusCollections

#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusCollections.fullLambda_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusCollections.aliased_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusCollections.petri_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusCollections.guardedPetri_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusCollections.quantifiedWorkflow_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusCollections.namedSets_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusCollections.univAlg_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusCollections.rholang_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusCollections.quantifiedWorkflow_witness_local
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusCollections.univAlg_emptySupply_refused
