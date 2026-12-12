module

public import Mettapedia.GSLT.Compilation.Uniform.TotalityCorpus
public import Mettapedia.GSLT.Corpus.ByteScalars
public import Mettapedia.GSLT.Corpus.ByteValues
public import Mettapedia.GSLT.Corpus.ByteDecode
public import Mettapedia.GSLT.Corpus.ByteArithmetic
public import Mettapedia.GSLT.Corpus.ByteRecords
public import Mettapedia.GSLT.Corpus.HOLRPrefix

/-!
# The checks on the authored corpus: the byte readers and the HOL prefix reader

At every sort it declares, each presentation here passes the checks (`CompiledGSLT.checks`), so the compiler's output
for it runs as its sorted GSLT there (`CompiledGSLT.compile_correct_at`): `byteScalars`, `byteValues`, `byteDecode`,
`byteArithmetic`, `byteRecords`, `holPrefix`. The census of the whole corpus is in `TotalityCorpus`.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace Mettapedia.GSLT.Compilation.Uniform.CorpusReaders

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (RowSorted relationArgTypes? bodyLocalNames premiseContext
  instanceContext)
open QueryPremises (DataRows)
open CompiledGSLT (RunsAsSortedGSLT presentationChecks compile_correct_at)
open Mettapedia.GSLT.LanguageDef (RewriteValidationCertificate.check)
open TypedCorrespondenceControls (empty_rows)
open TotalityCorpus (declaredSorts valid_of_rows)
open Mettapedia.GSLT.Corpus (byteScalars byteScalars_canonical byteValues byteValues_canonical byteDecode
  byteDecode_canonical byteArithmetic byteArithmetic_canonical byteRecords byteRecords_canonical holPrefix
  holPrefix_canonical)

/-- **Byte scalars**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem byteScalars_compiledGSLT :
    ∀ type ∈ declaredSorts byteScalars, RunsAsSortedGSLT RelationEnv.empty byteScalars byteScalars type [] :=
  compile_correct_at byteScalars_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **Byte values**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem byteValues_compiledGSLT :
    ∀ type ∈ declaredSorts byteValues, RunsAsSortedGSLT RelationEnv.empty byteValues byteValues type [] :=
  compile_correct_at byteValues_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **Byte decoding**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem byteDecode_compiledGSLT :
    ∀ type ∈ declaredSorts byteDecode, RunsAsSortedGSLT RelationEnv.empty byteDecode byteDecode type [] :=
  compile_correct_at byteDecode_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **Byte arithmetic**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem byteArithmetic_compiledGSLT :
    ∀ type ∈ declaredSorts byteArithmetic, RunsAsSortedGSLT RelationEnv.empty byteArithmetic byteArithmetic type [] :=
  compile_correct_at byteArithmetic_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

/-- **The rewrites of the byte records pass the certificate of rewrite validation**, decided in three parts of the
rules: the certificate of all hundred and sixty-four exceeds the step bound of one evaluation. -/
theorem byteRecords_rewritesValid :
    byteRecords.rewrites.all (RewriteValidationCertificate.check byteRecords) = true := by
  rw [← List.take_append_drop 55 byteRecords.rewrites, List.all_append, Bool.and_eq_true,
    ← List.take_append_drop 55 (byteRecords.rewrites.drop 55), List.all_append, Bool.and_eq_true]
  exact ⟨by decide_cbv, by decide_cbv, by decide_cbv⟩

/-- **Byte records**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem byteRecords_compiledGSLT :
    ∀ type ∈ declaredSorts byteRecords, RunsAsSortedGSLT RelationEnv.empty byteRecords byteRecords type [] :=
  compile_correct_at byteRecords_canonical
    (by
      simp only [presentationChecks, WellFormedCheck.checkWellFormed, Bool.and_eq_true, List.isEmpty_iff]
      refine ⟨⟨⟨⟨⟨⟨⟨valid_of_rows (by decide +kernel) (by decide_cbv) byteRecords_rewritesValid, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
        ?_⟩, ?_⟩, ?_⟩
      all_goals decide_by_evaluation)
    (by decide_by_evaluation) (empty_rows _ _) (EquationRules.Controls.empty_dataRows _)

/-- **The HOL prefix reader**: at every sort it declares, the compiled run is its sorted GSLT. -/
theorem holPrefix_compiledGSLT :
    ∀ type ∈ declaredSorts holPrefix, RunsAsSortedGSLT RelationEnv.empty holPrefix holPrefix type [] :=
  compile_correct_at holPrefix_canonical (by decide_presentation_checks) (by decide_by_evaluation) (empty_rows _ _)
    (EquationRules.Controls.empty_dataRows _)

end Mettapedia.GSLT.Compilation.Uniform.CorpusReaders

#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusReaders.byteScalars_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusReaders.byteValues_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusReaders.byteDecode_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusReaders.byteArithmetic_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusReaders.byteRecords_rewritesValid
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusReaders.byteRecords_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.CorpusReaders.holPrefix_compiledGSLT
