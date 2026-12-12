module

public import Mettapedia.GSLT.LanguageDef.ChronologicalArticleCompilation
public import Mettapedia.GSLT.LanguageDef.CheckerGSLT
public import Mettapedia.GSLT.LanguageDef.PreparedEquationCompilation
public import Mettapedia.Languages.MeTTa.PeTTa.TypecheckV3Core
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.DataTranslationKernel
public import Mettapedia.Languages.MeTTa.PrimeCandidates.StagedReflective.InternalDataTransport
public import Mettapedia.Languages.MeTTa.PrimeCandidates.StagedReflective.LanguageOperationSyntax
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionTheory
public import Mettapedia.OSLF.MeTTaIL.MeTTaSyntaxQuotation

public meta import Mettapedia.GSLT.LanguageDef.ChronologicalArticleCompilation
import all Mettapedia.GSLT.LanguageDef.ChronologicalArticleCompilation
public meta import Mettapedia.GSLT.LanguageDef.CheckerGSLT
import all Mettapedia.GSLT.LanguageDef.CheckerGSLT
public meta import Mettapedia.GSLT.LanguageDef.PreparedEquationCompilation
import all Mettapedia.GSLT.LanguageDef.PreparedEquationCompilation
public meta import Mettapedia.Languages.MeTTa.PeTTa.TypecheckV3Core
import all Mettapedia.Languages.MeTTa.PeTTa.TypecheckV3Core
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.DataTranslationKernel
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.DataTranslationKernel
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.StagedReflective.InternalDataTransport
import all Mettapedia.Languages.MeTTa.PrimeCandidates.StagedReflective.InternalDataTransport
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.StagedReflective.LanguageOperationSyntax
import all Mettapedia.Languages.MeTTa.PrimeCandidates.StagedReflective.LanguageOperationSyntax
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionTheory
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeInteractionTheory
public meta import Mettapedia.OSLF.MeTTaIL.MeTTaSyntaxQuotation
import all Mettapedia.OSLF.MeTTaIL.MeTTaSyntaxQuotation
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Higher-order MeTTa motivation curriculum build

The executable curriculum in `MettaKernel/Curriculum/PrimeMotivation`
starts with ordinary HE and PeTTa programs.  This gate parses a representative
expression from each lesson at Lean elaboration time and checks that both
explicit dialect selectors expand to the same kernel-checked `Pattern`.

The linked theorem surfaces are checked below as declarations, rather than
copied into a second pedagogical model.  Runtime speed remains a future CeTTa
measurement; the current Lean results establish the licenses and semantic
comparisons that can justify such an optimization.
-/

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.CandidateMotivationCurriculum

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Mettapedia.OSLF.MeTTaIL.MeTTaSyntaxQuotation

/-! ## The same authored probes in the two ordinary dialects -/

def dfaProbePeTTa : Pattern :=
  metta% petta "(dfa-run q0 (Cons one (Cons zero (Cons one Nil))))"

def dfaProbeHE : Pattern :=
  metta% he "(dfa-run q0 (Cons one (Cons zero (Cons one Nil))))"

theorem dfa_probe_dialects_agree : dfaProbePeTTa = dfaProbeHE := by
  rfl

def protocolProbePeTTa : Pattern :=
  metta% petta
    "(validate-response ticket-7 1 (response ticket-7 (payload datum)))"

def protocolProbeHE : Pattern :=
  metta% he
    "(validate-response ticket-7 1 (response ticket-7 (payload datum)))"

theorem protocol_probe_dialects_agree :
    protocolProbePeTTa = protocolProbeHE := by
  rfl

def separatedWavePeTTa : Pattern :=
  metta% petta
    "(describe-wave purse-left purse-right (Cons zero Nil) (Cons one Nil))"

def separatedWaveHE : Pattern :=
  metta% he
    "(describe-wave purse-left purse-right (Cons zero Nil) (Cons one Nil))"

theorem separated_wave_dialects_agree :
    separatedWavePeTTa = separatedWaveHE := by
  rfl

def contestedWavePeTTa : Pattern :=
  metta% petta
    "(describe-wave shared-purse shared-purse (Cons zero Nil) (Cons one Nil))"

/-- Negative control: source syntax retains the resource distinction that
candidate's effect analysis uses when deciding whether to issue a parallel
license. -/
theorem separated_wave_ne_contested_wave :
    separatedWavePeTTa ≠ contestedWavePeTTa := by
  decide

def proofArticleProbePeTTa : Pattern :=
  metta% petta
    "(article-accepted (Cons hyp-A (Cons hyp-A-implies-B (Cons mp (Cons end Nil)))))"

def proofArticleProbeHE : Pattern :=
  metta% he
    "(article-accepted (Cons hyp-A (Cons hyp-A-implies-B (Cons mp (Cons end Nil)))))"

theorem proof_article_probe_dialects_agree :
    proofArticleProbePeTTa = proofArticleProbeHE := by
  rfl

def unfinishedProofArticlePeTTa : Pattern :=
  metta% petta "(article-accepted (Cons hyp-A (Cons hyp-A-implies-B Nil)))"

/-- Negative control: a finished and unfinished proof article remain distinct
kernel terms before any proof checker is invoked. -/
theorem finished_article_ne_unfinished_article :
    proofArticleProbePeTTa ≠ unfinishedProofArticlePeTTa := by
  decide

def previewProbePeTTa : Pattern :=
  metta% petta
    "(use-payload preview (Cons zero Nil) (Cons one Nil))"

def previewProbeHE : Pattern :=
  metta% he
    "(use-payload preview (Cons zero Nil) (Cons one Nil))"

theorem preview_probe_dialects_agree : previewProbePeTTa = previewProbeHE := by
  rfl

def commitProbePeTTa : Pattern :=
  metta% petta
    "(use-payload commit (Cons zero Nil) (Cons one Nil))"

/-- Negative control: the source retains whether validation is demanded; the
checked-plan layer may not silently turn preview into commit. -/
theorem preview_probe_ne_commit_probe : previewProbePeTTa ≠ commitProbePeTTa := by
  decide

def promotionProbePeTTa : Pattern :=
  metta% petta "(promote (ZeroApp f (ZeroApp g (ZeroAtom a))))"

def promotionProbeHE : Pattern :=
  metta% he "(promote (ZeroApp f (ZeroApp g (ZeroAtom a))))"

theorem promotion_probe_dialects_agree :
    promotionProbePeTTa = promotionProbeHE := by
  rfl

def reverseDirectionProbePeTTa : Pattern :=
  metta% petta "(promote (CandidateAtom already-prime))"

/-- Negative control: the ordinary syntax permits the wrong-direction call,
but it remains distinct from a source-language promotion.  candidate removes this
case by indexing the operation over its source and target languages. -/
theorem source_promotion_ne_reverse_direction_call :
    promotionProbePeTTa ≠ reverseDirectionProbePeTTa := by
  decide

/-! ## Checked links from lessons to theory -/

#check Mettapedia.Languages.MeTTa.PeTTa.TypecheckV3Core.modeFits
#check Mettapedia.GSLT.LanguageDef.ExactRuleSelectorCompilation.runCompiled_eq_runSource_of_compile?
#check Mettapedia.GSLT.LanguageDef.PreparedEquationCompilation.runAdmittedOrSource_eq_instantiate_of_compileEquation?
#check Mettapedia.Languages.MeTTa.PrimeCandidates.NativeInteractionInterpretation.indexedProtocolTy
#check Mettapedia.Languages.MeTTa.PrimeCandidates.NativeInteractionInterpretation.one_request_rejects_two_field_response
#check Mettapedia.Languages.MeTTa.PrimeCandidates.NativeGradualQuotation.rejected_blame_does_not_gate_raw_execution
#check Mettapedia.Languages.MeTTa.PrimeCandidates.NativeInteractionSeam.unknownCommPlan_raw_reachable
#check Mettapedia.Languages.MeTTa.PrimeCandidates.NativeInteractionFibration.CostEffectSeparation.realizes_productSquare
#check Mettapedia.Languages.MeTTa.PrimeCandidates.NativeFibredCost.compiledSchedule_workSpan
#check Mettapedia.Languages.MeTTa.PrimeCandidates.NativeFibredCost.Examples.contested_has_no_prime_parallel_license
#check Mettapedia.Languages.MeTTa.PrimeCandidates.NativeFibredCost.Examples.contested_analysis_produces_no_schedule
#check Mettapedia.Languages.MeTTa.PrimeCandidates.NativeInteractionCost.parallel_two_events_ne_sequential
#check Mettapedia.GSLT.LanguageDef.ChronologicalArticleCompilation.Builder.finish?_closed_sound
#check Mettapedia.GSLT.LanguageDef.CheckerGSLT.Family.acceptance_implies_certified
#check Mettapedia.Languages.MeTTa.PrimeCandidates.GradualExecutionPlan.NativeCanary.rejected_check_does_not_gate_raw_execution
#check Mettapedia.Languages.MeTTa.PrimeCandidates.GradualExecutionPlan.CheckedPlan.demandCheck_evaluationCount
#check Mettapedia.Languages.MeTTa.PrimeCandidates.GradualExecutionPlan.CheckedPlan.executionWorkSpanWithDemand_ne_withoutDemand
#check Mettapedia.Languages.MeTTa.PrimeCandidates.GradualExecutionPlan.CheckedPlan.cachedValue_zero_work_one_observation
#check Mettapedia.Languages.MeTTa.PrimeCandidates.DataTranslationKernel.variables_are_fixed
#check Mettapedia.Languages.MeTTa.PrimeCandidates.DataTranslationKernel.constructor_translation_is_nontrivial
#check Mettapedia.Languages.MeTTa.PrimeCandidates.InternalDataTransport.transport_commutes_with_opening
#check Mettapedia.Languages.MeTTa.PrimeCandidates.LanguageOperationSyntax.no_reverse_gslt_operation_has_syntax

end Mettapedia.Languages.MeTTa.PrimeCandidates.CandidateMotivationCurriculum

end
