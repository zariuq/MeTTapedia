module

public import Mettapedia.GSLT.LanguageDef.DerivationWordMachineDispatch

/-!
# Finish exclusion for decoded word records

A finish rule requires a match of the finish instruction. The shared proofs
use the decoder result and the actual negative match under the given root
and remaining records.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DerivationWordMachineFinishGuards

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.RelationQueryAdmission
open Mettapedia.GSLT.LanguageDef.DerivationCheckMachine
open Mettapedia.GSLT.LanguageDef.DerivationWordMachineLanguageDef
open Mettapedia.GSLT.LanguageDef.DerivationWordMachineRelationEnv
open Mettapedia.GSLT.LanguageDef.DerivationWordMachineSimulation

variable {Formula Rule Evidence Provenance Obligation ServiceState : Type}
variable [DecidableEq Formula] [DecidableEq Rule] [DecidableEq Evidence]
  [DecidableEq Provenance] [DecidableEq Obligation]
  [DecidableEq ServiceState]

theorem applyRuleUsing_eq_nil_of_no_left_match
    (base : BasePremiseEvaluator) (targetLanguage : LanguageDef.Source)
    (recursiveStep : Pattern → List Pattern) (rule : RewriteRule)
    (term : Pattern)
    (noMatch :
      Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical.matchPatternForRule
        targetLanguage rule term = []) :
    applyRuleUsing base targetLanguage recursiveStep rule term = [] := by
  unfold applyRuleUsing
  rw [noMatch]
  simp only [List.flatMap_nil]

/-- Every finish transition first decodes the captured head record. Its other
shape tests can restrict which matches succeed, but each successful match
binds that same record. Thus one mismatch excludes all five transitions. -/
theorem finish_rules_reject_other_instruction
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState) (rule : RewriteRule)
    (record rest nodes nextId root serviceState actual : Pattern)
    (member : rule ∈ [DerivationCheckMachineLanguageDef.finishTrailingTransition,
      DerivationCheckMachineLanguageDef.finishMissingRootTransition,
      DerivationCheckMachineLanguageDef.finishRelevanceFaultTransition,
      DerivationCheckMachineLanguageDef.finishRootFaultTransition,
      DerivationCheckMachineLanguageDef.finishVerifiedTransition])
    (read : decodeDecision host record = decoded actual)
    (apart : matchPattern (DerivationCheckMachineLanguageDef.a "dcm:finish") actual = [])
    (unannotated : rule.bindings = none := by first | rfl | assumption) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language (fun _ => [])
      (liftRewrite rule unannotated) (run (recordsCons record rest) nodes nextId root serviceState) = [] := by
  have consumes : ∃ tail nodesSchema indexSchema rootSchema stateSchema, rule.left =
      DerivationCheckMachineLanguageDef.run (DerivationCheckMachineLanguageDef.instructionsCons
        (DerivationCheckMachineLanguageDef.a "dcm:finish") tail) nodesSchema indexSchema rootSchema stateSchema := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
  obtain ⟨_, _, _, _, _, left⟩ := consumes
  exact DerivationWordMachineDispatch.consuming_rule_rejects_mismatched_record host rule left unannotated _ read apart

theorem finish_shape_rules_reject_nonfinish_root_none
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (sourceRule : RewriteRule)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remainingRecords : DerivationCheckMachineBinary.WordProgram)
    (nodes nextId serviceState actualInstruction : Pattern)
    (membership : sourceRule ∈ [
      DerivationCheckMachineLanguageDef.finishTrailingTransition,
      DerivationCheckMachineLanguageDef.finishMissingRootTransition])
    (recordDecoded :
      decodeDecision host (wordsPattern record) = decoded actualInstruction)
    (notFinish :
      matchPattern (DerivationCheckMachineLanguageDef.a "dcm:finish")
        actualInstruction = [])
    (unannotated : sourceRule.bindings = none := by first | rfl | assumption) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => []) (liftRewrite sourceRule unannotated)
      (run (recordsCons (wordsPattern record) (recordsPattern remainingRecords))
        nodes nextId DerivationCheckMachineLanguageDef.rootNone serviceState) =
      [] := by
  apply finish_rules_reject_other_instruction host sourceRule _ _ _ _ _ _ actualInstruction
    _ recordDecoded notFinish (unannotated := unannotated)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at membership ⊢
  exact membership.elim Or.inl (Or.inr ∘ Or.inl)

theorem finish_shape_rules_reject_nonfinish_root_some
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (sourceRule : RewriteRule)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remainingRecords : DerivationCheckMachineBinary.WordProgram)
    (nodes nextId serviceState priorId priorFormula priorObligation
      actualInstruction : Pattern)
    (membership : sourceRule ∈ [
      DerivationCheckMachineLanguageDef.finishTrailingTransition,
      DerivationCheckMachineLanguageDef.finishMissingRootTransition])
    (recordDecoded :
      decodeDecision host (wordsPattern record) = decoded actualInstruction)
    (notFinish :
      matchPattern (DerivationCheckMachineLanguageDef.a "dcm:finish")
        actualInstruction = [])
    (unannotated : sourceRule.bindings = none := by first | rfl | assumption) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => []) (liftRewrite sourceRule unannotated)
      (run (recordsCons (wordsPattern record) (recordsPattern remainingRecords))
        nodes nextId
        (DerivationCheckMachineLanguageDef.rootSome priorId priorFormula
          priorObligation)
        serviceState) = [] := by
  apply finish_rules_reject_other_instruction host sourceRule _ _ _ _ _ _ actualInstruction
    _ recordDecoded notFinish (unannotated := unannotated)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at membership ⊢
  exact membership.elim Or.inl (Or.inr ∘ Or.inl)

theorem finish_root_some_rules_reject_nonfinish_root_some
    (host : Host Formula Rule Evidence Provenance Obligation ServiceState)
    (sourceRule : RewriteRule)
    (record : DerivationCheckMachineBinary.WordRecord)
    (remainingRecords : DerivationCheckMachineBinary.WordProgram)
    (nodes nextId serviceState priorId priorFormula priorObligation
      actualInstruction : Pattern)
    (membership : sourceRule ∈ [
      DerivationCheckMachineLanguageDef.finishRelevanceFaultTransition,
      DerivationCheckMachineLanguageDef.finishRootFaultTransition,
      DerivationCheckMachineLanguageDef.finishVerifiedTransition])
    (recordDecoded :
      decodeDecision host (wordsPattern record) = decoded actualInstruction)
    (notFinish :
      matchPattern (DerivationCheckMachineLanguageDef.a "dcm:finish")
        actualInstruction = [])
    (unannotated : sourceRule.bindings = none := by first | rfl | assumption) :
    applyRuleUsing (engineBasePremises (relationEnv host)) language
      (fun _ => []) (liftRewrite sourceRule unannotated)
      (run (recordsCons (wordsPattern record) (recordsPattern remainingRecords))
        nodes nextId
        (DerivationCheckMachineLanguageDef.rootSome priorId priorFormula
          priorObligation)
        serviceState) = [] := by
  apply finish_rules_reject_other_instruction host sourceRule _ _ _ _ _ _ actualInstruction
    _ recordDecoded notFinish (unannotated := unannotated)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at membership ⊢
  exact Or.inr (Or.inr membership)

/-- The finish matcher accepts its own instruction, so the exclusion
hypothesis is essential to the nonfinish specializations. -/
example :
    matchPattern (DerivationCheckMachineLanguageDef.a "dcm:finish")
      (DerivationCheckMachineLanguageDef.a "dcm:finish") = [[]] := by
  simp [DerivationCheckMachineLanguageDef.a, matchPattern, matchArgs]


end Mettapedia.GSLT.LanguageDef.DerivationWordMachineFinishGuards
