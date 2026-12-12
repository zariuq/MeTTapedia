module

public import Mettapedia.Languages.Metamath.MM2VerifierExecutableOrigin
public import Mettapedia.Languages.ProcessCalculi.MORK.ExecutableSchemaFixedHeadSafety

/-!
# Lineage authorization for the fixed Metamath verifier program

The fixed verifier compiler output is checked once against its own complete
recursive executable inventory. This is the source-specific seed consumed by
the generic rule-scoped lineage theorem; subsequent scheduler preservation is
symbolic in the source state and fuel.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Metamath.MM2VerifierLineageOrigin

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.Metamath.MM2Transformation
open Mettapedia.Languages.Metamath.MM2VerifierExecutableOrigin
open Mettapedia.Languages.Metamath.MM2VerifierProgram
open Mettapedia.Languages.ProcessCalculi.MORK
open Mettapedia.Languages.ProcessCalculi.MORK.Conformance.Computable

/-- The stronger executable authorization used by the generated syntax to
rule-scoped execution boundary. It retains both recursive fixed-head
structure and finite source-derived schema lineage. -/
def VerifierExecutableLineageAuthorized (atom : Atom) : Prop :=
  ExecutableSchemaAtomAuthorized verifierExecutableRawFacts atom

/-- The fixed verifier compiler output contains no variable-headed expression.
This bounded structural source check deliberately excludes executable-schema
membership, which is already supplied by the compiler-derived origin theorem. -/
theorem genericVerifierProgram_fixedExpressionHeads :
    (genericVerifierProgram authoredMetamathVerifierGSLT).all
      fixedExpressionHeads = true := by
  -- Each inventory is checked by the module that owns it; a verifier rule row
  -- has fixed expression heads exactly when its rule does.
  have ruleRows (rules : List Atom) :
      (rules.map MM2SourceActionExecution.sourceVerifierRuleRow).all fixedExpressionHeads =
        rules.all fixedExpressionHeads := by
    simp [Function.comp_def, MM2SourceActionExecution.sourceVerifierRuleRow,
      fixedExpressionHeads, fixedExpressionHeadsList]
  simp only [genericVerifierProgram,
    MM2SourceActionKindDispatch.compressedNormalSourceActionExtension,
    MM2SourceActionKindDispatch.compressedNormalSourceVerifierRulesWith,
    MM2SourceActionKindDispatch.compressedNormalSourceActionRulesWith,
    List.map_append, List.all_append, ruleRows,
    MM2SourceConstantDeclaration.constantDeclarationRules_fixedExpressionHeads,
    MM2SourceConstantDeclaration.constantDeclarationStaticRows_fixedExpressionHeads,
    MM2SourceVariableDeclaration.variableDeclarationOwnRules_fixedExpressionHeads,
    MM2SourceVariableDeclaration.variableDeclarationStaticRows_fixedExpressionHeads,
    MM2SourceScopeExecution.scopeExecutionRules_fixedExpressionHeads,
    MM2SourceScopeExecution.scopeExecutionStaticRows_fixedExpressionHeads,
    MM2SourceFloatingDeclaration.floatingDeclarationOwnRules_fixedExpressionHeads,
    MM2SourceFloatingDeclaration.floatingDeclarationStaticRows_fixedExpressionHeads,
    MM2SourceEssentialDeclaration.essentialDeclarationOwnRules_fixedExpressionHeads,
    MM2SourceEssentialDeclaration.essentialDeclarationStaticRows_fixedExpressionHeads,
    MM2SourceFormulaValidation.formulaValidationRules_fixedExpressionHeads,
    MM2SourceVariableTypecodeLookup.variableTypecodeLookupRules_fixedExpressionHeads,
    MM2SourceDVDeclaration.dvDeclarationExtensionRules_fixedExpressionHeads,
    MM2SourceDVDeclaration.dvDeclarationExtensionStaticRows_fixedExpressionHeads,
    MM2SourceAssertionExecution.nativeAssertionVerifierRules_fixedExpressionHeads,
    MM2SourceAssertionExecution.nativeAssertionVerifierStaticRows_fixedExpressionHeads,
    MM2SourceObjectLookup.objectLookupStaticRows_fixedExpressionHeads,
    compressedVerifierRuntimeExtension_fixedExpressionHeads, Bool.and_true, Bool.true_and]
  decide +kernel

/-- Every atom in the fixed verifier program is authorized for rule-scoped
execution by a finite compiler-derived schema lineage. -/
theorem genericVerifierProgram_executable_lineageAuthorized :
    AtomsWithin VerifierExecutableLineageAuthorized
      (genericVerifierProgram authoredMetamathVerifierGSLT) := by
  intro atom atomMember
  unfold VerifierExecutableLineageAuthorized
  apply fixedExpressionHeads_authorized
  · exact (List.all_eq_true.mp genericVerifierProgram_fixedExpressionHeads)
      atom atomMember
  · exact genericVerifierProgram_executable_schemaAuthorized atom atomMember

section AxiomAudit

#print axioms genericVerifierProgram_fixedExpressionHeads
#print axioms genericVerifierProgram_executable_lineageAuthorized

end AxiomAudit

end Mettapedia.Languages.Metamath.MM2VerifierLineageOrigin
