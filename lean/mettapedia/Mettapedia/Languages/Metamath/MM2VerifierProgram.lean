module

public import Mettapedia.Languages.Metamath.MM2SourceActionExecution
public import Mettapedia.Languages.Metamath.MM2SourceActionRuleInventory
public import Mettapedia.Languages.Metamath.MM2SourceActionKindDispatch
public import Mettapedia.Languages.Metamath.MM2NormalLabelLookup
public import Mettapedia.Languages.Metamath.MM2SourceConstantDeclaration
public import Mettapedia.Languages.Metamath.MM2SourceVariableDeclaration
public import Mettapedia.Languages.Metamath.MM2SourceScopeExecution
public import Mettapedia.Languages.Metamath.MM2SourceFloatingDeclaration
public import Mettapedia.Languages.Metamath.MM2SourceDVDeclaration
public import Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration
public import Mettapedia.Languages.Metamath.MM2SourceAssertionExecution
public import Mettapedia.Languages.Metamath.MM2SourceFormulaValidation
public import Mettapedia.Languages.Metamath.MM2SourceVariableTypecodeLookup
public import Mettapedia.Languages.Metamath.MM2CompressedProofExecution
public import Mettapedia.Languages.Metamath.MM2CompressedProofOrderedActivation
public import Mettapedia.Languages.Metamath.MM2CompressedProofSpeculativeOrderedPresentation
public import Mettapedia.Languages.Metamath.MM2Transformation
public import Mettapedia.Languages.ProcessCalculi.MORK.ExecutableSchemaFixedHeadSafety

public meta import Mettapedia.Languages.Metamath.MM2SourceActionExecution
import all Mettapedia.Languages.Metamath.MM2SourceActionExecution
public meta import Mettapedia.Languages.Metamath.MM2SourceActionRuleInventory
import all Mettapedia.Languages.Metamath.MM2SourceActionRuleInventory
public meta import Mettapedia.Languages.Metamath.MM2SourceActionKindDispatch
import all Mettapedia.Languages.Metamath.MM2SourceActionKindDispatch
public meta import Mettapedia.Languages.Metamath.MM2NormalLabelLookup
import all Mettapedia.Languages.Metamath.MM2NormalLabelLookup
public meta import Mettapedia.Languages.Metamath.MM2SourceConstantDeclaration
import all Mettapedia.Languages.Metamath.MM2SourceConstantDeclaration
public meta import Mettapedia.Languages.Metamath.MM2SourceVariableDeclaration
import all Mettapedia.Languages.Metamath.MM2SourceVariableDeclaration
public meta import Mettapedia.Languages.Metamath.MM2SourceScopeExecution
import all Mettapedia.Languages.Metamath.MM2SourceScopeExecution
public meta import Mettapedia.Languages.Metamath.MM2SourceFloatingDeclaration
import all Mettapedia.Languages.Metamath.MM2SourceFloatingDeclaration
public meta import Mettapedia.Languages.Metamath.MM2SourceDVDeclaration
import all Mettapedia.Languages.Metamath.MM2SourceDVDeclaration
public meta import Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration
import all Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration
public meta import Mettapedia.Languages.Metamath.MM2SourceAssertionExecution
import all Mettapedia.Languages.Metamath.MM2SourceAssertionExecution
public meta import Mettapedia.Languages.Metamath.MM2SourceFormulaValidation
import all Mettapedia.Languages.Metamath.MM2SourceFormulaValidation
public meta import Mettapedia.Languages.Metamath.MM2SourceVariableTypecodeLookup
import all Mettapedia.Languages.Metamath.MM2SourceVariableTypecodeLookup
public meta import Mettapedia.Languages.Metamath.MM2CompressedProofExecution
import all Mettapedia.Languages.Metamath.MM2CompressedProofExecution
public meta import Mettapedia.Languages.Metamath.MM2CompressedProofOrderedActivation
import all Mettapedia.Languages.Metamath.MM2CompressedProofOrderedActivation
public meta import Mettapedia.Languages.Metamath.MM2CompressedProofSpeculativeOrderedPresentation
import all Mettapedia.Languages.Metamath.MM2CompressedProofSpeculativeOrderedPresentation
public meta import Mettapedia.Languages.Metamath.MM2Transformation
import all Mettapedia.Languages.Metamath.MM2Transformation
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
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
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Database-independent Metamath verifier program for MM2

This module is the language-level home of the verifier transformation used by
the executable exporter.  It is independent of a Metamath database and its
proof payloads.  Normal and compressed verification rules are derived once
from the supplied verifier operation spine and are composed with passive
source data only after both transformation outputs have been constructed.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Metamath.MM2VerifierProgram

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.Metamath.MM2CompressedProofExecution
open Mettapedia.Languages.Metamath.MM2CompressedProofOrderedActivation
open Mettapedia.Languages.Metamath.MM2CompressedProofSpeculativeOrderedPresentation
open Mettapedia.Languages.Metamath.MM2NormalLabelLookup
open Mettapedia.Languages.Metamath.MM2OrderedEventVerifier
open Mettapedia.Languages.Metamath.MM2SourceActionExecution
open Mettapedia.Languages.Metamath.MM2SourceActionKindDispatch
open Mettapedia.Languages.Metamath.MM2SourceActionRuleInventory
open Mettapedia.Languages.Metamath.MM2SourceAssertionExecution
open Mettapedia.Languages.Metamath.MM2SourceConstantDeclaration
open Mettapedia.Languages.Metamath.MM2SourceDVDeclaration
open Mettapedia.Languages.Metamath.MM2SourceEssentialDeclaration
open Mettapedia.Languages.Metamath.MM2SourceFloatingDeclaration
open Mettapedia.Languages.Metamath.MM2SourceFormulaValidation
open Mettapedia.Languages.Metamath.MM2SourceObjectLookup
open Mettapedia.Languages.Metamath.MM2SourceScopeExecution
open Mettapedia.Languages.Metamath.MM2SourceVariableDeclaration
open Mettapedia.Languages.Metamath.MM2SourceVariableTypecodeLookup
open Mettapedia.Languages.Metamath.MM2Transformation
open Mettapedia.Languages.Metamath.SourceGSLTOperations

/-- Executable projection of the normal verifier transformation. -/
def baseVerifierProgram (source : MetamathVerifierGSLT) : List Atom :=
  normalVerifierInternalRows ++
    (orderedSourceEventPreludeRules ++
      source.operations.flatMap verifierRulesForNormalSlice)

theorem baseVerifierProgram_eq_transform (source : MetamathVerifierGSLT)
    (target : MM2Target) :
    baseVerifierProgram source =
      (transformNormalVerifierSlice source target).program := by
  rfl

/-- Verifier-owned compressed source rules selected by one operation. -/
def compressedVerifierSourceRulesForOperation :
    SourceOperation → List Atom
  | .checkTheoremCompressed => compressedOrderedActivationRules
  | _ => []

/-- Verifier-owned compressed runtime rows selected by one operation. -/
def compressedVerifierRuntimeRowsForOperation :
    SourceOperation → List Atom
  | .checkTheoremCompressed =>
      compressedSpeculativeVerifierRuleRows ++
        [compressedSpeculativeVerifierRuleEnd] ++
        compressedSpeculativeVerifierStaticRows ++
        compressedNormalHandoffRuleRows ++
        [compressedNormalHandoffRuleEnd] ++
        compressedNormalDispatchBridgeRows ++
        [compressedDispatchReloadCaptureRow]
  | _ => []

/-- Compressed source-rule inventory derived from the supplied operation
spine. -/
def compressedVerifierSourceExtension
    (source : MetamathVerifierGSLT) : List Atom :=
  source.operations.flatMap compressedVerifierSourceRulesForOperation

/-- Compressed runtime inventory derived from the supplied operation spine. -/
def compressedVerifierRuntimeExtension
    (source : MetamathVerifierGSLT) : List Atom :=
  source.operations.flatMap compressedVerifierRuntimeRowsForOperation

/-- No compressed runtime row of the authored verifier is a normal body cursor. -/
theorem compressedVerifierRuntimeExtension_no_normal_body_carrier :
    (compressedVerifierRuntimeExtension authoredMetamathVerifierGSLT).all
      (fun a => !MM2SourceEventTransformation.isNormalBodyCarrierShape a) = true := by
  decide +kernel

/-- No compressed runtime row of the authored verifier contains a variable-headed expression. -/
theorem compressedVerifierRuntimeExtension_fixedExpressionHeads :
    (compressedVerifierRuntimeExtension authoredMetamathVerifierGSLT).all
      ProcessCalculi.MORK.Conformance.Computable.fixedExpressionHeads = true := by
  decide +kernel

/-- Maintained normal verifier plus the source-action and compressed
extensions. -/
def verifierProgram (source : MetamathVerifierGSLT) : List Atom :=
  baseVerifierProgram source ++
    sourceActionVerifierExtensionProgramWith normalProofMachineRuleInventory
      (normalLabelLookupSourceRules ++
        compressedVerifierSourceExtension source) ++
      normalLabelLookupStaticRows ++
      compressedVerifierRuntimeExtension source

theorem verifierProgram_eq_transform_extension
    (source : MetamathVerifierGSLT) (target : MM2Target) :
    verifierProgram source =
      (transformNormalVerifierSlice source target).program ++
        sourceActionVerifierExtensionProgramWith
          normalProofMachineRuleInventory
          (normalLabelLookupSourceRules ++
            compressedVerifierSourceExtension source) ++
          normalLabelLookupStaticRows ++
          compressedVerifierRuntimeExtension source := by
  rw [verifierProgram, baseVerifierProgram_eq_transform source target]

/-- The single database- and proof-independent verifier transformation
output.  Normal and compressed machinery coexist in this fixed program; no
statement, proof payload, pathname, or fixture identity selects a variant. -/
def genericVerifierProgram (source : MetamathVerifierGSLT) : List Atom :=
  (normalVerifierInternalRows ++
      [sourceEventBootstrapRule, sourceEventDispatchRule,
        sourceTheoremStartRule]) ++
    compressedNormalSourceActionExtension
      (constantDeclarationRules ++ variableDeclarationOwnRules ++
        scopeExecutionRules ++ floatingDeclarationOwnRules ++
        essentialDeclarationOwnRules ++ formulaValidationRules ++
        variableTypecodeLookupRules ++
        dvDeclarationExtensionRules ++
        nativeAssertionVerifierRules ++
        normalLabelLookupSourceRules ++
        compressedVerifierSourceExtension source) ++
      objectLookupStaticRows ++ constantDeclarationStaticRows ++
      variableDeclarationStaticRows ++ scopeExecutionStaticRows ++
      floatingDeclarationStaticRows ++
      essentialDeclarationStaticRows ++
      dvDeclarationExtensionStaticRows ++
      nativeAssertionVerifierStaticRows ++
      normalLabelLookupStaticRows ++
      compressedVerifierRuntimeExtension source

#print axioms baseVerifierProgram_eq_transform
#print axioms verifierProgram_eq_transform_extension

end Mettapedia.Languages.Metamath.MM2VerifierProgram

end
