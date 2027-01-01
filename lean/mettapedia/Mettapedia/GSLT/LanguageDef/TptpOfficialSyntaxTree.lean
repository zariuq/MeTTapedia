module

public meta import Mettapedia.Data.List.LabelChunkProof
public import Mettapedia.GSLT.LanguageDef.RewriteFreeLanguage
public import Mettapedia.GSLT.LanguageDef.IndexedConstructorSignature
public import Mettapedia.GSLT.LanguageDef.CarrierWellSorted
public import Mettapedia.OSLF.MeTTaIL.ContextualStep
public import Mettapedia.OSLF.Framework.TypeSynthesis
public import Mettapedia.OSLF.Framework.ConstructorCategory
public import Mettapedia.GSLT.LanguageDef.TotalGSLT
public import Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor
public import Mettapedia.GSLT.LanguageDef.CanonicalWire

/-!
# Static concrete-syntax migration snapshot for TPTP v9.2.0.0

This inert carrier records a table previously generated from the regular
productions of the TPTP `SyntaxBNF`.  No theorem in this module establishes
that external-source correspondence.  The declarations and validation proofs
below are therefore conditional facts about this static table, not evidence
for a native TPTP parser-generation pipeline.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.TptpOfficialSyntaxTree

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.Framework.ConstructorCategory
open Mettapedia.GSLT.LanguageDef.TotalGSLT
open Mettapedia.GSLT.LanguageDef.CarrierWellSorted
open Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor

local notation "a" =>
  (fun (name : String) (args : optParam (List Pattern) []) => Pattern.apply name args)

def sourceDigest : String := "f47940c43c23ed5ed8633a3b74a2847648d5ab794669430c8f0c38f138e61df6"

def types : List TypeDecl := [
  { name := "Integer", carrier := .builtinInt },
  "NodeLabel",
  "SyntaxTree"
]

set_option maxRecDepth 10000

/-- The fixed table length is checked once, before interpreting the row indices. -/
theorem typeTableLength : types.length = 3 := by decide

local notation "sort_Integer" => (Fin.cast typeTableLength.symm (0 : Fin 3))
local notation "sort_NodeLabel" => (Fin.cast typeTableLength.symm (1 : Fin 3))
local notation "sort_SyntaxTree" => (Fin.cast typeTableLength.symm (2 : Fin 3))
local notation "parameter" => (@IndexedConstructorSignature.Parameter.mk types)
local notation "constructor" => (@IndexedConstructorSignature.Constructor.mk types)
local notation "labelConstructor" => (fun label =>
  @IndexedConstructorSignature.Constructor.mk types label sort_NodeLabel [])

certified_flat_label_chunks constructors as constructorLabelOrder
  via (fun row : IndexedConstructorSignature.Constructor types => row.label) from [
  [constructor "tptp-cst:codepoint" sort_SyntaxTree [parameter "value" sort_Integer]] ++ [constructor "tptp-cst:cons" sort_SyntaxTree [parameter "first" sort_SyntaxTree, parameter "rest" sort_SyntaxTree]] ++ (List.map labelConstructor [
    "tptp-cst:label-back-quoted",
    "tptp-cst:label-defined-word",
    "tptp-cst:label-distinct-object",
    "tptp-cst:label-integer",
    "tptp-cst:label-lower-word",
    "tptp-cst:label-rational",
    "tptp-cst:label-real",
    "tptp-cst:label-single-quoted",
    "tptp-cst:label-system-word",
    "tptp-cst:label-tptp92-alt-annotated-formula-1",
    "tptp-cst:label-tptp92-alt-annotated-formula-2",
    "tptp-cst:label-tptp92-alt-annotated-formula-3",
    "tptp-cst:label-tptp92-alt-annotated-formula-4",
    "tptp-cst:label-tptp92-alt-annotated-formula-5"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-annotated-formula-6",
    "tptp-cst:label-tptp92-alt-annotations-1",
    "tptp-cst:label-tptp92-alt-annotations-2",
    "tptp-cst:label-tptp92-alt-assignment-1",
    "tptp-cst:label-tptp92-alt-assoc-connective-1",
    "tptp-cst:label-tptp92-alt-assoc-connective-2",
    "tptp-cst:label-tptp92-alt-atom-1",
    "tptp-cst:label-tptp92-alt-atom-2",
    "tptp-cst:label-tptp92-alt-atomic-defined-word-1",
    "tptp-cst:label-tptp92-alt-atomic-system-word-1",
    "tptp-cst:label-tptp92-alt-atomic-word-1",
    "tptp-cst:label-tptp92-alt-atomic-word-2",
    "tptp-cst:label-tptp92-alt-atomic-word-3",
    "tptp-cst:label-tptp92-alt-cnf-annotated-1",
    "tptp-cst:label-tptp92-alt-cnf-disjunction-1",
    "tptp-cst:label-tptp92-alt-cnf-disjunction-2"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-cnf-formula-1",
    "tptp-cst:label-tptp92-alt-cnf-formula-2",
    "tptp-cst:label-tptp92-alt-cnf-literal-1",
    "tptp-cst:label-tptp92-alt-cnf-literal-2",
    "tptp-cst:label-tptp92-alt-cnf-literal-3",
    "tptp-cst:label-tptp92-alt-cnf-literal-4",
    "tptp-cst:label-tptp92-alt-cnf-literal-corpus-parenthesized",
    "tptp-cst:label-tptp92-alt-comma-fof-logic-formula-1",
    "tptp-cst:label-tptp92-alt-comma-general-term-1",
    "tptp-cst:label-tptp92-alt-comma-parent-info-1",
    "tptp-cst:label-tptp92-alt-comma-tff-term-1",
    "tptp-cst:label-tptp92-alt-comma-thf-logic-formula-1",
    "tptp-cst:label-tptp92-alt-constant-1",
    "tptp-cst:label-tptp92-alt-creator-name-1",
    "tptp-cst:label-tptp92-alt-creator-source-1",
    "tptp-cst:label-tptp92-alt-dag-source-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-dag-source-2",
    "tptp-cst:label-tptp92-alt-def-or-sys-constant-1",
    "tptp-cst:label-tptp92-alt-def-or-sys-constant-2",
    "tptp-cst:label-tptp92-alt-defined-constant-1",
    "tptp-cst:label-tptp92-alt-defined-functor-1",
    "tptp-cst:label-tptp92-alt-defined-infix-pred-1",
    "tptp-cst:label-tptp92-alt-defined-term-1",
    "tptp-cst:label-tptp92-alt-defined-term-2",
    "tptp-cst:label-tptp92-alt-defined-type-1",
    "tptp-cst:label-tptp92-alt-external-source-1",
    "tptp-cst:label-tptp92-alt-external-source-2",
    "tptp-cst:label-tptp92-alt-external-source-3",
    "tptp-cst:label-tptp92-alt-file-info-1",
    "tptp-cst:label-tptp92-alt-file-info-2",
    "tptp-cst:label-tptp92-alt-file-name-1",
    "tptp-cst:label-tptp92-alt-file-source-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-fof-and-formula-1",
    "tptp-cst:label-tptp92-alt-fof-and-formula-2",
    "tptp-cst:label-tptp92-alt-fof-annotated-1",
    "tptp-cst:label-tptp92-alt-fof-arguments-1",
    "tptp-cst:label-tptp92-alt-fof-arguments-2",
    "tptp-cst:label-tptp92-alt-fof-atomic-formula-1",
    "tptp-cst:label-tptp92-alt-fof-atomic-formula-2",
    "tptp-cst:label-tptp92-alt-fof-atomic-formula-3",
    "tptp-cst:label-tptp92-alt-fof-binary-assoc-1",
    "tptp-cst:label-tptp92-alt-fof-binary-assoc-2",
    "tptp-cst:label-tptp92-alt-fof-binary-formula-1",
    "tptp-cst:label-tptp92-alt-fof-binary-formula-2",
    "tptp-cst:label-tptp92-alt-fof-binary-nonassoc-1",
    "tptp-cst:label-tptp92-alt-fof-defined-atomic-formula-1",
    "tptp-cst:label-tptp92-alt-fof-defined-atomic-formula-2",
    "tptp-cst:label-tptp92-alt-fof-defined-atomic-term-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-fof-defined-infix-formula-1",
    "tptp-cst:label-tptp92-alt-fof-defined-plain-formula-1",
    "tptp-cst:label-tptp92-alt-fof-defined-plain-term-1",
    "tptp-cst:label-tptp92-alt-fof-defined-plain-term-2",
    "tptp-cst:label-tptp92-alt-fof-defined-term-1",
    "tptp-cst:label-tptp92-alt-fof-defined-term-2",
    "tptp-cst:label-tptp92-alt-fof-formula-1",
    "tptp-cst:label-tptp92-alt-fof-formula-2",
    "tptp-cst:label-tptp92-alt-fof-formula-tuple-1",
    "tptp-cst:label-tptp92-alt-fof-formula-tuple-2",
    "tptp-cst:label-tptp92-alt-fof-formula-tuple-list-1",
    "tptp-cst:label-tptp92-alt-fof-function-term-1",
    "tptp-cst:label-tptp92-alt-fof-function-term-2",
    "tptp-cst:label-tptp92-alt-fof-function-term-3",
    "tptp-cst:label-tptp92-alt-fof-infix-unary-1",
    "tptp-cst:label-tptp92-alt-fof-logic-formula-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-fof-logic-formula-2",
    "tptp-cst:label-tptp92-alt-fof-logic-formula-3",
    "tptp-cst:label-tptp92-alt-fof-or-formula-1",
    "tptp-cst:label-tptp92-alt-fof-or-formula-2",
    "tptp-cst:label-tptp92-alt-fof-plain-atomic-formula-1",
    "tptp-cst:label-tptp92-alt-fof-plain-term-1",
    "tptp-cst:label-tptp92-alt-fof-plain-term-2",
    "tptp-cst:label-tptp92-alt-fof-quantified-formula-1",
    "tptp-cst:label-tptp92-alt-fof-quantifier-1",
    "tptp-cst:label-tptp92-alt-fof-quantifier-2",
    "tptp-cst:label-tptp92-alt-fof-sequent-1",
    "tptp-cst:label-tptp92-alt-fof-sequent-2",
    "tptp-cst:label-tptp92-alt-fof-system-atomic-formula-1",
    "tptp-cst:label-tptp92-alt-fof-system-term-1",
    "tptp-cst:label-tptp92-alt-fof-system-term-2",
    "tptp-cst:label-tptp92-alt-fof-term-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-fof-term-2",
    "tptp-cst:label-tptp92-alt-fof-unary-formula-1",
    "tptp-cst:label-tptp92-alt-fof-unary-formula-2",
    "tptp-cst:label-tptp92-alt-fof-unit-formula-1",
    "tptp-cst:label-tptp92-alt-fof-unit-formula-2",
    "tptp-cst:label-tptp92-alt-fof-unitary-formula-1",
    "tptp-cst:label-tptp92-alt-fof-unitary-formula-2",
    "tptp-cst:label-tptp92-alt-fof-unitary-formula-3",
    "tptp-cst:label-tptp92-alt-fof-variable-list-1",
    "tptp-cst:label-tptp92-alt-fof-variable-list-2",
    "tptp-cst:label-tptp92-alt-formula-data-1",
    "tptp-cst:label-tptp92-alt-formula-data-2",
    "tptp-cst:label-tptp92-alt-formula-data-3",
    "tptp-cst:label-tptp92-alt-formula-data-4",
    "tptp-cst:label-tptp92-alt-formula-data-5",
    "tptp-cst:label-tptp92-alt-formula-role-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-formula-role-2",
    "tptp-cst:label-tptp92-alt-formula-selection-1",
    "tptp-cst:label-tptp92-alt-formula-selection-2",
    "tptp-cst:label-tptp92-alt-functor-1",
    "tptp-cst:label-tptp92-alt-general-data-1",
    "tptp-cst:label-tptp92-alt-general-data-2",
    "tptp-cst:label-tptp92-alt-general-data-3",
    "tptp-cst:label-tptp92-alt-general-data-4",
    "tptp-cst:label-tptp92-alt-general-data-5",
    "tptp-cst:label-tptp92-alt-general-data-6",
    "tptp-cst:label-tptp92-alt-general-function-1",
    "tptp-cst:label-tptp92-alt-general-list-1",
    "tptp-cst:label-tptp92-alt-general-list-2",
    "tptp-cst:label-tptp92-alt-general-term-1",
    "tptp-cst:label-tptp92-alt-general-term-2",
    "tptp-cst:label-tptp92-alt-general-term-3"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-general-terms-1",
    "tptp-cst:label-tptp92-alt-gentzen-arrow-1",
    "tptp-cst:label-tptp92-alt-identical-1",
    "tptp-cst:label-tptp92-alt-include-1",
    "tptp-cst:label-tptp92-alt-include-optionals-1",
    "tptp-cst:label-tptp92-alt-include-optionals-2",
    "tptp-cst:label-tptp92-alt-include-optionals-3",
    "tptp-cst:label-tptp92-alt-inference-record-1",
    "tptp-cst:label-tptp92-alt-inference-rule-1",
    "tptp-cst:label-tptp92-alt-infix-equality-1",
    "tptp-cst:label-tptp92-alt-infix-inequality-1",
    "tptp-cst:label-tptp92-alt-internal-source-1",
    "tptp-cst:label-tptp92-alt-intro-type-1",
    "tptp-cst:label-tptp92-alt-name-1",
    "tptp-cst:label-tptp92-alt-name-2",
    "tptp-cst:label-tptp92-alt-name-list-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-name-list-2",
    "tptp-cst:label-tptp92-alt-nhf-key-pair-1",
    "tptp-cst:label-tptp92-alt-nhf-long-connective-1",
    "tptp-cst:label-tptp92-alt-nhf-long-connective-2",
    "tptp-cst:label-tptp92-alt-nhf-parameter-1",
    "tptp-cst:label-tptp92-alt-nhf-parameter-2",
    "tptp-cst:label-tptp92-alt-nhf-parameter-list-1",
    "tptp-cst:label-tptp92-alt-nhf-parameter-list-2",
    "tptp-cst:label-tptp92-alt-nonassoc-connective-1",
    "tptp-cst:label-tptp92-alt-nonassoc-connective-2",
    "tptp-cst:label-tptp92-alt-nonassoc-connective-3",
    "tptp-cst:label-tptp92-alt-nonassoc-connective-4",
    "tptp-cst:label-tptp92-alt-nonassoc-connective-5",
    "tptp-cst:label-tptp92-alt-nonassoc-connective-6",
    "tptp-cst:label-tptp92-alt-nothing-1",
    "tptp-cst:label-tptp92-alt-ntf-connective-name-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-ntf-index-1",
    "tptp-cst:label-tptp92-alt-ntf-short-connective-1",
    "tptp-cst:label-tptp92-alt-ntf-short-connective-2",
    "tptp-cst:label-tptp92-alt-ntf-short-connective-3",
    "tptp-cst:label-tptp92-alt-ntf-short-connective-4",
    "tptp-cst:label-tptp92-alt-number-1",
    "tptp-cst:label-tptp92-alt-number-2",
    "tptp-cst:label-tptp92-alt-number-3",
    "tptp-cst:label-tptp92-alt-nxf-atom-1",
    "tptp-cst:label-tptp92-alt-nxf-key-pair-1",
    "tptp-cst:label-tptp92-alt-nxf-long-connective-1",
    "tptp-cst:label-tptp92-alt-nxf-long-connective-2",
    "tptp-cst:label-tptp92-alt-nxf-parameter-1",
    "tptp-cst:label-tptp92-alt-nxf-parameter-2",
    "tptp-cst:label-tptp92-alt-nxf-parameter-list-1",
    "tptp-cst:label-tptp92-alt-nxf-parameter-list-2"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-optional-info-1",
    "tptp-cst:label-tptp92-alt-optional-info-2",
    "tptp-cst:label-tptp92-alt-parent-details-1",
    "tptp-cst:label-tptp92-alt-parent-details-2",
    "tptp-cst:label-tptp92-alt-parent-info-1",
    "tptp-cst:label-tptp92-alt-parent-list-1",
    "tptp-cst:label-tptp92-alt-parents-1",
    "tptp-cst:label-tptp92-alt-parents-2",
    "tptp-cst:label-tptp92-alt-source-1",
    "tptp-cst:label-tptp92-alt-source-2",
    "tptp-cst:label-tptp92-alt-source-3",
    "tptp-cst:label-tptp92-alt-source-4",
    "tptp-cst:label-tptp92-alt-source-5",
    "tptp-cst:label-tptp92-alt-sources-1",
    "tptp-cst:label-tptp92-alt-sources-2",
    "tptp-cst:label-tptp92-alt-space-name-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-subtype-sign-1",
    "tptp-cst:label-tptp92-alt-system-constant-1",
    "tptp-cst:label-tptp92-alt-system-functor-1",
    "tptp-cst:label-tptp92-alt-tcf-annotated-1",
    "tptp-cst:label-tptp92-alt-tcf-formula-1",
    "tptp-cst:label-tptp92-alt-tcf-formula-2",
    "tptp-cst:label-tptp92-alt-tcf-logic-formula-1",
    "tptp-cst:label-tptp92-alt-tcf-logic-formula-2",
    "tptp-cst:label-tptp92-alt-tcf-quantified-formula-1",
    "tptp-cst:label-tptp92-alt-tf1-quantified-type-1",
    "tptp-cst:label-tptp92-alt-tff-and-formula-1",
    "tptp-cst:label-tptp92-alt-tff-and-formula-2",
    "tptp-cst:label-tptp92-alt-tff-annotated-1",
    "tptp-cst:label-tptp92-alt-tff-arguments-1",
    "tptp-cst:label-tptp92-alt-tff-atom-typing-1",
    "tptp-cst:label-tptp92-alt-tff-atom-typing-2"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-tff-atom-typing-list-1",
    "tptp-cst:label-tptp92-alt-tff-atom-typing-list-2",
    "tptp-cst:label-tptp92-alt-tff-atomic-formula-1",
    "tptp-cst:label-tptp92-alt-tff-atomic-formula-2",
    "tptp-cst:label-tptp92-alt-tff-atomic-formula-3",
    "tptp-cst:label-tptp92-alt-tff-atomic-type-1",
    "tptp-cst:label-tptp92-alt-tff-atomic-type-2",
    "tptp-cst:label-tptp92-alt-tff-atomic-type-3",
    "tptp-cst:label-tptp92-alt-tff-atomic-type-4",
    "tptp-cst:label-tptp92-alt-tff-atomic-type-5",
    "tptp-cst:label-tptp92-alt-tff-atomic-type-6",
    "tptp-cst:label-tptp92-alt-tff-binary-assoc-1",
    "tptp-cst:label-tptp92-alt-tff-binary-assoc-2",
    "tptp-cst:label-tptp92-alt-tff-binary-formula-1",
    "tptp-cst:label-tptp92-alt-tff-binary-formula-2",
    "tptp-cst:label-tptp92-alt-tff-binary-nonassoc-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-tff-defined-atomic-1",
    "tptp-cst:label-tptp92-alt-tff-defined-infix-1",
    "tptp-cst:label-tptp92-alt-tff-defined-plain-1",
    "tptp-cst:label-tptp92-alt-tff-defined-plain-2",
    "tptp-cst:label-tptp92-alt-tff-defined-plain-3",
    "tptp-cst:label-tptp92-alt-tff-defined-plain-4",
    "tptp-cst:label-tptp92-alt-tff-formula-1",
    "tptp-cst:label-tptp92-alt-tff-formula-2",
    "tptp-cst:label-tptp92-alt-tff-formula-3",
    "tptp-cst:label-tptp92-alt-tff-infix-unary-1",
    "tptp-cst:label-tptp92-alt-tff-logic-formula-1",
    "tptp-cst:label-tptp92-alt-tff-logic-formula-2",
    "tptp-cst:label-tptp92-alt-tff-logic-formula-3",
    "tptp-cst:label-tptp92-alt-tff-logic-formula-4",
    "tptp-cst:label-tptp92-alt-tff-logic-formula-5",
    "tptp-cst:label-tptp92-alt-tff-logic-formula-6"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-tff-mapping-type-1",
    "tptp-cst:label-tptp92-alt-tff-monotype-1",
    "tptp-cst:label-tptp92-alt-tff-monotype-2",
    "tptp-cst:label-tptp92-alt-tff-monotype-3",
    "tptp-cst:label-tptp92-alt-tff-non-atomic-type-1",
    "tptp-cst:label-tptp92-alt-tff-non-atomic-type-2",
    "tptp-cst:label-tptp92-alt-tff-non-atomic-type-3",
    "tptp-cst:label-tptp92-alt-tff-or-formula-1",
    "tptp-cst:label-tptp92-alt-tff-or-formula-2",
    "tptp-cst:label-tptp92-alt-tff-plain-atomic-1",
    "tptp-cst:label-tptp92-alt-tff-plain-atomic-2",
    "tptp-cst:label-tptp92-alt-tff-prefix-unary-1",
    "tptp-cst:label-tptp92-alt-tff-preunit-formula-1",
    "tptp-cst:label-tptp92-alt-tff-preunit-formula-2",
    "tptp-cst:label-tptp92-alt-tff-quantified-formula-1",
    "tptp-cst:label-tptp92-alt-tff-quantifier-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-tff-quantifier-2",
    "tptp-cst:label-tptp92-alt-tff-subtype-1",
    "tptp-cst:label-tptp92-alt-tff-system-atomic-1",
    "tptp-cst:label-tptp92-alt-tff-system-atomic-2",
    "tptp-cst:label-tptp92-alt-tff-term-1",
    "tptp-cst:label-tptp92-alt-tff-term-2",
    "tptp-cst:label-tptp92-alt-tff-term-3",
    "tptp-cst:label-tptp92-alt-tff-top-level-type-1",
    "tptp-cst:label-tptp92-alt-tff-top-level-type-2",
    "tptp-cst:label-tptp92-alt-tff-type-arguments-1",
    "tptp-cst:label-tptp92-alt-tff-type-arguments-2",
    "tptp-cst:label-tptp92-alt-tff-type-list-1",
    "tptp-cst:label-tptp92-alt-tff-type-list-2",
    "tptp-cst:label-tptp92-alt-tff-typed-variable-1",
    "tptp-cst:label-tptp92-alt-tff-unary-connective-1",
    "tptp-cst:label-tptp92-alt-tff-unary-connective-2"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-tff-unary-formula-1",
    "tptp-cst:label-tptp92-alt-tff-unary-formula-2",
    "tptp-cst:label-tptp92-alt-tff-unit-formula-1",
    "tptp-cst:label-tptp92-alt-tff-unit-formula-2",
    "tptp-cst:label-tptp92-alt-tff-unit-formula-3",
    "tptp-cst:label-tptp92-alt-tff-unitary-formula-1",
    "tptp-cst:label-tptp92-alt-tff-unitary-formula-2",
    "tptp-cst:label-tptp92-alt-tff-unitary-formula-3",
    "tptp-cst:label-tptp92-alt-tff-unitary-formula-4",
    "tptp-cst:label-tptp92-alt-tff-unitary-term-1",
    "tptp-cst:label-tptp92-alt-tff-unitary-term-2",
    "tptp-cst:label-tptp92-alt-tff-unitary-term-3",
    "tptp-cst:label-tptp92-alt-tff-unitary-term-4",
    "tptp-cst:label-tptp92-alt-tff-unitary-term-5",
    "tptp-cst:label-tptp92-alt-tff-unitary-type-1",
    "tptp-cst:label-tptp92-alt-tff-unitary-type-2"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-tff-variable-1",
    "tptp-cst:label-tptp92-alt-tff-variable-2",
    "tptp-cst:label-tptp92-alt-tff-variable-list-1",
    "tptp-cst:label-tptp92-alt-tff-variable-list-2",
    "tptp-cst:label-tptp92-alt-tff-xprod-type-1",
    "tptp-cst:label-tptp92-alt-tff-xprod-type-2",
    "tptp-cst:label-tptp92-alt-th0-quantifier-1",
    "tptp-cst:label-tptp92-alt-th0-quantifier-2",
    "tptp-cst:label-tptp92-alt-th0-quantifier-3",
    "tptp-cst:label-tptp92-alt-th1-defined-term-1",
    "tptp-cst:label-tptp92-alt-th1-defined-term-2",
    "tptp-cst:label-tptp92-alt-th1-defined-term-3",
    "tptp-cst:label-tptp92-alt-th1-defined-term-4",
    "tptp-cst:label-tptp92-alt-th1-defined-term-5",
    "tptp-cst:label-tptp92-alt-theory-1",
    "tptp-cst:label-tptp92-alt-theory-name-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-thf-and-formula-1",
    "tptp-cst:label-tptp92-alt-thf-and-formula-2",
    "tptp-cst:label-tptp92-alt-thf-annotated-1",
    "tptp-cst:label-tptp92-alt-thf-apply-formula-1",
    "tptp-cst:label-tptp92-alt-thf-apply-formula-2",
    "tptp-cst:label-tptp92-alt-thf-apply-type-1",
    "tptp-cst:label-tptp92-alt-thf-arguments-1",
    "tptp-cst:label-tptp92-alt-thf-atom-typing-1",
    "tptp-cst:label-tptp92-alt-thf-atom-typing-2",
    "tptp-cst:label-tptp92-alt-thf-atom-typing-list-1",
    "tptp-cst:label-tptp92-alt-thf-atom-typing-list-2",
    "tptp-cst:label-tptp92-alt-thf-atomic-formula-1",
    "tptp-cst:label-tptp92-alt-thf-atomic-formula-2",
    "tptp-cst:label-tptp92-alt-thf-atomic-formula-3",
    "tptp-cst:label-tptp92-alt-thf-atomic-formula-4",
    "tptp-cst:label-tptp92-alt-thf-binary-assoc-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-thf-binary-assoc-2",
    "tptp-cst:label-tptp92-alt-thf-binary-assoc-3",
    "tptp-cst:label-tptp92-alt-thf-binary-formula-1",
    "tptp-cst:label-tptp92-alt-thf-binary-formula-2",
    "tptp-cst:label-tptp92-alt-thf-binary-formula-3",
    "tptp-cst:label-tptp92-alt-thf-binary-nonassoc-1",
    "tptp-cst:label-tptp92-alt-thf-binary-type-1",
    "tptp-cst:label-tptp92-alt-thf-binary-type-2",
    "tptp-cst:label-tptp92-alt-thf-binary-type-3",
    "tptp-cst:label-tptp92-alt-thf-conn-term-1",
    "tptp-cst:label-tptp92-alt-thf-conn-term-2",
    "tptp-cst:label-tptp92-alt-thf-conn-term-3",
    "tptp-cst:label-tptp92-alt-thf-conn-term-4",
    "tptp-cst:label-tptp92-alt-thf-conn-term-5",
    "tptp-cst:label-tptp92-alt-thf-defined-atomic-1",
    "tptp-cst:label-tptp92-alt-thf-defined-atomic-2"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-thf-defined-atomic-3",
    "tptp-cst:label-tptp92-alt-thf-defined-atomic-4",
    "tptp-cst:label-tptp92-alt-thf-defined-atomic-5",
    "tptp-cst:label-tptp92-alt-thf-defined-infix-1",
    "tptp-cst:label-tptp92-alt-thf-defined-term-1",
    "tptp-cst:label-tptp92-alt-thf-defined-term-2",
    "tptp-cst:label-tptp92-alt-thf-definition-1",
    "tptp-cst:label-tptp92-alt-thf-fof-function-1",
    "tptp-cst:label-tptp92-alt-thf-fof-function-2",
    "tptp-cst:label-tptp92-alt-thf-fof-function-3",
    "tptp-cst:label-tptp92-alt-thf-formula-1",
    "tptp-cst:label-tptp92-alt-thf-formula-2",
    "tptp-cst:label-tptp92-alt-thf-formula-3",
    "tptp-cst:label-tptp92-alt-thf-formula-list-1",
    "tptp-cst:label-tptp92-alt-thf-infix-unary-1",
    "tptp-cst:label-tptp92-alt-thf-let-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-thf-let-defn-1",
    "tptp-cst:label-tptp92-alt-thf-let-defn-list-1",
    "tptp-cst:label-tptp92-alt-thf-let-defn-list-2",
    "tptp-cst:label-tptp92-alt-thf-let-defns-1",
    "tptp-cst:label-tptp92-alt-thf-let-defns-2",
    "tptp-cst:label-tptp92-alt-thf-let-types-1",
    "tptp-cst:label-tptp92-alt-thf-let-types-2",
    "tptp-cst:label-tptp92-alt-thf-logic-formula-1",
    "tptp-cst:label-tptp92-alt-thf-logic-formula-2",
    "tptp-cst:label-tptp92-alt-thf-logic-formula-3",
    "tptp-cst:label-tptp92-alt-thf-logic-formula-4",
    "tptp-cst:label-tptp92-alt-thf-logic-formula-5",
    "tptp-cst:label-tptp92-alt-thf-logic-formula-6",
    "tptp-cst:label-tptp92-alt-thf-mapping-type-1",
    "tptp-cst:label-tptp92-alt-thf-mapping-type-2",
    "tptp-cst:label-tptp92-alt-thf-or-formula-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-thf-or-formula-2",
    "tptp-cst:label-tptp92-alt-thf-plain-atomic-1",
    "tptp-cst:label-tptp92-alt-thf-plain-atomic-2",
    "tptp-cst:label-tptp92-alt-thf-prefix-unary-1",
    "tptp-cst:label-tptp92-alt-thf-preunit-formula-1",
    "tptp-cst:label-tptp92-alt-thf-preunit-formula-2",
    "tptp-cst:label-tptp92-alt-thf-quantification-1",
    "tptp-cst:label-tptp92-alt-thf-quantified-formula-1",
    "tptp-cst:label-tptp92-alt-thf-quantifier-1",
    "tptp-cst:label-tptp92-alt-thf-quantifier-2",
    "tptp-cst:label-tptp92-alt-thf-quantifier-3",
    "tptp-cst:label-tptp92-alt-thf-sequent-1",
    "tptp-cst:label-tptp92-alt-thf-subtype-1",
    "tptp-cst:label-tptp92-alt-thf-system-atomic-1",
    "tptp-cst:label-tptp92-alt-thf-top-level-type-1",
    "tptp-cst:label-tptp92-alt-thf-top-level-type-2"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-thf-top-level-type-3",
    "tptp-cst:label-tptp92-alt-thf-tuple-1",
    "tptp-cst:label-tptp92-alt-thf-tuple-2",
    "tptp-cst:label-tptp92-alt-thf-typed-variable-1",
    "tptp-cst:label-tptp92-alt-thf-unary-connective-1",
    "tptp-cst:label-tptp92-alt-thf-unary-connective-2",
    "tptp-cst:label-tptp92-alt-thf-unary-formula-1",
    "tptp-cst:label-tptp92-alt-thf-unary-formula-2",
    "tptp-cst:label-tptp92-alt-thf-union-type-1",
    "tptp-cst:label-tptp92-alt-thf-union-type-2",
    "tptp-cst:label-tptp92-alt-thf-unit-formula-1",
    "tptp-cst:label-tptp92-alt-thf-unit-formula-2",
    "tptp-cst:label-tptp92-alt-thf-unit-formula-3",
    "tptp-cst:label-tptp92-alt-thf-unitary-formula-1",
    "tptp-cst:label-tptp92-alt-thf-unitary-formula-2",
    "tptp-cst:label-tptp92-alt-thf-unitary-formula-3"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-thf-unitary-formula-4",
    "tptp-cst:label-tptp92-alt-thf-unitary-term-1",
    "tptp-cst:label-tptp92-alt-thf-unitary-term-2",
    "tptp-cst:label-tptp92-alt-thf-unitary-term-3",
    "tptp-cst:label-tptp92-alt-thf-unitary-type-1",
    "tptp-cst:label-tptp92-alt-thf-variable-list-1",
    "tptp-cst:label-tptp92-alt-thf-variable-list-2",
    "tptp-cst:label-tptp92-alt-thf-xprod-type-1",
    "tptp-cst:label-tptp92-alt-thf-xprod-type-2",
    "tptp-cst:label-tptp92-alt-tpi-annotated-1",
    "tptp-cst:label-tptp92-alt-tpi-formula-1",
    "tptp-cst:label-tptp92-alt-tptp-file-1",
    "tptp-cst:label-tptp92-alt-tptp-input-1",
    "tptp-cst:label-tptp92-alt-tptp-input-2",
    "tptp-cst:label-tptp92-alt-txf-definition-1",
    "tptp-cst:label-tptp92-alt-txf-let-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-txf-let-defn-1",
    "tptp-cst:label-tptp92-alt-txf-let-defn-list-1",
    "tptp-cst:label-tptp92-alt-txf-let-defn-list-2",
    "tptp-cst:label-tptp92-alt-txf-let-defns-1",
    "tptp-cst:label-tptp92-alt-txf-let-defns-2",
    "tptp-cst:label-tptp92-alt-txf-let-lhs-1",
    "tptp-cst:label-tptp92-alt-txf-let-lhs-2",
    "tptp-cst:label-tptp92-alt-txf-let-types-1",
    "tptp-cst:label-tptp92-alt-txf-let-types-2",
    "tptp-cst:label-tptp92-alt-txf-sequent-1",
    "tptp-cst:label-tptp92-alt-txf-tuple-1",
    "tptp-cst:label-tptp92-alt-txf-tuple-2",
    "tptp-cst:label-tptp92-alt-txf-tuple-type-1",
    "tptp-cst:label-tptp92-alt-txf-unitary-formula-1",
    "tptp-cst:label-tptp92-alt-type-constant-1",
    "tptp-cst:label-tptp92-alt-type-functor-1"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-alt-type-quantifier-1",
    "tptp-cst:label-tptp92-alt-type-quantifier-2",
    "tptp-cst:label-tptp92-alt-unary-connective-1",
    "tptp-cst:label-tptp92-alt-untyped-atom-1",
    "tptp-cst:label-tptp92-alt-untyped-atom-2",
    "tptp-cst:label-tptp92-alt-useful-info-1",
    "tptp-cst:label-tptp92-alt-variable-1",
    "tptp-cst:label-tptp92-annotated-formula",
    "tptp-cst:label-tptp92-annotations",
    "tptp-cst:label-tptp92-assignment",
    "tptp-cst:label-tptp92-assoc-connective",
    "tptp-cst:label-tptp92-atom",
    "tptp-cst:label-tptp92-atomic-defined-word",
    "tptp-cst:label-tptp92-atomic-system-word",
    "tptp-cst:label-tptp92-atomic-word",
    "tptp-cst:label-tptp92-cnf-annotated"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-cnf-disjunction",
    "tptp-cst:label-tptp92-cnf-formula",
    "tptp-cst:label-tptp92-cnf-literal",
    "tptp-cst:label-tptp92-comma-fof-logic-formula",
    "tptp-cst:label-tptp92-comma-general-term",
    "tptp-cst:label-tptp92-comma-parent-info",
    "tptp-cst:label-tptp92-comma-tff-term",
    "tptp-cst:label-tptp92-comma-thf-logic-formula",
    "tptp-cst:label-tptp92-constant",
    "tptp-cst:label-tptp92-creator-name",
    "tptp-cst:label-tptp92-creator-source",
    "tptp-cst:label-tptp92-dag-source",
    "tptp-cst:label-tptp92-def-or-sys-constant",
    "tptp-cst:label-tptp92-defined-constant",
    "tptp-cst:label-tptp92-defined-functor",
    "tptp-cst:label-tptp92-defined-infix-pred"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-defined-term",
    "tptp-cst:label-tptp92-defined-type",
    "tptp-cst:label-tptp92-external-source",
    "tptp-cst:label-tptp92-file-info",
    "tptp-cst:label-tptp92-file-name",
    "tptp-cst:label-tptp92-file-source",
    "tptp-cst:label-tptp92-fof-and-formula",
    "tptp-cst:label-tptp92-fof-annotated",
    "tptp-cst:label-tptp92-fof-arguments",
    "tptp-cst:label-tptp92-fof-atomic-formula",
    "tptp-cst:label-tptp92-fof-binary-assoc",
    "tptp-cst:label-tptp92-fof-binary-formula",
    "tptp-cst:label-tptp92-fof-binary-nonassoc",
    "tptp-cst:label-tptp92-fof-defined-atomic-formula",
    "tptp-cst:label-tptp92-fof-defined-atomic-term",
    "tptp-cst:label-tptp92-fof-defined-infix-formula"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-fof-defined-plain-formula",
    "tptp-cst:label-tptp92-fof-defined-plain-term",
    "tptp-cst:label-tptp92-fof-defined-term",
    "tptp-cst:label-tptp92-fof-formula",
    "tptp-cst:label-tptp92-fof-formula-tuple",
    "tptp-cst:label-tptp92-fof-formula-tuple-list",
    "tptp-cst:label-tptp92-fof-function-term",
    "tptp-cst:label-tptp92-fof-infix-unary",
    "tptp-cst:label-tptp92-fof-logic-formula",
    "tptp-cst:label-tptp92-fof-or-formula",
    "tptp-cst:label-tptp92-fof-plain-atomic-formula",
    "tptp-cst:label-tptp92-fof-plain-term",
    "tptp-cst:label-tptp92-fof-quantified-formula",
    "tptp-cst:label-tptp92-fof-quantifier",
    "tptp-cst:label-tptp92-fof-sequent",
    "tptp-cst:label-tptp92-fof-system-atomic-formula"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-fof-system-term",
    "tptp-cst:label-tptp92-fof-term",
    "tptp-cst:label-tptp92-fof-unary-formula",
    "tptp-cst:label-tptp92-fof-unit-formula",
    "tptp-cst:label-tptp92-fof-unitary-formula",
    "tptp-cst:label-tptp92-fof-variable-list",
    "tptp-cst:label-tptp92-formula-data",
    "tptp-cst:label-tptp92-formula-role",
    "tptp-cst:label-tptp92-formula-selection",
    "tptp-cst:label-tptp92-functor",
    "tptp-cst:label-tptp92-general-data",
    "tptp-cst:label-tptp92-general-function",
    "tptp-cst:label-tptp92-general-list",
    "tptp-cst:label-tptp92-general-term",
    "tptp-cst:label-tptp92-general-terms",
    "tptp-cst:label-tptp92-gentzen-arrow"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-identical",
    "tptp-cst:label-tptp92-include",
    "tptp-cst:label-tptp92-include-optionals",
    "tptp-cst:label-tptp92-inference-record",
    "tptp-cst:label-tptp92-inference-rule",
    "tptp-cst:label-tptp92-infix-equality",
    "tptp-cst:label-tptp92-infix-inequality",
    "tptp-cst:label-tptp92-internal-source",
    "tptp-cst:label-tptp92-intro-type",
    "tptp-cst:label-tptp92-name",
    "tptp-cst:label-tptp92-name-list",
    "tptp-cst:label-tptp92-nhf-key-pair",
    "tptp-cst:label-tptp92-nhf-long-connective",
    "tptp-cst:label-tptp92-nhf-parameter",
    "tptp-cst:label-tptp92-nhf-parameter-list",
    "tptp-cst:label-tptp92-nonassoc-connective"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-nothing",
    "tptp-cst:label-tptp92-ntf-connective-name",
    "tptp-cst:label-tptp92-ntf-index",
    "tptp-cst:label-tptp92-ntf-short-connective",
    "tptp-cst:label-tptp92-number",
    "tptp-cst:label-tptp92-nxf-atom",
    "tptp-cst:label-tptp92-nxf-key-pair",
    "tptp-cst:label-tptp92-nxf-long-connective",
    "tptp-cst:label-tptp92-nxf-parameter",
    "tptp-cst:label-tptp92-nxf-parameter-list",
    "tptp-cst:label-tptp92-optional-info",
    "tptp-cst:label-tptp92-parent-details",
    "tptp-cst:label-tptp92-parent-info",
    "tptp-cst:label-tptp92-parent-list",
    "tptp-cst:label-tptp92-parents",
    "tptp-cst:label-tptp92-source"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-sources",
    "tptp-cst:label-tptp92-space-name",
    "tptp-cst:label-tptp92-subtype-sign",
    "tptp-cst:label-tptp92-system-constant",
    "tptp-cst:label-tptp92-system-functor",
    "tptp-cst:label-tptp92-tcf-annotated",
    "tptp-cst:label-tptp92-tcf-formula",
    "tptp-cst:label-tptp92-tcf-logic-formula",
    "tptp-cst:label-tptp92-tcf-quantified-formula",
    "tptp-cst:label-tptp92-tf1-quantified-type",
    "tptp-cst:label-tptp92-tff-and-formula",
    "tptp-cst:label-tptp92-tff-annotated",
    "tptp-cst:label-tptp92-tff-arguments",
    "tptp-cst:label-tptp92-tff-atom-typing",
    "tptp-cst:label-tptp92-tff-atom-typing-list",
    "tptp-cst:label-tptp92-tff-atomic-formula"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-tff-atomic-type",
    "tptp-cst:label-tptp92-tff-binary-assoc",
    "tptp-cst:label-tptp92-tff-binary-formula",
    "tptp-cst:label-tptp92-tff-binary-nonassoc",
    "tptp-cst:label-tptp92-tff-defined-atomic",
    "tptp-cst:label-tptp92-tff-defined-infix",
    "tptp-cst:label-tptp92-tff-defined-plain",
    "tptp-cst:label-tptp92-tff-formula",
    "tptp-cst:label-tptp92-tff-infix-unary",
    "tptp-cst:label-tptp92-tff-logic-formula",
    "tptp-cst:label-tptp92-tff-mapping-type",
    "tptp-cst:label-tptp92-tff-monotype",
    "tptp-cst:label-tptp92-tff-non-atomic-type",
    "tptp-cst:label-tptp92-tff-or-formula",
    "tptp-cst:label-tptp92-tff-plain-atomic",
    "tptp-cst:label-tptp92-tff-prefix-unary"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-tff-preunit-formula",
    "tptp-cst:label-tptp92-tff-quantified-formula",
    "tptp-cst:label-tptp92-tff-quantifier",
    "tptp-cst:label-tptp92-tff-subtype",
    "tptp-cst:label-tptp92-tff-system-atomic",
    "tptp-cst:label-tptp92-tff-term",
    "tptp-cst:label-tptp92-tff-top-level-type",
    "tptp-cst:label-tptp92-tff-type-arguments",
    "tptp-cst:label-tptp92-tff-type-list",
    "tptp-cst:label-tptp92-tff-typed-variable",
    "tptp-cst:label-tptp92-tff-unary-connective",
    "tptp-cst:label-tptp92-tff-unary-formula",
    "tptp-cst:label-tptp92-tff-unit-formula",
    "tptp-cst:label-tptp92-tff-unitary-formula",
    "tptp-cst:label-tptp92-tff-unitary-term",
    "tptp-cst:label-tptp92-tff-unitary-type"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-tff-variable",
    "tptp-cst:label-tptp92-tff-variable-list",
    "tptp-cst:label-tptp92-tff-xprod-type",
    "tptp-cst:label-tptp92-th0-quantifier",
    "tptp-cst:label-tptp92-th1-defined-term",
    "tptp-cst:label-tptp92-theory",
    "tptp-cst:label-tptp92-theory-name",
    "tptp-cst:label-tptp92-thf-and-formula",
    "tptp-cst:label-tptp92-thf-annotated",
    "tptp-cst:label-tptp92-thf-apply-formula",
    "tptp-cst:label-tptp92-thf-apply-type",
    "tptp-cst:label-tptp92-thf-arguments",
    "tptp-cst:label-tptp92-thf-atom-typing",
    "tptp-cst:label-tptp92-thf-atom-typing-list",
    "tptp-cst:label-tptp92-thf-atomic-formula",
    "tptp-cst:label-tptp92-thf-binary-assoc"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-thf-binary-formula",
    "tptp-cst:label-tptp92-thf-binary-nonassoc",
    "tptp-cst:label-tptp92-thf-binary-type",
    "tptp-cst:label-tptp92-thf-conn-term",
    "tptp-cst:label-tptp92-thf-defined-atomic",
    "tptp-cst:label-tptp92-thf-defined-infix",
    "tptp-cst:label-tptp92-thf-defined-term",
    "tptp-cst:label-tptp92-thf-definition",
    "tptp-cst:label-tptp92-thf-fof-function",
    "tptp-cst:label-tptp92-thf-formula",
    "tptp-cst:label-tptp92-thf-formula-list",
    "tptp-cst:label-tptp92-thf-infix-unary",
    "tptp-cst:label-tptp92-thf-let",
    "tptp-cst:label-tptp92-thf-let-defn",
    "tptp-cst:label-tptp92-thf-let-defn-list",
    "tptp-cst:label-tptp92-thf-let-defns"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-thf-let-types",
    "tptp-cst:label-tptp92-thf-logic-formula",
    "tptp-cst:label-tptp92-thf-mapping-type",
    "tptp-cst:label-tptp92-thf-or-formula",
    "tptp-cst:label-tptp92-thf-plain-atomic",
    "tptp-cst:label-tptp92-thf-prefix-unary",
    "tptp-cst:label-tptp92-thf-preunit-formula",
    "tptp-cst:label-tptp92-thf-quantification",
    "tptp-cst:label-tptp92-thf-quantified-formula",
    "tptp-cst:label-tptp92-thf-quantifier",
    "tptp-cst:label-tptp92-thf-sequent",
    "tptp-cst:label-tptp92-thf-subtype",
    "tptp-cst:label-tptp92-thf-system-atomic",
    "tptp-cst:label-tptp92-thf-top-level-type",
    "tptp-cst:label-tptp92-thf-tuple",
    "tptp-cst:label-tptp92-thf-typed-variable"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-thf-unary-connective",
    "tptp-cst:label-tptp92-thf-unary-formula",
    "tptp-cst:label-tptp92-thf-union-type",
    "tptp-cst:label-tptp92-thf-unit-formula",
    "tptp-cst:label-tptp92-thf-unitary-formula",
    "tptp-cst:label-tptp92-thf-unitary-term",
    "tptp-cst:label-tptp92-thf-unitary-type",
    "tptp-cst:label-tptp92-thf-variable-list",
    "tptp-cst:label-tptp92-thf-xprod-type",
    "tptp-cst:label-tptp92-tpi-annotated",
    "tptp-cst:label-tptp92-tpi-formula",
    "tptp-cst:label-tptp92-tptp-file",
    "tptp-cst:label-tptp92-tptp-input",
    "tptp-cst:label-tptp92-txf-definition",
    "tptp-cst:label-tptp92-txf-let",
    "tptp-cst:label-tptp92-txf-let-defn"
  ]),
  (List.map labelConstructor [
    "tptp-cst:label-tptp92-txf-let-defn-list",
    "tptp-cst:label-tptp92-txf-let-defns",
    "tptp-cst:label-tptp92-txf-let-lhs",
    "tptp-cst:label-tptp92-txf-let-types",
    "tptp-cst:label-tptp92-txf-sequent",
    "tptp-cst:label-tptp92-txf-tuple",
    "tptp-cst:label-tptp92-txf-tuple-type",
    "tptp-cst:label-tptp92-txf-unitary-formula",
    "tptp-cst:label-tptp92-type-constant",
    "tptp-cst:label-tptp92-type-functor",
    "tptp-cst:label-tptp92-type-quantifier",
    "tptp-cst:label-tptp92-unary-connective",
    "tptp-cst:label-tptp92-untyped-atom",
    "tptp-cst:label-tptp92-useful-info",
    "tptp-cst:label-tptp92-variable",
    "tptp-cst:label-upper-word"
  ]),
  [constructor "tptp-cst:nil" sort_SyntaxTree []] ++ [constructor "tptp-cst:node" sort_SyntaxTree [parameter "label" sort_NodeLabel, parameter "payload" sort_SyntaxTree]] ++ [constructor "tptp-cst:none" sort_SyntaxTree []] ++ [constructor "tptp-cst:pair" sort_SyntaxTree [parameter "left" sort_SyntaxTree, parameter "right" sort_SyntaxTree]] ++ [constructor "tptp-cst:some" sort_SyntaxTree [parameter "value" sort_SyntaxTree]] ++ [constructor "tptp-cst:spanned-node" sort_SyntaxTree [parameter "label" sort_NodeLabel, parameter "start" sort_Integer, parameter "stop" sort_Integer, parameter "payload" sort_SyntaxTree]]
]

def language : LanguageDef.Source :=
  IndexedConstructorSignature.language
    "TptpOfficialSyntaxTreeV9200" types constructors

private theorem typesNamesIncreasing :
    List.IsChain (fun first second : String => first < second)
      (types.map (·.name)) := by
  apply Mettapedia.Data.List.isChain_of_checkAdjacent
  simp only [Mettapedia.Data.List.decide_string_lt_toList]
  decide +kernel

private theorem typesNodup :
    (types.map (·.name)).Nodup := by
  exact typesNamesIncreasing.pairwise.imp
    (fun {first second} lt equal => by
      subst second
      exact Std.lt_irrefl lt)

private theorem constructorsNamesIncreasing :
    List.IsChain (fun first second : String => first < second)
      (constructors.map (·.label)) := by
  exact constructorLabelOrder

private theorem constructorsNodup :
    (constructors.map (·.label)).Nodup := by
  exact constructorsNamesIncreasing.pairwise.imp
    (fun {first second} lt equal => by
      subst second
      exact Std.lt_irrefl lt)

theorem language_validate : language.validate = [] := by
  exact IndexedConstructorSignature.language_validate
    "TptpOfficialSyntaxTreeV9200" types constructors
    typesNodup constructorsNodup

theorem language_inventory :
    language.types.length = 3 ∧
      language.terms.length = 694 ∧
      language.rewrites.length = 0 := by
  decide

def emptyFile : Pattern :=
  a "tptp-cst:node" [
    a "tptp-cst:label-tptp92-tptp-file",
    a "tptp-cst:node" [
      a "tptp-cst:label-tptp92-alt-tptp-file-1",
      a "tptp-cst:nil"]]

theorem empty_file_inhabits_syntax_tree :
    checkHasType language WellSorted.FreeTypeContext.empty [] emptyFile
      (.base "SyntaxTree") = true := by
  decide +kernel

def unknownAlternative : Pattern :=
  a "tptp-cst:node" [
    a "tptp-cst:label-tptp92-alt-unknown-1",
    a "tptp-cst:nil"]

theorem unknown_alternative_is_rejected :
    checkHasType language WellSorted.FreeTypeContext.empty [] unknownAlternative
      (.base "SyntaxTree") = false := by
  decide +kernel

def theory : Mettapedia.GSLT.GSLT :=
  languageGSLT language
    (ReductionRespectsEquations.of_equation_free rfl)

theorem theory_no_step (source target : Pattern) :
    ¬ theory.Step source target :=
  languageGSLT_no_step_of_no_rewrites (language := language)
    (laws := ReductionRespectsEquations.of_equation_free rfl) rfl

def stepDecision : EffectiveStructure.StepDecision theory where
  decideStep _ _ := false
  correct := by
    intro source target
    simp only [Bool.false_eq_true, false_iff]
    exact theory_no_step source target

noncomputable def oslf := langOSLF language "SyntaxTree"

theorem galois :
    GaloisConnection (langDiamond language) (langBox language) :=
  langGalois language

theorem wire_isSome :
    (CanonicalWire.renderLanguage? language).isSome := by
  decide +kernel

def wire : String :=
  (CanonicalWire.renderLanguage? language).getD ""

theorem wire_nonempty : wire ≠ "" := by
  decide +kernel

def writeWire (path : System.FilePath) : IO Unit :=
  IO.FS.writeFile path wire

#print axioms language_validate
#print axioms empty_file_inhabits_syntax_tree
#print axioms unknown_alternative_is_rejected
#print axioms theory_no_step
#print axioms galois
#print axioms wire_isSome

end Mettapedia.GSLT.LanguageDef.TptpOfficialSyntaxTree
