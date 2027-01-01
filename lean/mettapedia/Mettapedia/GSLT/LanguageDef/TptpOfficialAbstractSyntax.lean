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
# Static abstract-syntax migration snapshot for TPTP v9.2.0.0

This inert carrier records a table previously generated from regular TPTP
`SyntaxBNF` productions.  No theorem in this module establishes that
external-source correspondence.  The declarations and validation proofs
below are therefore conditional facts about this static table, not evidence
for a native TPTP parser-generation pipeline.

Immediate left recursion is represented directly in the snapshot.  The
parenthesized CNF-literal constructor records a corpus-conformance extension.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.TptpOfficialAbstractSyntax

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
  { name := "String", carrier := .builtinString },
  "Tptp92Ast:annotated-formula",
  "Tptp92Ast:annotations",
  "Tptp92Ast:assignment",
  "Tptp92Ast:assoc-connective",
  "Tptp92Ast:atom",
  "Tptp92Ast:atomic-defined-word",
  "Tptp92Ast:atomic-system-word",
  "Tptp92Ast:atomic-word",
  "Tptp92Ast:cnf-annotated",
  "Tptp92Ast:cnf-disjunction",
  "Tptp92Ast:cnf-formula",
  "Tptp92Ast:cnf-literal",
  "Tptp92Ast:comma-fof-logic-formula",
  "Tptp92Ast:comma-general-term",
  "Tptp92Ast:comma-parent-info",
  "Tptp92Ast:comma-tff-term",
  "Tptp92Ast:comma-thf-logic-formula",
  "Tptp92Ast:constant",
  "Tptp92Ast:creator-name",
  "Tptp92Ast:creator-source",
  "Tptp92Ast:dag-source",
  "Tptp92Ast:def-or-sys-constant",
  "Tptp92Ast:defined-constant",
  "Tptp92Ast:defined-functor",
  "Tptp92Ast:defined-infix-pred",
  "Tptp92Ast:defined-term",
  "Tptp92Ast:defined-type",
  "Tptp92Ast:external-source",
  "Tptp92Ast:file-info",
  "Tptp92Ast:file-name",
  "Tptp92Ast:file-source",
  "Tptp92Ast:fof-and-formula",
  "Tptp92Ast:fof-annotated",
  "Tptp92Ast:fof-arguments",
  "Tptp92Ast:fof-atomic-formula",
  "Tptp92Ast:fof-binary-assoc",
  "Tptp92Ast:fof-binary-formula",
  "Tptp92Ast:fof-binary-nonassoc",
  "Tptp92Ast:fof-defined-atomic-formula",
  "Tptp92Ast:fof-defined-atomic-term",
  "Tptp92Ast:fof-defined-infix-formula",
  "Tptp92Ast:fof-defined-plain-formula",
  "Tptp92Ast:fof-defined-plain-term",
  "Tptp92Ast:fof-defined-term",
  "Tptp92Ast:fof-formula",
  "Tptp92Ast:fof-formula-tuple",
  "Tptp92Ast:fof-formula-tuple-list",
  "Tptp92Ast:fof-function-term",
  "Tptp92Ast:fof-infix-unary",
  "Tptp92Ast:fof-logic-formula",
  "Tptp92Ast:fof-or-formula",
  "Tptp92Ast:fof-plain-atomic-formula",
  "Tptp92Ast:fof-plain-term",
  "Tptp92Ast:fof-quantified-formula",
  "Tptp92Ast:fof-quantifier",
  "Tptp92Ast:fof-sequent",
  "Tptp92Ast:fof-system-atomic-formula",
  "Tptp92Ast:fof-system-term",
  "Tptp92Ast:fof-term",
  "Tptp92Ast:fof-unary-formula",
  "Tptp92Ast:fof-unit-formula",
  "Tptp92Ast:fof-unitary-formula",
  "Tptp92Ast:fof-variable-list",
  "Tptp92Ast:formula-data",
  "Tptp92Ast:formula-role",
  "Tptp92Ast:formula-selection",
  "Tptp92Ast:functor",
  "Tptp92Ast:general-data",
  "Tptp92Ast:general-function",
  "Tptp92Ast:general-list",
  "Tptp92Ast:general-term",
  "Tptp92Ast:general-terms",
  "Tptp92Ast:gentzen-arrow",
  "Tptp92Ast:identical",
  "Tptp92Ast:include",
  "Tptp92Ast:include-optionals",
  "Tptp92Ast:inference-record",
  "Tptp92Ast:inference-rule",
  "Tptp92Ast:infix-equality",
  "Tptp92Ast:infix-inequality",
  "Tptp92Ast:internal-source",
  "Tptp92Ast:intro-type",
  "Tptp92Ast:name",
  "Tptp92Ast:name-list",
  "Tptp92Ast:nhf-key-pair",
  "Tptp92Ast:nhf-long-connective",
  "Tptp92Ast:nhf-parameter",
  "Tptp92Ast:nhf-parameter-list",
  "Tptp92Ast:nonassoc-connective",
  "Tptp92Ast:nothing",
  "Tptp92Ast:ntf-connective-name",
  "Tptp92Ast:ntf-index",
  "Tptp92Ast:ntf-short-connective",
  "Tptp92Ast:number",
  "Tptp92Ast:nxf-atom",
  "Tptp92Ast:nxf-key-pair",
  "Tptp92Ast:nxf-long-connective",
  "Tptp92Ast:nxf-parameter",
  "Tptp92Ast:nxf-parameter-list",
  "Tptp92Ast:optional-info",
  "Tptp92Ast:parent-details",
  "Tptp92Ast:parent-info",
  "Tptp92Ast:parent-list",
  "Tptp92Ast:parents",
  "Tptp92Ast:source",
  "Tptp92Ast:source-span",
  "Tptp92Ast:sources",
  "Tptp92Ast:space-name",
  "Tptp92Ast:subtype-sign",
  "Tptp92Ast:system-constant",
  "Tptp92Ast:system-functor",
  "Tptp92Ast:tcf-annotated",
  "Tptp92Ast:tcf-formula",
  "Tptp92Ast:tcf-logic-formula",
  "Tptp92Ast:tcf-quantified-formula",
  "Tptp92Ast:tf1-quantified-type",
  "Tptp92Ast:tff-and-formula",
  "Tptp92Ast:tff-annotated",
  "Tptp92Ast:tff-arguments",
  "Tptp92Ast:tff-atom-typing",
  "Tptp92Ast:tff-atom-typing-list",
  "Tptp92Ast:tff-atomic-formula",
  "Tptp92Ast:tff-atomic-type",
  "Tptp92Ast:tff-binary-assoc",
  "Tptp92Ast:tff-binary-formula",
  "Tptp92Ast:tff-binary-nonassoc",
  "Tptp92Ast:tff-defined-atomic",
  "Tptp92Ast:tff-defined-infix",
  "Tptp92Ast:tff-defined-plain",
  "Tptp92Ast:tff-formula",
  "Tptp92Ast:tff-infix-unary",
  "Tptp92Ast:tff-logic-formula",
  "Tptp92Ast:tff-mapping-type",
  "Tptp92Ast:tff-monotype",
  "Tptp92Ast:tff-non-atomic-type",
  "Tptp92Ast:tff-or-formula",
  "Tptp92Ast:tff-plain-atomic",
  "Tptp92Ast:tff-prefix-unary",
  "Tptp92Ast:tff-preunit-formula",
  "Tptp92Ast:tff-quantified-formula",
  "Tptp92Ast:tff-quantifier",
  "Tptp92Ast:tff-subtype",
  "Tptp92Ast:tff-system-atomic",
  "Tptp92Ast:tff-term",
  "Tptp92Ast:tff-top-level-type",
  "Tptp92Ast:tff-type-arguments",
  "Tptp92Ast:tff-type-list",
  "Tptp92Ast:tff-typed-variable",
  "Tptp92Ast:tff-unary-connective",
  "Tptp92Ast:tff-unary-formula",
  "Tptp92Ast:tff-unit-formula",
  "Tptp92Ast:tff-unitary-formula",
  "Tptp92Ast:tff-unitary-term",
  "Tptp92Ast:tff-unitary-type",
  "Tptp92Ast:tff-variable",
  "Tptp92Ast:tff-variable-list",
  "Tptp92Ast:tff-xprod-type",
  "Tptp92Ast:th0-quantifier",
  "Tptp92Ast:th1-defined-term",
  "Tptp92Ast:theory",
  "Tptp92Ast:theory-name",
  "Tptp92Ast:thf-and-formula",
  "Tptp92Ast:thf-annotated",
  "Tptp92Ast:thf-apply-formula",
  "Tptp92Ast:thf-apply-type",
  "Tptp92Ast:thf-arguments",
  "Tptp92Ast:thf-atom-typing",
  "Tptp92Ast:thf-atom-typing-list",
  "Tptp92Ast:thf-atomic-formula",
  "Tptp92Ast:thf-binary-assoc",
  "Tptp92Ast:thf-binary-formula",
  "Tptp92Ast:thf-binary-nonassoc",
  "Tptp92Ast:thf-binary-type",
  "Tptp92Ast:thf-conn-term",
  "Tptp92Ast:thf-defined-atomic",
  "Tptp92Ast:thf-defined-infix",
  "Tptp92Ast:thf-defined-term",
  "Tptp92Ast:thf-definition",
  "Tptp92Ast:thf-fof-function",
  "Tptp92Ast:thf-formula",
  "Tptp92Ast:thf-formula-list",
  "Tptp92Ast:thf-infix-unary",
  "Tptp92Ast:thf-let",
  "Tptp92Ast:thf-let-defn",
  "Tptp92Ast:thf-let-defn-list",
  "Tptp92Ast:thf-let-defns",
  "Tptp92Ast:thf-let-types",
  "Tptp92Ast:thf-logic-formula",
  "Tptp92Ast:thf-mapping-type",
  "Tptp92Ast:thf-or-formula",
  "Tptp92Ast:thf-plain-atomic",
  "Tptp92Ast:thf-prefix-unary",
  "Tptp92Ast:thf-preunit-formula",
  "Tptp92Ast:thf-quantification",
  "Tptp92Ast:thf-quantified-formula",
  "Tptp92Ast:thf-quantifier",
  "Tptp92Ast:thf-sequent",
  "Tptp92Ast:thf-subtype",
  "Tptp92Ast:thf-system-atomic",
  "Tptp92Ast:thf-top-level-type",
  "Tptp92Ast:thf-tuple",
  "Tptp92Ast:thf-typed-variable",
  "Tptp92Ast:thf-unary-connective",
  "Tptp92Ast:thf-unary-formula",
  "Tptp92Ast:thf-union-type",
  "Tptp92Ast:thf-unit-formula",
  "Tptp92Ast:thf-unitary-formula",
  "Tptp92Ast:thf-unitary-term",
  "Tptp92Ast:thf-unitary-type",
  "Tptp92Ast:thf-variable-list",
  "Tptp92Ast:thf-xprod-type",
  "Tptp92Ast:tpi-annotated",
  "Tptp92Ast:tpi-formula",
  "Tptp92Ast:tptp-file",
  "Tptp92Ast:tptp-input",
  "Tptp92Ast:txf-definition",
  "Tptp92Ast:txf-let",
  "Tptp92Ast:txf-let-defn",
  "Tptp92Ast:txf-let-defn-list",
  "Tptp92Ast:txf-let-defns",
  "Tptp92Ast:txf-let-lhs",
  "Tptp92Ast:txf-let-types",
  "Tptp92Ast:txf-sequent",
  "Tptp92Ast:txf-tuple",
  "Tptp92Ast:txf-tuple-type",
  "Tptp92Ast:txf-unitary-formula",
  "Tptp92Ast:type-constant",
  "Tptp92Ast:type-functor",
  "Tptp92Ast:type-quantifier",
  "Tptp92Ast:unary-connective",
  "Tptp92Ast:untyped-atom",
  "Tptp92Ast:useful-info",
  "Tptp92Ast:variable",
  "Tptp92AstList:tptp92ast-comma-fof-logic-formula",
  "Tptp92AstList:tptp92ast-comma-general-term",
  "Tptp92AstList:tptp92ast-comma-parent-info",
  "Tptp92AstList:tptp92ast-comma-tff-term",
  "Tptp92AstList:tptp92ast-comma-thf-logic-formula",
  "Tptp92AstList:tptp92ast-tptp-input",
  "Tptp92AstToken:back-quoted",
  "Tptp92AstToken:distinct-object",
  "Tptp92AstToken:dollar-dollar-word",
  "Tptp92AstToken:dollar-word",
  "Tptp92AstToken:integer",
  "Tptp92AstToken:lower-word",
  "Tptp92AstToken:rational",
  "Tptp92AstToken:real",
  "Tptp92AstToken:single-quoted",
  "Tptp92AstToken:upper-word"
]

set_option maxRecDepth 10000

/-- The fixed table length is checked once, before interpreting the row indices. -/
theorem typeTableLength : types.length = 251 := by decide

/-- Decode a row's numeric sort reference only after checking its bound. -/
local macro "sidx " n:num : term =>
  `(Fin.cast typeTableLength.symm (⟨$n, by decide⟩ : Fin 251))

local notation "parameter" => (@IndexedConstructorSignature.Parameter.mk types)
local notation "constructor" => (@IndexedConstructorSignature.Constructor.mk types)

certified_flat_label_chunks constructors as constructorLabelOrder
  via (fun row : IndexedConstructorSignature.Constructor types => row.label) from [
  [
    constructor "tptp92-ast:annotated-formula:alt-1" (sidx 2) [parameter "thf-annotated" (sidx 164)],
    constructor "tptp92-ast:annotated-formula:alt-2" (sidx 2) [parameter "tff-annotated" (sidx 119)],
    constructor "tptp92-ast:annotated-formula:alt-3" (sidx 2) [parameter "tcf-annotated" (sidx 113)],
    constructor "tptp92-ast:annotated-formula:alt-4" (sidx 2) [parameter "fof-annotated" (sidx 34)],
    constructor "tptp92-ast:annotated-formula:alt-5" (sidx 2) [parameter "cnf-annotated" (sidx 10)],
    constructor "tptp92-ast:annotated-formula:alt-6" (sidx 2) [parameter "tpi-annotated" (sidx 213)],
    constructor "tptp92-ast:annotations:alt-1" (sidx 3) [parameter "source" (sidx 106), parameter "optional-info" (sidx 101)],
    constructor "tptp92-ast:annotations:alt-2" (sidx 3) [],
    constructor "tptp92-ast:assignment:alt-1" (sidx 4) [],
    constructor "tptp92-ast:assoc-connective:alt-1" (sidx 5) [],
    constructor "tptp92-ast:assoc-connective:alt-2" (sidx 5) [],
    constructor "tptp92-ast:atom:alt-1" (sidx 6) [parameter "untyped-atom" (sidx 232)],
    constructor "tptp92-ast:atom:alt-2" (sidx 6) [parameter "defined-constant" (sidx 24)],
    constructor "tptp92-ast:atomic-defined-word:alt-1" (sidx 7) [parameter "dollar-word" (sidx 244)],
    constructor "tptp92-ast:atomic-system-word:alt-1" (sidx 8) [parameter "dollar-dollar-word" (sidx 243)],
    constructor "tptp92-ast:atomic-word:alt-1" (sidx 9) [parameter "lower-word" (sidx 246)]
  ],
  [
    constructor "tptp92-ast:atomic-word:alt-2" (sidx 9) [parameter "single-quoted" (sidx 249)],
    constructor "tptp92-ast:atomic-word:alt-3" (sidx 9) [parameter "back-quoted" (sidx 241)],
    constructor "tptp92-ast:cnf-annotated:alt-1" (sidx 10) [parameter "name" (sidx 84), parameter "formula-role" (sidx 66), parameter "cnf-formula" (sidx 12), parameter "annotations" (sidx 3)],
    constructor "tptp92-ast:cnf-disjunction:alt-1" (sidx 11) [parameter "cnf-literal" (sidx 13)],
    constructor "tptp92-ast:cnf-disjunction:alt-2" (sidx 11) [parameter "cnf-disjunction" (sidx 11), parameter "cnf-literal" (sidx 13)],
    constructor "tptp92-ast:cnf-formula:alt-1" (sidx 12) [parameter "cnf-disjunction" (sidx 11)],
    constructor "tptp92-ast:cnf-formula:alt-2" (sidx 12) [parameter "cnf-formula" (sidx 12)],
    constructor "tptp92-ast:cnf-literal:alt-1" (sidx 13) [parameter "fof-atomic-formula" (sidx 36)],
    constructor "tptp92-ast:cnf-literal:alt-2" (sidx 13) [parameter "fof-atomic-formula" (sidx 36)],
    constructor "tptp92-ast:cnf-literal:alt-3" (sidx 13) [parameter "fof-atomic-formula" (sidx 36)],
    constructor "tptp92-ast:cnf-literal:alt-4" (sidx 13) [parameter "fof-infix-unary" (sidx 50)],
    constructor "tptp92-ast:cnf-literal:corpus-parenthesized" (sidx 13) [parameter "body" (sidx 13)],
    constructor "tptp92-ast:comma-fof-logic-formula:alt-1" (sidx 14) [parameter "fof-logic-formula" (sidx 51)],
    constructor "tptp92-ast:comma-general-term:alt-1" (sidx 15) [parameter "general-term" (sidx 72)],
    constructor "tptp92-ast:comma-parent-info:alt-1" (sidx 16) [parameter "parent-info" (sidx 103)],
    constructor "tptp92-ast:comma-tff-term:alt-1" (sidx 17) [parameter "tff-term" (sidx 145)]
  ],
  [
    constructor "tptp92-ast:comma-thf-logic-formula:alt-1" (sidx 18) [parameter "thf-logic-formula" (sidx 189)],
    constructor "tptp92-ast:constant:alt-1" (sidx 19) [parameter "functor" (sidx 68)],
    constructor "tptp92-ast:creator-name:alt-1" (sidx 20) [parameter "atomic-word" (sidx 9)],
    constructor "tptp92-ast:creator-source:alt-1" (sidx 21) [parameter "creator-name" (sidx 20), parameter "useful-info" (sidx 233), parameter "parents" (sidx 105)],
    constructor "tptp92-ast:dag-source:alt-1" (sidx 22) [parameter "name" (sidx 84)],
    constructor "tptp92-ast:dag-source:alt-2" (sidx 22) [parameter "inference-record" (sidx 78)],
    constructor "tptp92-ast:def-or-sys-constant:alt-1" (sidx 23) [parameter "defined-constant" (sidx 24)],
    constructor "tptp92-ast:def-or-sys-constant:alt-2" (sidx 23) [parameter "system-constant" (sidx 111)],
    constructor "tptp92-ast:defined-constant:alt-1" (sidx 24) [parameter "defined-functor" (sidx 25)],
    constructor "tptp92-ast:defined-functor:alt-1" (sidx 25) [parameter "atomic-defined-word" (sidx 7)],
    constructor "tptp92-ast:defined-infix-pred:alt-1" (sidx 26) [parameter "infix-equality" (sidx 80)],
    constructor "tptp92-ast:defined-term:alt-1" (sidx 27) [parameter "number" (sidx 95)],
    constructor "tptp92-ast:defined-term:alt-2" (sidx 27) [parameter "distinct-object" (sidx 242)],
    constructor "tptp92-ast:defined-type:alt-1" (sidx 28) [parameter "atomic-defined-word" (sidx 7)],
    constructor "tptp92-ast:external-source:alt-1" (sidx 29) [parameter "file-source" (sidx 32)],
    constructor "tptp92-ast:external-source:alt-2" (sidx 29) [parameter "theory" (sidx 161)]
  ],
  [
    constructor "tptp92-ast:external-source:alt-3" (sidx 29) [parameter "creator-source" (sidx 21)],
    constructor "tptp92-ast:file-info:alt-1" (sidx 30) [parameter "name" (sidx 84)],
    constructor "tptp92-ast:file-info:alt-2" (sidx 30) [],
    constructor "tptp92-ast:file-name:alt-1" (sidx 31) [parameter "atomic-word" (sidx 9)],
    constructor "tptp92-ast:file-source:alt-1" (sidx 32) [parameter "file-name" (sidx 31), parameter "file-info" (sidx 30)],
    constructor "tptp92-ast:fof-and-formula:alt-1" (sidx 33) [parameter "fof-unit-formula-1" (sidx 62), parameter "fof-unit-formula-2" (sidx 62)],
    constructor "tptp92-ast:fof-and-formula:alt-2" (sidx 33) [parameter "fof-and-formula" (sidx 33), parameter "fof-unit-formula" (sidx 62)],
    constructor "tptp92-ast:fof-annotated:alt-1" (sidx 34) [parameter "name" (sidx 84), parameter "formula-role" (sidx 66), parameter "fof-formula" (sidx 46), parameter "annotations" (sidx 3)],
    constructor "tptp92-ast:fof-arguments:alt-1" (sidx 35) [parameter "fof-term" (sidx 60)],
    constructor "tptp92-ast:fof-arguments:alt-2" (sidx 35) [parameter "fof-term" (sidx 60), parameter "fof-arguments" (sidx 35)],
    constructor "tptp92-ast:fof-atomic-formula:alt-1" (sidx 36) [parameter "fof-plain-atomic-formula" (sidx 53)],
    constructor "tptp92-ast:fof-atomic-formula:alt-2" (sidx 36) [parameter "fof-defined-atomic-formula" (sidx 40)],
    constructor "tptp92-ast:fof-atomic-formula:alt-3" (sidx 36) [parameter "fof-system-atomic-formula" (sidx 58)],
    constructor "tptp92-ast:fof-binary-assoc:alt-1" (sidx 37) [parameter "fof-or-formula" (sidx 52)],
    constructor "tptp92-ast:fof-binary-assoc:alt-2" (sidx 37) [parameter "fof-and-formula" (sidx 33)],
    constructor "tptp92-ast:fof-binary-formula:alt-1" (sidx 38) [parameter "fof-binary-nonassoc" (sidx 39)]
  ],
  [
    constructor "tptp92-ast:fof-binary-formula:alt-2" (sidx 38) [parameter "fof-binary-assoc" (sidx 37)],
    constructor "tptp92-ast:fof-binary-nonassoc:alt-1" (sidx 39) [parameter "fof-unit-formula-1" (sidx 62), parameter "nonassoc-connective" (sidx 90), parameter "fof-unit-formula-2" (sidx 62)],
    constructor "tptp92-ast:fof-defined-atomic-formula:alt-1" (sidx 40) [parameter "fof-defined-plain-formula" (sidx 43)],
    constructor "tptp92-ast:fof-defined-atomic-formula:alt-2" (sidx 40) [parameter "fof-defined-infix-formula" (sidx 42)],
    constructor "tptp92-ast:fof-defined-atomic-term:alt-1" (sidx 41) [parameter "fof-defined-plain-term" (sidx 44)],
    constructor "tptp92-ast:fof-defined-infix-formula:alt-1" (sidx 42) [parameter "fof-term-1" (sidx 60), parameter "defined-infix-pred" (sidx 26), parameter "fof-term-2" (sidx 60)],
    constructor "tptp92-ast:fof-defined-plain-formula:alt-1" (sidx 43) [parameter "fof-defined-plain-term" (sidx 44)],
    constructor "tptp92-ast:fof-defined-plain-term:alt-1" (sidx 44) [parameter "defined-constant" (sidx 24)],
    constructor "tptp92-ast:fof-defined-plain-term:alt-2" (sidx 44) [parameter "defined-functor" (sidx 25), parameter "fof-arguments" (sidx 35)],
    constructor "tptp92-ast:fof-defined-term:alt-1" (sidx 45) [parameter "defined-term" (sidx 27)],
    constructor "tptp92-ast:fof-defined-term:alt-2" (sidx 45) [parameter "fof-defined-atomic-term" (sidx 41)],
    constructor "tptp92-ast:fof-formula-tuple-list:alt-1" (sidx 48) [parameter "fof-logic-formula" (sidx 51), parameter "comma-fof-logic-formula" (sidx 235)],
    constructor "tptp92-ast:fof-formula-tuple:alt-1" (sidx 47) [],
    constructor "tptp92-ast:fof-formula-tuple:alt-2" (sidx 47) [parameter "fof-formula-tuple-list" (sidx 48)],
    constructor "tptp92-ast:fof-formula:alt-1" (sidx 46) [parameter "fof-logic-formula" (sidx 51)],
    constructor "tptp92-ast:fof-formula:alt-2" (sidx 46) [parameter "fof-sequent" (sidx 57)]
  ],
  [
    constructor "tptp92-ast:fof-function-term:alt-1" (sidx 49) [parameter "fof-plain-term" (sidx 54)],
    constructor "tptp92-ast:fof-function-term:alt-2" (sidx 49) [parameter "fof-defined-term" (sidx 45)],
    constructor "tptp92-ast:fof-function-term:alt-3" (sidx 49) [parameter "fof-system-term" (sidx 59)],
    constructor "tptp92-ast:fof-infix-unary:alt-1" (sidx 50) [parameter "fof-term-1" (sidx 60), parameter "infix-inequality" (sidx 81), parameter "fof-term-2" (sidx 60)],
    constructor "tptp92-ast:fof-logic-formula:alt-1" (sidx 51) [parameter "fof-binary-formula" (sidx 38)],
    constructor "tptp92-ast:fof-logic-formula:alt-2" (sidx 51) [parameter "fof-unary-formula" (sidx 61)],
    constructor "tptp92-ast:fof-logic-formula:alt-3" (sidx 51) [parameter "fof-unitary-formula" (sidx 63)],
    constructor "tptp92-ast:fof-or-formula:alt-1" (sidx 52) [parameter "fof-unit-formula-1" (sidx 62), parameter "fof-unit-formula-2" (sidx 62)],
    constructor "tptp92-ast:fof-or-formula:alt-2" (sidx 52) [parameter "fof-or-formula" (sidx 52), parameter "fof-unit-formula" (sidx 62)],
    constructor "tptp92-ast:fof-plain-atomic-formula:alt-1" (sidx 53) [parameter "fof-plain-term" (sidx 54)],
    constructor "tptp92-ast:fof-plain-term:alt-1" (sidx 54) [parameter "constant" (sidx 19)],
    constructor "tptp92-ast:fof-plain-term:alt-2" (sidx 54) [parameter "functor" (sidx 68), parameter "fof-arguments" (sidx 35)],
    constructor "tptp92-ast:fof-quantified-formula:alt-1" (sidx 55) [parameter "fof-quantifier" (sidx 56), parameter "fof-variable-list" (sidx 64), parameter "fof-unit-formula" (sidx 62)],
    constructor "tptp92-ast:fof-quantifier:alt-1" (sidx 56) [],
    constructor "tptp92-ast:fof-quantifier:alt-2" (sidx 56) [],
    constructor "tptp92-ast:fof-sequent:alt-1" (sidx 57) [parameter "fof-formula-tuple-1" (sidx 47), parameter "gentzen-arrow" (sidx 74), parameter "fof-formula-tuple-2" (sidx 47)]
  ],
  [
    constructor "tptp92-ast:fof-sequent:alt-2" (sidx 57) [parameter "fof-sequent" (sidx 57)],
    constructor "tptp92-ast:fof-system-atomic-formula:alt-1" (sidx 58) [parameter "fof-system-term" (sidx 59)],
    constructor "tptp92-ast:fof-system-term:alt-1" (sidx 59) [parameter "system-constant" (sidx 111)],
    constructor "tptp92-ast:fof-system-term:alt-2" (sidx 59) [parameter "system-functor" (sidx 112), parameter "fof-arguments" (sidx 35)],
    constructor "tptp92-ast:fof-term:alt-1" (sidx 60) [parameter "fof-function-term" (sidx 49)],
    constructor "tptp92-ast:fof-term:alt-2" (sidx 60) [parameter "variable" (sidx 234)],
    constructor "tptp92-ast:fof-unary-formula:alt-1" (sidx 61) [parameter "unary-connective" (sidx 231), parameter "fof-unit-formula" (sidx 62)],
    constructor "tptp92-ast:fof-unary-formula:alt-2" (sidx 61) [parameter "fof-infix-unary" (sidx 50)],
    constructor "tptp92-ast:fof-unit-formula:alt-1" (sidx 62) [parameter "fof-unitary-formula" (sidx 63)],
    constructor "tptp92-ast:fof-unit-formula:alt-2" (sidx 62) [parameter "fof-unary-formula" (sidx 61)],
    constructor "tptp92-ast:fof-unitary-formula:alt-1" (sidx 63) [parameter "fof-quantified-formula" (sidx 55)],
    constructor "tptp92-ast:fof-unitary-formula:alt-2" (sidx 63) [parameter "fof-atomic-formula" (sidx 36)],
    constructor "tptp92-ast:fof-unitary-formula:alt-3" (sidx 63) [parameter "fof-logic-formula" (sidx 51)],
    constructor "tptp92-ast:fof-variable-list:alt-1" (sidx 64) [parameter "variable" (sidx 234)],
    constructor "tptp92-ast:fof-variable-list:alt-2" (sidx 64) [parameter "variable" (sidx 234), parameter "fof-variable-list" (sidx 64)],
    constructor "tptp92-ast:formula-data:alt-1" (sidx 65) [parameter "thf-formula" (sidx 181)]
  ],
  [
    constructor "tptp92-ast:formula-data:alt-2" (sidx 65) [parameter "tff-formula" (sidx 131)],
    constructor "tptp92-ast:formula-data:alt-3" (sidx 65) [parameter "fof-formula" (sidx 46)],
    constructor "tptp92-ast:formula-data:alt-4" (sidx 65) [parameter "cnf-formula" (sidx 12)],
    constructor "tptp92-ast:formula-data:alt-5" (sidx 65) [parameter "fof-term" (sidx 60)],
    constructor "tptp92-ast:formula-role:alt-1" (sidx 66) [parameter "lower-word" (sidx 246)],
    constructor "tptp92-ast:formula-role:alt-2" (sidx 66) [parameter "lower-word" (sidx 246), parameter "general-term" (sidx 72)],
    constructor "tptp92-ast:formula-selection:alt-1" (sidx 67) [parameter "name-list" (sidx 85)],
    constructor "tptp92-ast:formula-selection:alt-2" (sidx 67) [],
    constructor "tptp92-ast:functor:alt-1" (sidx 68) [parameter "atomic-word" (sidx 9)],
    constructor "tptp92-ast:general-data:alt-1" (sidx 69) [parameter "atomic-word" (sidx 9)],
    constructor "tptp92-ast:general-data:alt-2" (sidx 69) [parameter "general-function" (sidx 70)],
    constructor "tptp92-ast:general-data:alt-3" (sidx 69) [parameter "variable" (sidx 234)],
    constructor "tptp92-ast:general-data:alt-4" (sidx 69) [parameter "number" (sidx 95)],
    constructor "tptp92-ast:general-data:alt-5" (sidx 69) [parameter "distinct-object" (sidx 242)],
    constructor "tptp92-ast:general-data:alt-6" (sidx 69) [parameter "formula-data" (sidx 65)],
    constructor "tptp92-ast:general-function:alt-1" (sidx 70) [parameter "atomic-word" (sidx 9), parameter "general-terms" (sidx 73)]
  ],
  [
    constructor "tptp92-ast:general-list:alt-1" (sidx 71) [],
    constructor "tptp92-ast:general-list:alt-2" (sidx 71) [parameter "general-terms" (sidx 73)],
    constructor "tptp92-ast:general-term:alt-1" (sidx 72) [parameter "general-data" (sidx 69)],
    constructor "tptp92-ast:general-term:alt-2" (sidx 72) [parameter "general-data" (sidx 69), parameter "general-term" (sidx 72)],
    constructor "tptp92-ast:general-term:alt-3" (sidx 72) [parameter "general-list" (sidx 71)],
    constructor "tptp92-ast:general-terms:alt-1" (sidx 73) [parameter "general-term" (sidx 72), parameter "comma-general-term" (sidx 236)],
    constructor "tptp92-ast:gentzen-arrow:alt-1" (sidx 74) [],
    constructor "tptp92-ast:identical:alt-1" (sidx 75) [],
    constructor "tptp92-ast:include-optionals:alt-1" (sidx 77) [],
    constructor "tptp92-ast:include-optionals:alt-2" (sidx 77) [parameter "formula-selection" (sidx 67)],
    constructor "tptp92-ast:include-optionals:alt-3" (sidx 77) [parameter "formula-selection" (sidx 67), parameter "space-name" (sidx 109)],
    constructor "tptp92-ast:include:alt-1" (sidx 76) [parameter "file-name" (sidx 31), parameter "include-optionals" (sidx 77)],
    constructor "tptp92-ast:inference-record:alt-1" (sidx 78) [parameter "inference-rule" (sidx 79), parameter "useful-info" (sidx 233), parameter "parents" (sidx 105)],
    constructor "tptp92-ast:inference-rule:alt-1" (sidx 79) [parameter "atomic-word" (sidx 9)],
    constructor "tptp92-ast:infix-equality:alt-1" (sidx 80) [],
    constructor "tptp92-ast:infix-inequality:alt-1" (sidx 81) []
  ],
  [
    constructor "tptp92-ast:internal-source:alt-1" (sidx 82) [parameter "intro-type" (sidx 83), parameter "useful-info" (sidx 233), parameter "parents" (sidx 105)],
    constructor "tptp92-ast:intro-type:alt-1" (sidx 83) [parameter "atomic-word" (sidx 9)],
    constructor "tptp92-ast:list:tptp92ast-comma-fof-logic-formula:cons" (sidx 235) [parameter "first" (sidx 14), parameter "rest" (sidx 235)],
    constructor "tptp92-ast:list:tptp92ast-comma-fof-logic-formula:nil" (sidx 235) [],
    constructor "tptp92-ast:list:tptp92ast-comma-general-term:cons" (sidx 236) [parameter "first" (sidx 15), parameter "rest" (sidx 236)],
    constructor "tptp92-ast:list:tptp92ast-comma-general-term:nil" (sidx 236) [],
    constructor "tptp92-ast:list:tptp92ast-comma-parent-info:cons" (sidx 237) [parameter "first" (sidx 16), parameter "rest" (sidx 237)],
    constructor "tptp92-ast:list:tptp92ast-comma-parent-info:nil" (sidx 237) [],
    constructor "tptp92-ast:list:tptp92ast-comma-tff-term:cons" (sidx 238) [parameter "first" (sidx 17), parameter "rest" (sidx 238)],
    constructor "tptp92-ast:list:tptp92ast-comma-tff-term:nil" (sidx 238) [],
    constructor "tptp92-ast:list:tptp92ast-comma-thf-logic-formula:cons" (sidx 239) [parameter "first" (sidx 18), parameter "rest" (sidx 239)],
    constructor "tptp92-ast:list:tptp92ast-comma-thf-logic-formula:nil" (sidx 239) [],
    constructor "tptp92-ast:list:tptp92ast-tptp-input:cons" (sidx 240) [parameter "first" (sidx 216), parameter "rest" (sidx 240)],
    constructor "tptp92-ast:list:tptp92ast-tptp-input:nil" (sidx 240) [],
    constructor "tptp92-ast:name-list:alt-1" (sidx 85) [parameter "name" (sidx 84)],
    constructor "tptp92-ast:name-list:alt-2" (sidx 85) [parameter "name" (sidx 84), parameter "name-list" (sidx 85)]
  ],
  [
    constructor "tptp92-ast:name:alt-1" (sidx 84) [parameter "atomic-word" (sidx 9)],
    constructor "tptp92-ast:name:alt-2" (sidx 84) [parameter "integer" (sidx 245)],
    constructor "tptp92-ast:nhf-key-pair:alt-1" (sidx 86) [parameter "thf-definition" (sidx 179)],
    constructor "tptp92-ast:nhf-long-connective:alt-1" (sidx 87) [parameter "ntf-connective-name" (sidx 92)],
    constructor "tptp92-ast:nhf-long-connective:alt-2" (sidx 87) [parameter "ntf-connective-name" (sidx 92), parameter "nhf-parameter-list" (sidx 89)],
    constructor "tptp92-ast:nhf-parameter-list:alt-1" (sidx 89) [parameter "nhf-parameter" (sidx 88)],
    constructor "tptp92-ast:nhf-parameter-list:alt-2" (sidx 89) [parameter "nhf-parameter" (sidx 88), parameter "nhf-parameter-list" (sidx 89)],
    constructor "tptp92-ast:nhf-parameter:alt-1" (sidx 88) [parameter "ntf-index" (sidx 93)],
    constructor "tptp92-ast:nhf-parameter:alt-2" (sidx 88) [parameter "nhf-key-pair" (sidx 86)],
    constructor "tptp92-ast:nonassoc-connective:alt-1" (sidx 90) [],
    constructor "tptp92-ast:nonassoc-connective:alt-2" (sidx 90) [],
    constructor "tptp92-ast:nonassoc-connective:alt-3" (sidx 90) [],
    constructor "tptp92-ast:nonassoc-connective:alt-4" (sidx 90) [],
    constructor "tptp92-ast:nonassoc-connective:alt-5" (sidx 90) [],
    constructor "tptp92-ast:nonassoc-connective:alt-6" (sidx 90) [],
    constructor "tptp92-ast:nothing:alt-1" (sidx 91) []
  ],
  [
    constructor "tptp92-ast:ntf-connective-name:alt-1" (sidx 92) [parameter "def-or-sys-constant" (sidx 23)],
    constructor "tptp92-ast:ntf-index:alt-1" (sidx 93) [parameter "tff-unitary-term" (sidx 154)],
    constructor "tptp92-ast:ntf-short-connective:alt-1" (sidx 94) [],
    constructor "tptp92-ast:ntf-short-connective:alt-2" (sidx 94) [],
    constructor "tptp92-ast:ntf-short-connective:alt-3" (sidx 94) [],
    constructor "tptp92-ast:ntf-short-connective:alt-4" (sidx 94) [],
    constructor "tptp92-ast:number:alt-1" (sidx 95) [parameter "integer" (sidx 245)],
    constructor "tptp92-ast:number:alt-2" (sidx 95) [parameter "rational" (sidx 247)],
    constructor "tptp92-ast:number:alt-3" (sidx 95) [parameter "real" (sidx 248)],
    constructor "tptp92-ast:nxf-atom:alt-1" (sidx 96) [parameter "nxf-long-connective" (sidx 98), parameter "tff-arguments" (sidx 120)],
    constructor "tptp92-ast:nxf-key-pair:alt-1" (sidx 97) [parameter "txf-definition" (sidx 217)],
    constructor "tptp92-ast:nxf-long-connective:alt-1" (sidx 98) [parameter "ntf-connective-name" (sidx 92)],
    constructor "tptp92-ast:nxf-long-connective:alt-2" (sidx 98) [parameter "ntf-connective-name" (sidx 92), parameter "nxf-parameter-list" (sidx 100)],
    constructor "tptp92-ast:nxf-parameter-list:alt-1" (sidx 100) [parameter "nxf-parameter" (sidx 99)],
    constructor "tptp92-ast:nxf-parameter-list:alt-2" (sidx 100) [parameter "nxf-parameter" (sidx 99), parameter "nxf-parameter-list" (sidx 100)],
    constructor "tptp92-ast:nxf-parameter:alt-1" (sidx 99) [parameter "ntf-index" (sidx 93)]
  ],
  [
    constructor "tptp92-ast:nxf-parameter:alt-2" (sidx 99) [parameter "nxf-key-pair" (sidx 97)],
    constructor "tptp92-ast:optional-info:alt-1" (sidx 101) [parameter "useful-info" (sidx 233)],
    constructor "tptp92-ast:optional-info:alt-2" (sidx 101) [],
    constructor "tptp92-ast:parent-details:alt-1" (sidx 102) [parameter "general-term" (sidx 72)],
    constructor "tptp92-ast:parent-details:alt-2" (sidx 102) [],
    constructor "tptp92-ast:parent-info:alt-1" (sidx 103) [parameter "source" (sidx 106), parameter "parent-details" (sidx 102)],
    constructor "tptp92-ast:parent-list:alt-1" (sidx 104) [parameter "parent-info" (sidx 103), parameter "comma-parent-info" (sidx 237)],
    constructor "tptp92-ast:parents:alt-1" (sidx 105) [],
    constructor "tptp92-ast:parents:alt-2" (sidx 105) [parameter "parent-list" (sidx 104)],
    constructor "tptp92-ast:source-span" (sidx 107) [parameter "start" (sidx 0), parameter "stop" (sidx 0)],
    constructor "tptp92-ast:source:alt-1" (sidx 106) [parameter "dag-source" (sidx 22)],
    constructor "tptp92-ast:source:alt-2" (sidx 106) [parameter "internal-source" (sidx 82)],
    constructor "tptp92-ast:source:alt-3" (sidx 106) [parameter "external-source" (sidx 29)],
    constructor "tptp92-ast:source:alt-4" (sidx 106) [],
    constructor "tptp92-ast:source:alt-5" (sidx 106) [parameter "sources" (sidx 108)],
    constructor "tptp92-ast:sources:alt-1" (sidx 108) [parameter "source" (sidx 106)]
  ],
  [
    constructor "tptp92-ast:sources:alt-2" (sidx 108) [parameter "source" (sidx 106), parameter "sources" (sidx 108)],
    constructor "tptp92-ast:space-name:alt-1" (sidx 109) [parameter "name" (sidx 84)],
    constructor "tptp92-ast:subtype-sign:alt-1" (sidx 110) [],
    constructor "tptp92-ast:system-constant:alt-1" (sidx 111) [parameter "system-functor" (sidx 112)],
    constructor "tptp92-ast:system-functor:alt-1" (sidx 112) [parameter "atomic-system-word" (sidx 8)],
    constructor "tptp92-ast:tcf-annotated:alt-1" (sidx 113) [parameter "name" (sidx 84), parameter "formula-role" (sidx 66), parameter "tcf-formula" (sidx 114), parameter "annotations" (sidx 3)],
    constructor "tptp92-ast:tcf-formula:alt-1" (sidx 114) [parameter "tcf-logic-formula" (sidx 115)],
    constructor "tptp92-ast:tcf-formula:alt-2" (sidx 114) [parameter "tff-atom-typing" (sidx 121)],
    constructor "tptp92-ast:tcf-logic-formula:alt-1" (sidx 115) [parameter "tcf-quantified-formula" (sidx 116)],
    constructor "tptp92-ast:tcf-logic-formula:alt-2" (sidx 115) [parameter "cnf-formula" (sidx 12)],
    constructor "tptp92-ast:tcf-quantified-formula:alt-1" (sidx 116) [parameter "tff-variable-list" (sidx 157), parameter "tcf-logic-formula" (sidx 115)],
    constructor "tptp92-ast:tf1-quantified-type:alt-1" (sidx 117) [parameter "type-quantifier" (sidx 230), parameter "tff-variable-list" (sidx 157), parameter "tff-monotype" (sidx 135)],
    constructor "tptp92-ast:tff-and-formula:alt-1" (sidx 118) [parameter "tff-unit-formula-1" (sidx 152), parameter "tff-unit-formula-2" (sidx 152)],
    constructor "tptp92-ast:tff-and-formula:alt-2" (sidx 118) [parameter "tff-and-formula" (sidx 118), parameter "tff-unit-formula" (sidx 152)],
    constructor "tptp92-ast:tff-annotated:alt-1" (sidx 119) [parameter "name" (sidx 84), parameter "formula-role" (sidx 66), parameter "tff-formula" (sidx 131), parameter "annotations" (sidx 3)],
    constructor "tptp92-ast:tff-arguments:alt-1" (sidx 120) [parameter "tff-term" (sidx 145), parameter "comma-tff-term" (sidx 238)]
  ],
  [
    constructor "tptp92-ast:tff-atom-typing-list:alt-1" (sidx 122) [parameter "tff-atom-typing" (sidx 121)],
    constructor "tptp92-ast:tff-atom-typing-list:alt-2" (sidx 122) [parameter "tff-atom-typing" (sidx 121), parameter "tff-atom-typing-list" (sidx 122)],
    constructor "tptp92-ast:tff-atom-typing:alt-1" (sidx 121) [parameter "untyped-atom" (sidx 232), parameter "tff-top-level-type" (sidx 146)],
    constructor "tptp92-ast:tff-atom-typing:alt-2" (sidx 121) [parameter "tff-atom-typing" (sidx 121)],
    constructor "tptp92-ast:tff-atomic-formula:alt-1" (sidx 123) [parameter "tff-plain-atomic" (sidx 138)],
    constructor "tptp92-ast:tff-atomic-formula:alt-2" (sidx 123) [parameter "tff-defined-atomic" (sidx 128)],
    constructor "tptp92-ast:tff-atomic-formula:alt-3" (sidx 123) [parameter "tff-system-atomic" (sidx 144)],
    constructor "tptp92-ast:tff-atomic-type:alt-1" (sidx 124) [parameter "type-constant" (sidx 228)],
    constructor "tptp92-ast:tff-atomic-type:alt-2" (sidx 124) [parameter "defined-type" (sidx 28)],
    constructor "tptp92-ast:tff-atomic-type:alt-3" (sidx 124) [parameter "variable" (sidx 234)],
    constructor "tptp92-ast:tff-atomic-type:alt-4" (sidx 124) [parameter "type-functor" (sidx 229), parameter "tff-type-arguments" (sidx 147)],
    constructor "tptp92-ast:tff-atomic-type:alt-5" (sidx 124) [parameter "tff-atomic-type" (sidx 124)],
    constructor "tptp92-ast:tff-atomic-type:alt-6" (sidx 124) [parameter "txf-tuple-type" (sidx 226)],
    constructor "tptp92-ast:tff-binary-assoc:alt-1" (sidx 125) [parameter "tff-or-formula" (sidx 137)],
    constructor "tptp92-ast:tff-binary-assoc:alt-2" (sidx 125) [parameter "tff-and-formula" (sidx 118)],
    constructor "tptp92-ast:tff-binary-formula:alt-1" (sidx 126) [parameter "tff-binary-nonassoc" (sidx 127)]
  ],
  [
    constructor "tptp92-ast:tff-binary-formula:alt-2" (sidx 126) [parameter "tff-binary-assoc" (sidx 125)],
    constructor "tptp92-ast:tff-binary-nonassoc:alt-1" (sidx 127) [parameter "tff-unit-formula-1" (sidx 152), parameter "nonassoc-connective" (sidx 90), parameter "tff-unit-formula-2" (sidx 152)],
    constructor "tptp92-ast:tff-defined-atomic:alt-1" (sidx 128) [parameter "tff-defined-plain" (sidx 130)],
    constructor "tptp92-ast:tff-defined-infix:alt-1" (sidx 129) [parameter "tff-unitary-term-1" (sidx 154), parameter "defined-infix-pred" (sidx 26), parameter "tff-unitary-term-2" (sidx 154)],
    constructor "tptp92-ast:tff-defined-plain:alt-1" (sidx 130) [parameter "defined-constant" (sidx 24)],
    constructor "tptp92-ast:tff-defined-plain:alt-2" (sidx 130) [parameter "defined-functor" (sidx 25), parameter "tff-arguments" (sidx 120)],
    constructor "tptp92-ast:tff-defined-plain:alt-3" (sidx 130) [parameter "nxf-atom" (sidx 96)],
    constructor "tptp92-ast:tff-defined-plain:alt-4" (sidx 130) [parameter "txf-let" (sidx 218)],
    constructor "tptp92-ast:tff-formula:alt-1" (sidx 131) [parameter "tff-logic-formula" (sidx 133)],
    constructor "tptp92-ast:tff-formula:alt-2" (sidx 131) [parameter "tff-atom-typing" (sidx 121)],
    constructor "tptp92-ast:tff-formula:alt-3" (sidx 131) [parameter "tff-subtype" (sidx 143)],
    constructor "tptp92-ast:tff-infix-unary:alt-1" (sidx 132) [parameter "tff-unitary-term-1" (sidx 154), parameter "infix-inequality" (sidx 81), parameter "tff-unitary-term-2" (sidx 154)],
    constructor "tptp92-ast:tff-logic-formula:alt-1" (sidx 133) [parameter "tff-unitary-formula" (sidx 153)],
    constructor "tptp92-ast:tff-logic-formula:alt-2" (sidx 133) [parameter "tff-unary-formula" (sidx 151)],
    constructor "tptp92-ast:tff-logic-formula:alt-3" (sidx 133) [parameter "tff-binary-formula" (sidx 126)],
    constructor "tptp92-ast:tff-logic-formula:alt-4" (sidx 133) [parameter "tff-defined-infix" (sidx 129)]
  ],
  [
    constructor "tptp92-ast:tff-logic-formula:alt-5" (sidx 133) [parameter "txf-definition" (sidx 217)],
    constructor "tptp92-ast:tff-logic-formula:alt-6" (sidx 133) [parameter "txf-sequent" (sidx 224)],
    constructor "tptp92-ast:tff-mapping-type:alt-1" (sidx 134) [parameter "tff-unitary-type" (sidx 155), parameter "tff-atomic-type" (sidx 124)],
    constructor "tptp92-ast:tff-monotype:alt-1" (sidx 135) [parameter "tff-atomic-type" (sidx 124)],
    constructor "tptp92-ast:tff-monotype:alt-2" (sidx 135) [parameter "tff-mapping-type" (sidx 134)],
    constructor "tptp92-ast:tff-monotype:alt-3" (sidx 135) [parameter "tf1-quantified-type" (sidx 117)],
    constructor "tptp92-ast:tff-non-atomic-type:alt-1" (sidx 136) [parameter "tff-mapping-type" (sidx 134)],
    constructor "tptp92-ast:tff-non-atomic-type:alt-2" (sidx 136) [parameter "tf1-quantified-type" (sidx 117)],
    constructor "tptp92-ast:tff-non-atomic-type:alt-3" (sidx 136) [parameter "tff-non-atomic-type" (sidx 136)],
    constructor "tptp92-ast:tff-or-formula:alt-1" (sidx 137) [parameter "tff-unit-formula-1" (sidx 152), parameter "tff-unit-formula-2" (sidx 152)],
    constructor "tptp92-ast:tff-or-formula:alt-2" (sidx 137) [parameter "tff-or-formula" (sidx 137), parameter "tff-unit-formula" (sidx 152)],
    constructor "tptp92-ast:tff-plain-atomic:alt-1" (sidx 138) [parameter "constant" (sidx 19)],
    constructor "tptp92-ast:tff-plain-atomic:alt-2" (sidx 138) [parameter "functor" (sidx 68), parameter "tff-arguments" (sidx 120)],
    constructor "tptp92-ast:tff-prefix-unary:alt-1" (sidx 139) [parameter "tff-unary-connective" (sidx 150), parameter "tff-preunit-formula" (sidx 140)],
    constructor "tptp92-ast:tff-preunit-formula:alt-1" (sidx 140) [parameter "tff-unitary-formula" (sidx 153)],
    constructor "tptp92-ast:tff-preunit-formula:alt-2" (sidx 140) [parameter "tff-prefix-unary" (sidx 139)]
  ],
  [
    constructor "tptp92-ast:tff-quantified-formula:alt-1" (sidx 141) [parameter "tff-quantifier" (sidx 142), parameter "tff-variable-list" (sidx 157), parameter "tff-unit-formula" (sidx 152)],
    constructor "tptp92-ast:tff-quantifier:alt-1" (sidx 142) [parameter "fof-quantifier" (sidx 56)],
    constructor "tptp92-ast:tff-quantifier:alt-2" (sidx 142) [],
    constructor "tptp92-ast:tff-subtype:alt-1" (sidx 143) [parameter "untyped-atom" (sidx 232), parameter "subtype-sign" (sidx 110), parameter "atom" (sidx 6)],
    constructor "tptp92-ast:tff-system-atomic:alt-1" (sidx 144) [parameter "system-constant" (sidx 111)],
    constructor "tptp92-ast:tff-system-atomic:alt-2" (sidx 144) [parameter "system-functor" (sidx 112), parameter "tff-arguments" (sidx 120)],
    constructor "tptp92-ast:tff-term:alt-1" (sidx 145) [parameter "tff-logic-formula" (sidx 133)],
    constructor "tptp92-ast:tff-term:alt-2" (sidx 145) [parameter "defined-term" (sidx 27)],
    constructor "tptp92-ast:tff-term:alt-3" (sidx 145) [parameter "txf-tuple" (sidx 225)],
    constructor "tptp92-ast:tff-top-level-type:alt-1" (sidx 146) [parameter "tff-atomic-type" (sidx 124)],
    constructor "tptp92-ast:tff-top-level-type:alt-2" (sidx 146) [parameter "tff-non-atomic-type" (sidx 136)],
    constructor "tptp92-ast:tff-type-arguments:alt-1" (sidx 147) [parameter "tff-atomic-type" (sidx 124)],
    constructor "tptp92-ast:tff-type-arguments:alt-2" (sidx 147) [parameter "tff-atomic-type" (sidx 124), parameter "tff-type-arguments" (sidx 147)],
    constructor "tptp92-ast:tff-type-list:alt-1" (sidx 148) [parameter "tff-top-level-type" (sidx 146)],
    constructor "tptp92-ast:tff-type-list:alt-2" (sidx 148) [parameter "tff-top-level-type" (sidx 146), parameter "tff-type-list" (sidx 148)],
    constructor "tptp92-ast:tff-typed-variable:alt-1" (sidx 149) [parameter "variable" (sidx 234), parameter "tff-atomic-type" (sidx 124)]
  ],
  [
    constructor "tptp92-ast:tff-unary-connective:alt-1" (sidx 150) [parameter "unary-connective" (sidx 231)],
    constructor "tptp92-ast:tff-unary-connective:alt-2" (sidx 150) [parameter "ntf-short-connective" (sidx 94)],
    constructor "tptp92-ast:tff-unary-formula:alt-1" (sidx 151) [parameter "tff-prefix-unary" (sidx 139)],
    constructor "tptp92-ast:tff-unary-formula:alt-2" (sidx 151) [parameter "tff-infix-unary" (sidx 132)],
    constructor "tptp92-ast:tff-unit-formula:alt-1" (sidx 152) [parameter "tff-unitary-formula" (sidx 153)],
    constructor "tptp92-ast:tff-unit-formula:alt-2" (sidx 152) [parameter "tff-unary-formula" (sidx 151)],
    constructor "tptp92-ast:tff-unit-formula:alt-3" (sidx 152) [parameter "tff-defined-infix" (sidx 129)],
    constructor "tptp92-ast:tff-unitary-formula:alt-1" (sidx 153) [parameter "tff-quantified-formula" (sidx 141)],
    constructor "tptp92-ast:tff-unitary-formula:alt-2" (sidx 153) [parameter "tff-atomic-formula" (sidx 123)],
    constructor "tptp92-ast:tff-unitary-formula:alt-3" (sidx 153) [parameter "txf-unitary-formula" (sidx 227)],
    constructor "tptp92-ast:tff-unitary-formula:alt-4" (sidx 153) [parameter "tff-logic-formula" (sidx 133)],
    constructor "tptp92-ast:tff-unitary-term:alt-1" (sidx 154) [parameter "tff-atomic-formula" (sidx 123)],
    constructor "tptp92-ast:tff-unitary-term:alt-2" (sidx 154) [parameter "defined-term" (sidx 27)],
    constructor "tptp92-ast:tff-unitary-term:alt-3" (sidx 154) [parameter "txf-tuple" (sidx 225)],
    constructor "tptp92-ast:tff-unitary-term:alt-4" (sidx 154) [parameter "variable" (sidx 234)],
    constructor "tptp92-ast:tff-unitary-term:alt-5" (sidx 154) [parameter "tff-logic-formula" (sidx 133)]
  ],
  [
    constructor "tptp92-ast:tff-unitary-type:alt-1" (sidx 155) [parameter "tff-atomic-type" (sidx 124)],
    constructor "tptp92-ast:tff-unitary-type:alt-2" (sidx 155) [parameter "tff-xprod-type" (sidx 158)],
    constructor "tptp92-ast:tff-variable-list:alt-1" (sidx 157) [parameter "tff-variable" (sidx 156)],
    constructor "tptp92-ast:tff-variable-list:alt-2" (sidx 157) [parameter "tff-variable" (sidx 156), parameter "tff-variable-list" (sidx 157)],
    constructor "tptp92-ast:tff-variable:alt-1" (sidx 156) [parameter "tff-typed-variable" (sidx 149)],
    constructor "tptp92-ast:tff-variable:alt-2" (sidx 156) [parameter "variable" (sidx 234)],
    constructor "tptp92-ast:tff-xprod-type:alt-1" (sidx 158) [parameter "tff-unitary-type" (sidx 155), parameter "tff-atomic-type" (sidx 124)],
    constructor "tptp92-ast:tff-xprod-type:alt-2" (sidx 158) [parameter "tff-xprod-type" (sidx 158), parameter "tff-atomic-type" (sidx 124)],
    constructor "tptp92-ast:th0-quantifier:alt-1" (sidx 159) [],
    constructor "tptp92-ast:th0-quantifier:alt-2" (sidx 159) [],
    constructor "tptp92-ast:th0-quantifier:alt-3" (sidx 159) [],
    constructor "tptp92-ast:th1-defined-term:alt-1" (sidx 160) [],
    constructor "tptp92-ast:th1-defined-term:alt-2" (sidx 160) [],
    constructor "tptp92-ast:th1-defined-term:alt-3" (sidx 160) [],
    constructor "tptp92-ast:th1-defined-term:alt-4" (sidx 160) [],
    constructor "tptp92-ast:th1-defined-term:alt-5" (sidx 160) []
  ],
  [
    constructor "tptp92-ast:theory-name:alt-1" (sidx 162) [parameter "atomic-word" (sidx 9)],
    constructor "tptp92-ast:theory:alt-1" (sidx 161) [parameter "theory-name" (sidx 162), parameter "optional-info" (sidx 101)],
    constructor "tptp92-ast:thf-and-formula:alt-1" (sidx 163) [parameter "thf-unit-formula-1" (sidx 207), parameter "thf-unit-formula-2" (sidx 207)],
    constructor "tptp92-ast:thf-and-formula:alt-2" (sidx 163) [parameter "thf-and-formula" (sidx 163), parameter "thf-unit-formula" (sidx 207)],
    constructor "tptp92-ast:thf-annotated:alt-1" (sidx 164) [parameter "name" (sidx 84), parameter "formula-role" (sidx 66), parameter "thf-formula" (sidx 181), parameter "annotations" (sidx 3)],
    constructor "tptp92-ast:thf-apply-formula:alt-1" (sidx 165) [parameter "thf-unit-formula-1" (sidx 207), parameter "thf-unit-formula-2" (sidx 207)],
    constructor "tptp92-ast:thf-apply-formula:alt-2" (sidx 165) [parameter "thf-apply-formula" (sidx 165), parameter "thf-unit-formula" (sidx 207)],
    constructor "tptp92-ast:thf-apply-type:alt-1" (sidx 166) [parameter "thf-apply-formula" (sidx 165)],
    constructor "tptp92-ast:thf-arguments:alt-1" (sidx 167) [parameter "thf-formula-list" (sidx 182)],
    constructor "tptp92-ast:thf-atom-typing-list:alt-1" (sidx 169) [parameter "thf-atom-typing" (sidx 168)],
    constructor "tptp92-ast:thf-atom-typing-list:alt-2" (sidx 169) [parameter "thf-atom-typing" (sidx 168), parameter "thf-atom-typing-list" (sidx 169)],
    constructor "tptp92-ast:thf-atom-typing:alt-1" (sidx 168) [parameter "untyped-atom" (sidx 232), parameter "thf-top-level-type" (sidx 201)],
    constructor "tptp92-ast:thf-atom-typing:alt-2" (sidx 168) [parameter "thf-atom-typing" (sidx 168)],
    constructor "tptp92-ast:thf-atomic-formula:alt-1" (sidx 170) [parameter "thf-plain-atomic" (sidx 192)],
    constructor "tptp92-ast:thf-atomic-formula:alt-2" (sidx 170) [parameter "thf-defined-atomic" (sidx 176)],
    constructor "tptp92-ast:thf-atomic-formula:alt-3" (sidx 170) [parameter "thf-system-atomic" (sidx 200)]
  ],
  [
    constructor "tptp92-ast:thf-atomic-formula:alt-4" (sidx 170) [parameter "thf-fof-function" (sidx 180)],
    constructor "tptp92-ast:thf-binary-assoc:alt-1" (sidx 171) [parameter "thf-or-formula" (sidx 191)],
    constructor "tptp92-ast:thf-binary-assoc:alt-2" (sidx 171) [parameter "thf-and-formula" (sidx 163)],
    constructor "tptp92-ast:thf-binary-assoc:alt-3" (sidx 171) [parameter "thf-apply-formula" (sidx 165)],
    constructor "tptp92-ast:thf-binary-formula:alt-1" (sidx 172) [parameter "thf-binary-nonassoc" (sidx 173)],
    constructor "tptp92-ast:thf-binary-formula:alt-2" (sidx 172) [parameter "thf-binary-assoc" (sidx 171)],
    constructor "tptp92-ast:thf-binary-formula:alt-3" (sidx 172) [parameter "thf-binary-type" (sidx 174)],
    constructor "tptp92-ast:thf-binary-nonassoc:alt-1" (sidx 173) [parameter "thf-unit-formula-1" (sidx 207), parameter "nonassoc-connective" (sidx 90), parameter "thf-unit-formula-2" (sidx 207)],
    constructor "tptp92-ast:thf-binary-type:alt-1" (sidx 174) [parameter "thf-mapping-type" (sidx 190)],
    constructor "tptp92-ast:thf-binary-type:alt-2" (sidx 174) [parameter "thf-xprod-type" (sidx 212)],
    constructor "tptp92-ast:thf-binary-type:alt-3" (sidx 174) [parameter "thf-union-type" (sidx 206)],
    constructor "tptp92-ast:thf-conn-term:alt-1" (sidx 175) [parameter "nonassoc-connective" (sidx 90)],
    constructor "tptp92-ast:thf-conn-term:alt-2" (sidx 175) [parameter "assoc-connective" (sidx 5)],
    constructor "tptp92-ast:thf-conn-term:alt-3" (sidx 175) [parameter "infix-equality" (sidx 80)],
    constructor "tptp92-ast:thf-conn-term:alt-4" (sidx 175) [parameter "infix-inequality" (sidx 81)],
    constructor "tptp92-ast:thf-conn-term:alt-5" (sidx 175) [parameter "thf-unary-connective" (sidx 204)]
  ],
  [
    constructor "tptp92-ast:thf-defined-atomic:alt-1" (sidx 176) [parameter "defined-constant" (sidx 24)],
    constructor "tptp92-ast:thf-defined-atomic:alt-2" (sidx 176) [parameter "thf-defined-term" (sidx 178)],
    constructor "tptp92-ast:thf-defined-atomic:alt-3" (sidx 176) [parameter "thf-conn-term" (sidx 175)],
    constructor "tptp92-ast:thf-defined-atomic:alt-4" (sidx 176) [parameter "nhf-long-connective" (sidx 87)],
    constructor "tptp92-ast:thf-defined-atomic:alt-5" (sidx 176) [parameter "thf-let" (sidx 184)],
    constructor "tptp92-ast:thf-defined-infix:alt-1" (sidx 177) [parameter "thf-unitary-term-1" (sidx 209), parameter "defined-infix-pred" (sidx 26), parameter "thf-unitary-term-2" (sidx 209)],
    constructor "tptp92-ast:thf-defined-term:alt-1" (sidx 178) [parameter "defined-term" (sidx 27)],
    constructor "tptp92-ast:thf-defined-term:alt-2" (sidx 178) [parameter "th1-defined-term" (sidx 160)],
    constructor "tptp92-ast:thf-definition:alt-1" (sidx 179) [parameter "thf-atomic-formula" (sidx 170), parameter "identical" (sidx 75), parameter "thf-logic-formula" (sidx 189)],
    constructor "tptp92-ast:thf-fof-function:alt-1" (sidx 180) [parameter "functor" (sidx 68), parameter "thf-arguments" (sidx 167)],
    constructor "tptp92-ast:thf-fof-function:alt-2" (sidx 180) [parameter "defined-functor" (sidx 25), parameter "thf-arguments" (sidx 167)],
    constructor "tptp92-ast:thf-fof-function:alt-3" (sidx 180) [parameter "system-functor" (sidx 112), parameter "thf-arguments" (sidx 167)],
    constructor "tptp92-ast:thf-formula-list:alt-1" (sidx 182) [parameter "thf-logic-formula" (sidx 189), parameter "comma-thf-logic-formula" (sidx 239)],
    constructor "tptp92-ast:thf-formula:alt-1" (sidx 181) [parameter "thf-logic-formula" (sidx 189)],
    constructor "tptp92-ast:thf-formula:alt-2" (sidx 181) [parameter "thf-atom-typing" (sidx 168)],
    constructor "tptp92-ast:thf-formula:alt-3" (sidx 181) [parameter "thf-subtype" (sidx 199)]
  ],
  [
    constructor "tptp92-ast:thf-infix-unary:alt-1" (sidx 183) [parameter "thf-unitary-term-1" (sidx 209), parameter "infix-inequality" (sidx 81), parameter "thf-unitary-term-2" (sidx 209)],
    constructor "tptp92-ast:thf-let-defn-list:alt-1" (sidx 186) [parameter "thf-let-defn" (sidx 185)],
    constructor "tptp92-ast:thf-let-defn-list:alt-2" (sidx 186) [parameter "thf-let-defn" (sidx 185), parameter "thf-let-defn-list" (sidx 186)],
    constructor "tptp92-ast:thf-let-defn:alt-1" (sidx 185) [parameter "thf-logic-formula-1" (sidx 189), parameter "assignment" (sidx 4), parameter "thf-logic-formula-2" (sidx 189)],
    constructor "tptp92-ast:thf-let-defns:alt-1" (sidx 187) [parameter "thf-let-defn" (sidx 185)],
    constructor "tptp92-ast:thf-let-defns:alt-2" (sidx 187) [parameter "thf-let-defn-list" (sidx 186)],
    constructor "tptp92-ast:thf-let-types:alt-1" (sidx 188) [parameter "thf-atom-typing" (sidx 168)],
    constructor "tptp92-ast:thf-let-types:alt-2" (sidx 188) [parameter "thf-atom-typing-list" (sidx 169)],
    constructor "tptp92-ast:thf-let:alt-1" (sidx 184) [parameter "thf-let-types" (sidx 188), parameter "thf-let-defns" (sidx 187), parameter "thf-logic-formula" (sidx 189)],
    constructor "tptp92-ast:thf-logic-formula:alt-1" (sidx 189) [parameter "thf-unitary-formula" (sidx 208)],
    constructor "tptp92-ast:thf-logic-formula:alt-2" (sidx 189) [parameter "thf-unary-formula" (sidx 205)],
    constructor "tptp92-ast:thf-logic-formula:alt-3" (sidx 189) [parameter "thf-binary-formula" (sidx 172)],
    constructor "tptp92-ast:thf-logic-formula:alt-4" (sidx 189) [parameter "thf-defined-infix" (sidx 177)],
    constructor "tptp92-ast:thf-logic-formula:alt-5" (sidx 189) [parameter "thf-definition" (sidx 179)],
    constructor "tptp92-ast:thf-logic-formula:alt-6" (sidx 189) [parameter "thf-sequent" (sidx 198)],
    constructor "tptp92-ast:thf-mapping-type:alt-1" (sidx 190) [parameter "thf-unitary-type-1" (sidx 210), parameter "thf-unitary-type-2" (sidx 210)]
  ],
  [
    constructor "tptp92-ast:thf-mapping-type:alt-2" (sidx 190) [parameter "thf-unitary-type" (sidx 210), parameter "thf-mapping-type" (sidx 190)],
    constructor "tptp92-ast:thf-or-formula:alt-1" (sidx 191) [parameter "thf-unit-formula-1" (sidx 207), parameter "thf-unit-formula-2" (sidx 207)],
    constructor "tptp92-ast:thf-or-formula:alt-2" (sidx 191) [parameter "thf-or-formula" (sidx 191), parameter "thf-unit-formula" (sidx 207)],
    constructor "tptp92-ast:thf-plain-atomic:alt-1" (sidx 192) [parameter "constant" (sidx 19)],
    constructor "tptp92-ast:thf-plain-atomic:alt-2" (sidx 192) [parameter "thf-tuple" (sidx 202)],
    constructor "tptp92-ast:thf-prefix-unary:alt-1" (sidx 193) [parameter "thf-unary-connective" (sidx 204), parameter "thf-preunit-formula" (sidx 194)],
    constructor "tptp92-ast:thf-preunit-formula:alt-1" (sidx 194) [parameter "thf-unitary-formula" (sidx 208)],
    constructor "tptp92-ast:thf-preunit-formula:alt-2" (sidx 194) [parameter "thf-prefix-unary" (sidx 193)],
    constructor "tptp92-ast:thf-quantification:alt-1" (sidx 195) [parameter "thf-quantifier" (sidx 197), parameter "thf-variable-list" (sidx 211)],
    constructor "tptp92-ast:thf-quantified-formula:alt-1" (sidx 196) [parameter "thf-quantification" (sidx 195), parameter "thf-unit-formula" (sidx 207)],
    constructor "tptp92-ast:thf-quantifier:alt-1" (sidx 197) [parameter "tff-quantifier" (sidx 142)],
    constructor "tptp92-ast:thf-quantifier:alt-2" (sidx 197) [parameter "th0-quantifier" (sidx 159)],
    constructor "tptp92-ast:thf-quantifier:alt-3" (sidx 197) [parameter "type-quantifier" (sidx 230)],
    constructor "tptp92-ast:thf-sequent:alt-1" (sidx 198) [parameter "thf-tuple-1" (sidx 202), parameter "gentzen-arrow" (sidx 74), parameter "thf-tuple-2" (sidx 202)],
    constructor "tptp92-ast:thf-subtype:alt-1" (sidx 199) [parameter "untyped-atom" (sidx 232), parameter "subtype-sign" (sidx 110), parameter "atom" (sidx 6)],
    constructor "tptp92-ast:thf-system-atomic:alt-1" (sidx 200) [parameter "system-constant" (sidx 111)]
  ],
  [
    constructor "tptp92-ast:thf-top-level-type:alt-1" (sidx 201) [parameter "thf-unitary-type" (sidx 210)],
    constructor "tptp92-ast:thf-top-level-type:alt-2" (sidx 201) [parameter "thf-mapping-type" (sidx 190)],
    constructor "tptp92-ast:thf-top-level-type:alt-3" (sidx 201) [parameter "thf-apply-type" (sidx 166)],
    constructor "tptp92-ast:thf-tuple:alt-1" (sidx 202) [],
    constructor "tptp92-ast:thf-tuple:alt-2" (sidx 202) [parameter "thf-formula-list" (sidx 182)],
    constructor "tptp92-ast:thf-typed-variable:alt-1" (sidx 203) [parameter "variable" (sidx 234), parameter "thf-top-level-type" (sidx 201)],
    constructor "tptp92-ast:thf-unary-connective:alt-1" (sidx 204) [parameter "unary-connective" (sidx 231)],
    constructor "tptp92-ast:thf-unary-connective:alt-2" (sidx 204) [parameter "ntf-short-connective" (sidx 94)],
    constructor "tptp92-ast:thf-unary-formula:alt-1" (sidx 205) [parameter "thf-prefix-unary" (sidx 193)],
    constructor "tptp92-ast:thf-unary-formula:alt-2" (sidx 205) [parameter "thf-infix-unary" (sidx 183)],
    constructor "tptp92-ast:thf-union-type:alt-1" (sidx 206) [parameter "thf-unitary-type-1" (sidx 210), parameter "thf-unitary-type-2" (sidx 210)],
    constructor "tptp92-ast:thf-union-type:alt-2" (sidx 206) [parameter "thf-union-type" (sidx 206), parameter "thf-unitary-type" (sidx 210)],
    constructor "tptp92-ast:thf-unit-formula:alt-1" (sidx 207) [parameter "thf-unitary-formula" (sidx 208)],
    constructor "tptp92-ast:thf-unit-formula:alt-2" (sidx 207) [parameter "thf-unary-formula" (sidx 205)],
    constructor "tptp92-ast:thf-unit-formula:alt-3" (sidx 207) [parameter "thf-defined-infix" (sidx 177)],
    constructor "tptp92-ast:thf-unitary-formula:alt-1" (sidx 208) [parameter "thf-quantified-formula" (sidx 196)]
  ],
  [
    constructor "tptp92-ast:thf-unitary-formula:alt-2" (sidx 208) [parameter "thf-atomic-formula" (sidx 170)],
    constructor "tptp92-ast:thf-unitary-formula:alt-3" (sidx 208) [parameter "variable" (sidx 234)],
    constructor "tptp92-ast:thf-unitary-formula:alt-4" (sidx 208) [parameter "thf-logic-formula" (sidx 189)],
    constructor "tptp92-ast:thf-unitary-term:alt-1" (sidx 209) [parameter "thf-atomic-formula" (sidx 170)],
    constructor "tptp92-ast:thf-unitary-term:alt-2" (sidx 209) [parameter "variable" (sidx 234)],
    constructor "tptp92-ast:thf-unitary-term:alt-3" (sidx 209) [parameter "thf-logic-formula" (sidx 189)],
    constructor "tptp92-ast:thf-unitary-type:alt-1" (sidx 210) [parameter "thf-unitary-formula" (sidx 208)],
    constructor "tptp92-ast:thf-variable-list:alt-1" (sidx 211) [parameter "thf-typed-variable" (sidx 203)],
    constructor "tptp92-ast:thf-variable-list:alt-2" (sidx 211) [parameter "thf-typed-variable" (sidx 203), parameter "thf-variable-list" (sidx 211)],
    constructor "tptp92-ast:thf-xprod-type:alt-1" (sidx 212) [parameter "thf-unitary-type-1" (sidx 210), parameter "thf-unitary-type-2" (sidx 210)],
    constructor "tptp92-ast:thf-xprod-type:alt-2" (sidx 212) [parameter "thf-xprod-type" (sidx 212), parameter "thf-unitary-type" (sidx 210)],
    constructor "tptp92-ast:token:back-quoted" (sidx 241) [parameter "lexeme" (sidx 1)],
    constructor "tptp92-ast:token:distinct-object" (sidx 242) [parameter "lexeme" (sidx 1)],
    constructor "tptp92-ast:token:dollar-dollar-word" (sidx 243) [parameter "lexeme" (sidx 1)],
    constructor "tptp92-ast:token:dollar-word" (sidx 244) [parameter "lexeme" (sidx 1)],
    constructor "tptp92-ast:token:integer" (sidx 245) [parameter "lexeme" (sidx 1)]
  ],
  [
    constructor "tptp92-ast:token:lower-word" (sidx 246) [parameter "lexeme" (sidx 1)],
    constructor "tptp92-ast:token:rational" (sidx 247) [parameter "lexeme" (sidx 1)],
    constructor "tptp92-ast:token:real" (sidx 248) [parameter "lexeme" (sidx 1)],
    constructor "tptp92-ast:token:single-quoted" (sidx 249) [parameter "lexeme" (sidx 1)],
    constructor "tptp92-ast:token:upper-word" (sidx 250) [parameter "lexeme" (sidx 1)],
    constructor "tptp92-ast:tpi-annotated:alt-1" (sidx 213) [parameter "name" (sidx 84), parameter "formula-role" (sidx 66), parameter "tpi-formula" (sidx 214), parameter "annotations" (sidx 3)],
    constructor "tptp92-ast:tpi-formula:alt-1" (sidx 214) [parameter "fof-formula" (sidx 46)],
    constructor "tptp92-ast:tptp-file:alt-1" (sidx 215) [parameter "tptp-input" (sidx 240)],
    constructor "tptp92-ast:tptp-input:alt-1" (sidx 216) [parameter "annotated-formula" (sidx 2), parameter "span" (sidx 107)],
    constructor "tptp92-ast:tptp-input:alt-2" (sidx 216) [parameter "include" (sidx 76), parameter "span" (sidx 107)],
    constructor "tptp92-ast:txf-definition:alt-1" (sidx 217) [parameter "tff-atomic-formula" (sidx 123), parameter "identical" (sidx 75), parameter "tff-term" (sidx 145)],
    constructor "tptp92-ast:txf-let-defn-list:alt-1" (sidx 220) [parameter "txf-let-defn" (sidx 219)],
    constructor "tptp92-ast:txf-let-defn-list:alt-2" (sidx 220) [parameter "txf-let-defn" (sidx 219), parameter "txf-let-defn-list" (sidx 220)],
    constructor "tptp92-ast:txf-let-defn:alt-1" (sidx 219) [parameter "txf-let-lhs" (sidx 222), parameter "assignment" (sidx 4), parameter "tff-term" (sidx 145)],
    constructor "tptp92-ast:txf-let-defns:alt-1" (sidx 221) [parameter "txf-let-defn" (sidx 219)],
    constructor "tptp92-ast:txf-let-defns:alt-2" (sidx 221) [parameter "txf-let-defn-list" (sidx 220)]
  ],
  [
    constructor "tptp92-ast:txf-let-lhs:alt-1" (sidx 222) [parameter "tff-plain-atomic" (sidx 138)],
    constructor "tptp92-ast:txf-let-lhs:alt-2" (sidx 222) [parameter "txf-tuple" (sidx 225)],
    constructor "tptp92-ast:txf-let-types:alt-1" (sidx 223) [parameter "tff-atom-typing" (sidx 121)],
    constructor "tptp92-ast:txf-let-types:alt-2" (sidx 223) [parameter "tff-atom-typing-list" (sidx 122)],
    constructor "tptp92-ast:txf-let:alt-1" (sidx 218) [parameter "txf-let-types" (sidx 223), parameter "txf-let-defns" (sidx 221), parameter "tff-term" (sidx 145)],
    constructor "tptp92-ast:txf-sequent:alt-1" (sidx 224) [parameter "txf-tuple-1" (sidx 225), parameter "gentzen-arrow" (sidx 74), parameter "txf-tuple-2" (sidx 225)],
    constructor "tptp92-ast:txf-tuple-type:alt-1" (sidx 226) [parameter "tff-type-list" (sidx 148)],
    constructor "tptp92-ast:txf-tuple:alt-1" (sidx 225) [],
    constructor "tptp92-ast:txf-tuple:alt-2" (sidx 225) [parameter "tff-arguments" (sidx 120)],
    constructor "tptp92-ast:txf-unitary-formula:alt-1" (sidx 227) [parameter "variable" (sidx 234)],
    constructor "tptp92-ast:type-constant:alt-1" (sidx 228) [parameter "type-functor" (sidx 229)],
    constructor "tptp92-ast:type-functor:alt-1" (sidx 229) [parameter "atomic-word" (sidx 9)],
    constructor "tptp92-ast:type-quantifier:alt-1" (sidx 230) [],
    constructor "tptp92-ast:type-quantifier:alt-2" (sidx 230) [],
    constructor "tptp92-ast:unary-connective:alt-1" (sidx 231) [],
    constructor "tptp92-ast:untyped-atom:alt-1" (sidx 232) [parameter "constant" (sidx 19)]
  ],
  [
    constructor "tptp92-ast:untyped-atom:alt-2" (sidx 232) [parameter "system-constant" (sidx 111)],
    constructor "tptp92-ast:useful-info:alt-1" (sidx 233) [parameter "general-list" (sidx 71)],
    constructor "tptp92-ast:variable:alt-1" (sidx 234) [parameter "upper-word" (sidx 250)]
  ]
]
  satisfying (fun label : String => List.isPrefixOf "tptp92-ast:".toList label.toList)
  as constructorLabelPrefixes

def language : LanguageDef.Source :=
  IndexedConstructorSignature.language
    "TptpOfficialAbstractSyntaxV9200" types constructors

/-- Every indexed constructor contributes its exact grammar rule to the
official abstract-syntax language.  Downstream typed transformations use this
generic membership theorem instead of rescanning the generated table. -/
theorem constructorRule_mem_language
    (index : Fin constructors.length) :
    (constructors.get index).toGrammarRule ∈ language.terms := by
  exact List.mem_map_of_mem (List.get_mem constructors index)

local notation "integerTypeIndex" => (⟨0, by decide⟩ : Fin types.length)

def integerTypeDeclaration : TypeDecl := types.get integerTypeIndex

theorem integerTypeDeclaration_shape :
    integerTypeDeclaration =
      { name := "Integer", carrier := .builtinInt } := by
  rfl

theorem integerTypeDeclaration_mem_language :
    List.Mem integerTypeDeclaration language.types := by
  exact List.get_mem types integerTypeIndex

local notation "stringTypeIndex" => (⟨1, by decide⟩ : Fin types.length)

def stringTypeDeclaration : TypeDecl := types.get stringTypeIndex

theorem stringTypeDeclaration_shape :
    stringTypeDeclaration =
      { name := "String", carrier := .builtinString } := by
  rfl

theorem stringTypeDeclaration_mem_language :
    List.Mem stringTypeDeclaration language.types := by
  exact List.get_mem types stringTypeIndex

/-! The following named rules are the small official-AST fragment used by
semantic serializers.  Naming them here keeps downstream proofs tied to the
generated constructor table without repeatedly normalizing that entire table. -/

local notation "atomicWordQuotedConstructorIndex" => (⟨16, by decide⟩ : Fin constructors.length)

def atomicWordQuotedRule : GrammarRule :=
  (constructors.get atomicWordQuotedConstructorIndex).toGrammarRule

theorem atomicWordQuotedRule_shape : atomicWordQuotedRule = {
    label := "tptp92-ast:atomic-word:alt-2"
    category := "Tptp92Ast:atomic-word"
    params := [.simple "single-quoted"
      (.base "Tptp92AstToken:single-quoted")]
    syntaxPattern := []
    evalPolicy? := none } := by
  rfl

theorem atomicWordQuotedRule_mem_language :
    atomicWordQuotedRule ∈ language.terms :=
  constructorRule_mem_language atomicWordQuotedConstructorIndex

local notation "functorConstructorIndex" => (⟨120, by decide⟩ : Fin constructors.length)

def functorRule : GrammarRule :=
  (constructors.get functorConstructorIndex).toGrammarRule

theorem functorRule_shape : functorRule = {
    label := "tptp92-ast:functor:alt-1"
    category := "Tptp92Ast:functor"
    params := [.simple "atomic-word" (.base "Tptp92Ast:atomic-word")]
    syntaxPattern := []
    evalPolicy? := none } := by
  rfl

theorem functorRule_mem_language : functorRule ∈ language.terms :=
  constructorRule_mem_language functorConstructorIndex

local notation "nameConstructorIndex" => (⟨160, by decide⟩ : Fin constructors.length)

def nameRule : GrammarRule :=
  (constructors.get nameConstructorIndex).toGrammarRule

theorem nameRule_shape : nameRule = {
    label := "tptp92-ast:name:alt-1"
    category := "Tptp92Ast:name"
    params := [.simple "atomic-word" (.base "Tptp92Ast:atomic-word")]
    syntaxPattern := []
    evalPolicy? := none } := by
  rfl

theorem nameRule_mem_language : nameRule ∈ language.terms :=
  constructorRule_mem_language nameConstructorIndex

local notation "singleQuotedConstructorIndex" => (⟨435, by decide⟩ : Fin constructors.length)

def singleQuotedRule : GrammarRule :=
  (constructors.get singleQuotedConstructorIndex).toGrammarRule

theorem singleQuotedRule_shape : singleQuotedRule = {
    label := "tptp92-ast:token:single-quoted"
    category := "Tptp92AstToken:single-quoted"
    params := [.simple "lexeme" (.base "String")]
    syntaxPattern := []
    evalPolicy? := none } := by
  rfl

theorem singleQuotedRule_mem_language :
    singleQuotedRule ∈ language.terms :=
  constructorRule_mem_language singleQuotedConstructorIndex

local notation "upperWordConstructorIndex" => (⟨436, by decide⟩ : Fin constructors.length)

def upperWordRule : GrammarRule :=
  (constructors.get upperWordConstructorIndex).toGrammarRule

theorem upperWordRule_shape : upperWordRule = {
    label := "tptp92-ast:token:upper-word"
    category := "Tptp92AstToken:upper-word"
    params := [.simple "lexeme" (.base "String")]
    syntaxPattern := []
    evalPolicy? := none } := by
  rfl

theorem upperWordRule_mem_language : upperWordRule ∈ language.terms :=
  constructorRule_mem_language upperWordConstructorIndex

local notation "variableConstructorIndex" => (⟨466, by decide⟩ : Fin constructors.length)

def variableRule : GrammarRule :=
  (constructors.get variableConstructorIndex).toGrammarRule

theorem variableRule_shape : variableRule = {
    label := "tptp92-ast:variable:alt-1"
    category := "Tptp92Ast:variable"
    params := [.simple "upper-word" (.base "Tptp92AstToken:upper-word")]
    syntaxPattern := []
    evalPolicy? := none } := by
  rfl

theorem variableRule_mem_language : variableRule ∈ language.terms :=
  constructorRule_mem_language variableConstructorIndex

local notation "sourceSpanConstructorIndex" => (⟨201, by decide⟩ : Fin constructors.length)

def sourceSpanConstructor :
    IndexedConstructorSignature.Constructor types :=
  constructors.get sourceSpanConstructorIndex

theorem sourceSpanConstructor_shape :
    sourceSpanConstructor =
      constructor "tptp92-ast:source-span" (sidx 107) [parameter "start" (sidx 0), parameter "stop" (sidx 0)] := by
  rfl

def sourceSpanRule : GrammarRule :=
  sourceSpanConstructor.toGrammarRule

theorem sourceSpanRule_shape :
    sourceSpanRule = {
      label := "tptp92-ast:source-span"
      category := "Tptp92Ast:source-span"
      params := [
        .simple "start" (.base "Integer"),
        .simple "stop" (.base "Integer")]
      syntaxPattern := []
      evalPolicy? := none
    } := by
  simp [sourceSpanRule, sourceSpanConstructor_shape,
    IndexedConstructorSignature.Constructor.toGrammarRule,
    IndexedConstructorSignature.Parameter.toTermParam]
  exact ⟨rfl, rfl⟩

theorem sourceSpanRule_mem_language :
    List.Mem sourceSpanRule language.terms := by
  exact List.mem_map_of_mem
    (List.get_mem constructors sourceSpanConstructorIndex)

local notation "annotatedInputConstructorIndex" => (⟨440, by decide⟩ : Fin constructors.length)

def annotatedInputConstructor :
    IndexedConstructorSignature.Constructor types :=
  constructors.get annotatedInputConstructorIndex

theorem annotatedInputConstructor_shape :
    annotatedInputConstructor =
      constructor "tptp92-ast:tptp-input:alt-1" (sidx 216) [parameter "annotated-formula" (sidx 2), parameter "span" (sidx 107)] := by
  rfl

def annotatedInputRule : GrammarRule :=
  annotatedInputConstructor.toGrammarRule

theorem annotatedInputRule_shape :
    annotatedInputRule = {
      label := "tptp92-ast:tptp-input:alt-1"
      category := "Tptp92Ast:tptp-input"
      params := [
        .simple "annotated-formula"
          (.base "Tptp92Ast:annotated-formula"),
        .simple "span" (.base "Tptp92Ast:source-span")]
      syntaxPattern := []
      evalPolicy? := none
    } := by
  simp [annotatedInputRule, annotatedInputConstructor_shape,
    IndexedConstructorSignature.Constructor.toGrammarRule,
    IndexedConstructorSignature.Parameter.toTermParam]
  exact ⟨rfl, rfl, rfl⟩

theorem annotatedInputRule_mem_language :
    List.Mem annotatedInputRule language.terms := by
  exact List.mem_map_of_mem
    (List.get_mem constructors annotatedInputConstructorIndex)

local notation "includeInputConstructorIndex" => (⟨441, by decide⟩ : Fin constructors.length)

def includeInputConstructor :
    IndexedConstructorSignature.Constructor types :=
  constructors.get includeInputConstructorIndex

theorem includeInputConstructor_shape :
    includeInputConstructor =
      constructor "tptp92-ast:tptp-input:alt-2" (sidx 216) [parameter "include" (sidx 76), parameter "span" (sidx 107)] := by
  rfl

def includeInputRule : GrammarRule :=
  includeInputConstructor.toGrammarRule

theorem includeInputRule_shape :
    includeInputRule = {
      label := "tptp92-ast:tptp-input:alt-2"
      category := "Tptp92Ast:tptp-input"
      params := [
        .simple "include" (.base "Tptp92Ast:include"),
        .simple "span" (.base "Tptp92Ast:source-span")]
      syntaxPattern := []
      evalPolicy? := none
    } := by
  simp [includeInputRule, includeInputConstructor_shape,
    IndexedConstructorSignature.Constructor.toGrammarRule,
    IndexedConstructorSignature.Parameter.toTermParam]
  exact ⟨rfl, rfl, rfl⟩

theorem includeInputRule_mem_language :
    List.Mem includeInputRule language.terms := by
  exact List.mem_map_of_mem
    (List.get_mem constructors includeInputConstructorIndex)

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
    "TptpOfficialAbstractSyntaxV9200" types constructors
    typesNodup constructorsNodup

private theorem startsWith_as_chars (value pat : String) :
    value.startsWith pat = List.isPrefixOf pat.toList value.toList := by
  apply Bool.eq_iff_iff.mpr
  exact String.startsWith_string_iff.trans List.isPrefixOf_iff_prefix.symm

/-- The generated carrier has exactly the two builtin sorts plus sorts in the
official TPTP AST namespaces.  Signature extensions reuse this boundary rather
than repeatedly unfolding the generated 251-row sort table. -/
theorem typeNames_namespaced :
    language.typeNames.all (fun name =>
      name == "Integer" || name == "String" ||
        name.startsWith "Tptp92Ast") = true := by
  simp only [startsWith_as_chars]
  decide +kernel

/-- Every constructor in the generated official abstract syntax remains in
the namespace assigned by the concrete-syntax projection.  Signature gluing
uses this reusable boundary instead of rescanning all 467 rows. -/
theorem constructorLabels_namespaced :
    (language.terms.map (fun term => term.label)).all
      (fun label => label.startsWith "tptp92-ast:") = true := by
  rw [language, IndexedConstructorSignature.language_termLabels]
  simp only [startsWith_as_chars]
  exact constructorLabelPrefixes

theorem language_inventory :
    language.types.length = 251 ∧
      language.terms.length = 467 ∧
      language.rewrites.length = 0 := by
  decide

def emptyFile : Pattern :=
  a "tptp92-ast:tptp-file:alt-1"
    [a "tptp92-ast:list:tptp92ast-tptp-input:nil"]

def fofAnnotatedExample : Pattern :=
  a "tptp92-ast:fof-annotated:alt-1" [a "tptp92-ast:name:alt-2" [a "tptp92-ast:token:integer" [a "sample"]], a "tptp92-ast:formula-role:alt-1" [a "tptp92-ast:token:lower-word" [a "sample"]], a "tptp92-ast:fof-formula:alt-2" [a "tptp92-ast:fof-sequent:alt-1" [a "tptp92-ast:fof-formula-tuple:alt-1", a "tptp92-ast:gentzen-arrow:alt-1", a "tptp92-ast:fof-formula-tuple:alt-1"]], a "tptp92-ast:annotations:alt-2"]

def cnfAnnotatedExample : Pattern :=
  a "tptp92-ast:cnf-annotated:alt-1" [a "tptp92-ast:name:alt-2" [a "tptp92-ast:token:integer" [a "sample"]], a "tptp92-ast:formula-role:alt-1" [a "tptp92-ast:token:lower-word" [a "sample"]], a "tptp92-ast:cnf-formula:alt-1" [a "tptp92-ast:cnf-disjunction:alt-1" [a "tptp92-ast:cnf-literal:alt-4" [a "tptp92-ast:fof-infix-unary:alt-1" [a "tptp92-ast:fof-term:alt-2" [a "tptp92-ast:variable:alt-1" [a "tptp92-ast:token:upper-word" [a "sample"]]], a "tptp92-ast:infix-inequality:alt-1", a "tptp92-ast:fof-term:alt-2" [a "tptp92-ast:variable:alt-1" [a "tptp92-ast:token:upper-word" [a "sample"]]]]]]], a "tptp92-ast:annotations:alt-2"]

def tffAnnotatedExample : Pattern :=
  a "tptp92-ast:tff-annotated:alt-1" [a "tptp92-ast:name:alt-2" [a "tptp92-ast:token:integer" [a "sample"]], a "tptp92-ast:formula-role:alt-1" [a "tptp92-ast:token:lower-word" [a "sample"]], a "tptp92-ast:tff-formula:alt-1" [a "tptp92-ast:tff-logic-formula:alt-6" [a "tptp92-ast:txf-sequent:alt-1" [a "tptp92-ast:txf-tuple:alt-1", a "tptp92-ast:gentzen-arrow:alt-1", a "tptp92-ast:txf-tuple:alt-1"]]], a "tptp92-ast:annotations:alt-2"]

def tcfAnnotatedExample : Pattern :=
  a "tptp92-ast:tcf-annotated:alt-1" [a "tptp92-ast:name:alt-2" [a "tptp92-ast:token:integer" [a "sample"]], a "tptp92-ast:formula-role:alt-1" [a "tptp92-ast:token:lower-word" [a "sample"]], a "tptp92-ast:tcf-formula:alt-2" [a "tptp92-ast:tff-atom-typing:alt-1" [a "tptp92-ast:untyped-atom:alt-1" [a "tptp92-ast:constant:alt-1" [a "tptp92-ast:functor:alt-1" [a "tptp92-ast:atomic-word:alt-1" [a "tptp92-ast:token:lower-word" [a "sample"]]]]], a "tptp92-ast:tff-top-level-type:alt-1" [a "tptp92-ast:tff-atomic-type:alt-3" [a "tptp92-ast:variable:alt-1" [a "tptp92-ast:token:upper-word" [a "sample"]]]]]], a "tptp92-ast:annotations:alt-2"]

def thfAnnotatedExample : Pattern :=
  a "tptp92-ast:thf-annotated:alt-1" [a "tptp92-ast:name:alt-2" [a "tptp92-ast:token:integer" [a "sample"]], a "tptp92-ast:formula-role:alt-1" [a "tptp92-ast:token:lower-word" [a "sample"]], a "tptp92-ast:thf-formula:alt-1" [a "tptp92-ast:thf-logic-formula:alt-1" [a "tptp92-ast:thf-unitary-formula:alt-3" [a "tptp92-ast:variable:alt-1" [a "tptp92-ast:token:upper-word" [a "sample"]]]]], a "tptp92-ast:annotations:alt-2"]

def tpiAnnotatedExample : Pattern :=
  a "tptp92-ast:tpi-annotated:alt-1" [a "tptp92-ast:name:alt-2" [a "tptp92-ast:token:integer" [a "sample"]], a "tptp92-ast:formula-role:alt-1" [a "tptp92-ast:token:lower-word" [a "sample"]], a "tptp92-ast:tpi-formula:alt-1" [a "tptp92-ast:fof-formula:alt-2" [a "tptp92-ast:fof-sequent:alt-1" [a "tptp92-ast:fof-formula-tuple:alt-1", a "tptp92-ast:gentzen-arrow:alt-1", a "tptp92-ast:fof-formula-tuple:alt-1"]]], a "tptp92-ast:annotations:alt-2"]

def nhfLongConnectiveExample : Pattern :=
  a "tptp92-ast:nhf-long-connective:alt-1" [a "tptp92-ast:ntf-connective-name:alt-1" [a "tptp92-ast:def-or-sys-constant:alt-1" [a "tptp92-ast:defined-constant:alt-1" [a "tptp92-ast:defined-functor:alt-1" [a "tptp92-ast:atomic-defined-word:alt-1" [a "tptp92-ast:token:dollar-word" [a "sample"]]]]]]]

theorem empty_file_inhabits_root :
    checkHasType language WellSorted.FreeTypeContext.empty [] emptyFile
      (.base "Tptp92Ast:tptp-file") = true := by
  decide +kernel

theorem empty_file_not_fof_formula :
    checkHasType language WellSorted.FreeTypeContext.empty [] emptyFile
      (.base "Tptp92Ast:fof-formula") = false := by
  decide +kernel

theorem root_list_sort_is_present :
    "Tptp92AstList:tptp92ast-tptp-input" ∈ language.types.map TypeDecl.name := by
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

noncomputable def oslf := langOSLF language "Tptp92Ast:tptp-file"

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
#print axioms constructorLabels_namespaced
#print axioms integerTypeDeclaration_mem_language
#print axioms sourceSpanRule_shape
#print axioms sourceSpanRule_mem_language
#print axioms annotatedInputRule_shape
#print axioms annotatedInputRule_mem_language
#print axioms includeInputRule_shape
#print axioms includeInputRule_mem_language
#print axioms empty_file_inhabits_root
#print axioms empty_file_not_fof_formula
#print axioms root_list_sort_is_present
#print axioms theory_no_step
#print axioms galois
#print axioms wire_isSome

end Mettapedia.GSLT.LanguageDef.TptpOfficialAbstractSyntax
