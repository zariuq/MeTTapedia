module

public import Mettapedia.GSLT.LanguageDef.RewriteValidationVocabulary
import all Mettapedia.GSLT.LanguageDef.RewriteValidationVocabulary
public import Mettapedia.GSLT.LanguageDef.BaseSortOperatorRows
import all Mettapedia.GSLT.LanguageDef.BaseSortOperatorRows
public import Mettapedia.GSLT.LanguageDef.BaseSortDeclarations
import all Mettapedia.GSLT.LanguageDef.BaseSortDeclarations
public import Mettapedia.GSLT.LanguageDef.StructuralInclusion
import all Mettapedia.GSLT.LanguageDef.StructuralInclusion
public import Mettapedia.GSLT.LanguageDef.TptpFofDefinitionalCnfLanguageDef
import all Mettapedia.GSLT.LanguageDef.TptpFofDefinitionalCnfLanguageDef
public import Mettapedia.GSLT.LanguageDef.RewriteValidationCertificate
import all Mettapedia.GSLT.LanguageDef.RewriteValidationCertificate
public import Mettapedia.GSLT.LanguageDef.StructuralCategory
import all Mettapedia.GSLT.LanguageDef.StructuralCategory
public import Mettapedia.GSLT.LanguageDef.CanonicalWire
import all Mettapedia.GSLT.LanguageDef.CanonicalWire
import all Mathlib.Data.List.Nodup
import all Init.Data.List.Pairwise
import all Init.Data.List.Find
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
/-!
# Authored evidence-bearing definitional CNF generation

This LanguageDef.Source converts a definitionally named Skolem FOF matrix to clauses.
It traverses the definition and introduced-predicate ledgers in lockstep, so
the arity and identity used to construct each defined atom come from the
evidence already retained by naming.  A mismatch leaves the request
unreduced.

Every definition contributes exactly three clauses for its full predicate
equivalence.  The base case contributes the unit clause asserting the named
root.  The traversal is linear in the number of definitions and clauses.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.TptpFofDefinitionalCnfGenerationLanguageDef

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep

def a (label : String) (arguments : List Pattern := []) : Pattern :=
  .apply label arguments

def v (name : String) : Pattern := .fvar name

def typed (entries : List (String × String)) : List (String × TypeExpr) :=
  BaseSortDeclarations.context entries

def ctor (label category : String) (parameters : List (String × String)) :
    GrammarRule := {
  label
  category
  params := parameters.map fun parameter =>
    .simple parameter.1 (.base parameter.2)
  syntaxPattern := [.terminal label]
  evalPolicy? := none
}

def mkRule (name : String) (context : List (String × String))
    (premises : List Premise) (left right : Pattern) : RewriteRule :=
  BaseSortDeclarations.rule name (typed context) premises left right

def congruence (source target : Pattern) : Premise :=
  .congruence source target

def indexZero : Pattern := a "tptp-fof-resolved:index-zero"
def indexSucc (index : Pattern) : Pattern :=
  a "tptp-fof-resolved:index-succ" [index]

declare_base_sort_operators operationTerms (a, ctor) [
  variablesRequest "tptp-fof-cnf-gen:variables-request" "TptpFofCnfGeneration:VariablesResult"
    [(remaining : "TptpResolvedFof:Index"), (next : "TptpResolvedFof:Index")],
  variablesResult "tptp-fof-cnf-gen:variables-result" "TptpFofCnfGeneration:VariablesResult"
    [(remaining : "TptpResolvedFof:Index"), (next : "TptpResolvedFof:Index"), (arguments : "TptpFofSkolem:Terms")],
  negateRequest "tptp-fof-cnf-gen:negate-request" "TptpFofCnfGeneration:NegateResult"
    [(source : "TptpFofNamed:Reference")],
  negateResult "tptp-fof-cnf-gen:negate-result" "TptpFofCnfGeneration:NegateResult"
    [(source : "TptpFofNamed:Reference"), (target : "TptpFofNamed:Reference")],
  clausesRequest "tptp-fof-cnf-gen:clauses-request" "TptpFofCnfGeneration:ClausesResult"
    [(root : "TptpFofNamed:Reference"), (definitions : "TptpFofNamed:Definitions"), (introduced : "TptpFofNamed:IntroducedList")],
  clausesResult "tptp-fof-cnf-gen:clauses-result" "TptpFofCnfGeneration:ClausesResult"
    [(root : "TptpFofNamed:Reference"), (definitions : "TptpFofNamed:Definitions"), (introduced : "TptpFofNamed:IntroducedList"), (clauses : "TptpFofCnf:Clauses")],
  generateRequest "tptp-fof-cnf-gen:generate-request" "TptpFofCnfGeneration:GenerateResult"
    [(named : "TptpFofNamed:Output")],
  generateResult "tptp-fof-cnf-gen:generate-result" "TptpFofCnfGeneration:GenerateResult"
    [(named : "TptpFofNamed:Output"), (target : "TptpFofCnf:Output")]
]
def variablesRewrites : List RewriteRule := [
  mkRule "tptp-fof-cnf-gen:variables-zero"
    [("next", "TptpResolvedFof:Index")] []
    (variablesRequest indexZero (v "next"))
    (variablesResult indexZero (v "next")
      TptpFofSkolemLanguageDef.termsNil),
  mkRule "tptp-fof-cnf-gen:variables-succ"
    [("remaining", "TptpResolvedFof:Index"),
     ("next", "TptpResolvedFof:Index"),
     ("tail", "TptpFofSkolem:Terms")]
    [congruence
      (variablesRequest (v "remaining") (indexSucc (v "next")))
      (variablesResult (v "remaining") (indexSucc (v "next"))
        (v "tail"))]
    (variablesRequest (indexSucc (v "remaining")) (v "next"))
    (variablesResult (indexSucc (v "remaining")) (v "next")
      (TptpFofSkolemLanguageDef.termsCons
        (TptpFofSkolemLanguageDef.termVariable (v "next")) (v "tail")))
]

def negateRule (name : String) (source target : Pattern) : RewriteRule :=
  mkRule name [] [] (negateRequest source) (negateResult source target)

def negateRewrites : List RewriteRule := [
  negateRule "tptp-fof-cnf-gen:negate-verum"
    TptpFofDefinitionalCnfLanguageDef.refVerum
    TptpFofDefinitionalCnfLanguageDef.refFalsum,
  negateRule "tptp-fof-cnf-gen:negate-falsum"
    TptpFofDefinitionalCnfLanguageDef.refFalsum
    TptpFofDefinitionalCnfLanguageDef.refVerum,
  mkRule "tptp-fof-cnf-gen:negate-original-positive"
    [("relation", "TptpFofSymbol:PredicateHead"),
     ("arguments", "TptpFofSkolem:Terms")] []
    (negateRequest
      (TptpFofDefinitionalCnfLanguageDef.refOriginalPositive
        (v "relation") (v "arguments")))
    (negateResult
      (TptpFofDefinitionalCnfLanguageDef.refOriginalPositive
        (v "relation") (v "arguments"))
      (TptpFofDefinitionalCnfLanguageDef.refOriginalNegative
        (v "relation") (v "arguments"))),
  mkRule "tptp-fof-cnf-gen:negate-original-negative"
    [("relation", "TptpFofSymbol:PredicateHead"),
     ("arguments", "TptpFofSkolem:Terms")] []
    (negateRequest
      (TptpFofDefinitionalCnfLanguageDef.refOriginalNegative
        (v "relation") (v "arguments")))
    (negateResult
      (TptpFofDefinitionalCnfLanguageDef.refOriginalNegative
        (v "relation") (v "arguments"))
      (TptpFofDefinitionalCnfLanguageDef.refOriginalPositive
        (v "relation") (v "arguments"))),
  mkRule "tptp-fof-cnf-gen:negate-equal"
    [("left", "TptpFofSkolem:Term"),
     ("right", "TptpFofSkolem:Term")] []
    (negateRequest
      (TptpFofDefinitionalCnfLanguageDef.refEqual
        (v "left") (v "right")))
    (negateResult
      (TptpFofDefinitionalCnfLanguageDef.refEqual
        (v "left") (v "right"))
      (TptpFofDefinitionalCnfLanguageDef.refNotEqual
        (v "left") (v "right"))),
  mkRule "tptp-fof-cnf-gen:negate-not-equal"
    [("left", "TptpFofSkolem:Term"),
     ("right", "TptpFofSkolem:Term")] []
    (negateRequest
      (TptpFofDefinitionalCnfLanguageDef.refNotEqual
        (v "left") (v "right")))
    (negateResult
      (TptpFofDefinitionalCnfLanguageDef.refNotEqual
        (v "left") (v "right"))
      (TptpFofDefinitionalCnfLanguageDef.refEqual
        (v "left") (v "right"))),
  mkRule "tptp-fof-cnf-gen:negate-defined-positive"
    [("id", "TptpResolvedFof:Index"),
     ("arguments", "TptpFofSkolem:Terms")] []
    (negateRequest
      (TptpFofDefinitionalCnfLanguageDef.refDefinedPositive
        (v "id") (v "arguments")))
    (negateResult
      (TptpFofDefinitionalCnfLanguageDef.refDefinedPositive
        (v "id") (v "arguments"))
      (TptpFofDefinitionalCnfLanguageDef.refDefinedNegative
        (v "id") (v "arguments"))),
  mkRule "tptp-fof-cnf-gen:negate-defined-negative"
    [("id", "TptpResolvedFof:Index"),
     ("arguments", "TptpFofSkolem:Terms")] []
    (negateRequest
      (TptpFofDefinitionalCnfLanguageDef.refDefinedNegative
        (v "id") (v "arguments")))
    (negateResult
      (TptpFofDefinitionalCnfLanguageDef.refDefinedNegative
        (v "id") (v "arguments"))
      (TptpFofDefinitionalCnfLanguageDef.refDefinedPositive
        (v "id") (v "arguments")))
]

def unitClause (reference : Pattern) : Pattern :=
  TptpFofDefinitionalCnfLanguageDef.clauseCons reference
    TptpFofDefinitionalCnfLanguageDef.clauseNil

def binaryClause (first second : Pattern) : Pattern :=
  TptpFofDefinitionalCnfLanguageDef.clauseCons first
    (TptpFofDefinitionalCnfLanguageDef.clauseCons second
      TptpFofDefinitionalCnfLanguageDef.clauseNil)

def ternaryClause (first second third : Pattern) : Pattern :=
  TptpFofDefinitionalCnfLanguageDef.clauseCons first
    (TptpFofDefinitionalCnfLanguageDef.clauseCons second
      (TptpFofDefinitionalCnfLanguageDef.clauseCons third
        TptpFofDefinitionalCnfLanguageDef.clauseNil))

def prependThree (first second third tail : Pattern) : Pattern :=
  TptpFofDefinitionalCnfLanguageDef.clausesCons first
    (TptpFofDefinitionalCnfLanguageDef.clausesCons second
      (TptpFofDefinitionalCnfLanguageDef.clausesCons third tail))

def definitionRule (name : String) (isAnd : Bool) : RewriteRule :=
  let source := if isAnd then
      TptpFofDefinitionalCnfLanguageDef.definitionAnd
        (v "id") (v "source") (v "left") (v "right")
    else TptpFofDefinitionalCnfLanguageDef.definitionOr
        (v "id") (v "source") (v "left") (v "right")
  let head := TptpFofDefinitionalCnfLanguageDef.refDefinedPositive
    (v "id") (v "arguments")
  let negativeHead := TptpFofDefinitionalCnfLanguageDef.refDefinedNegative
    (v "id") (v "arguments")
  let first := if isAnd then binaryClause negativeHead (v "left")
    else ternaryClause negativeHead (v "left") (v "right")
  let second := if isAnd then binaryClause negativeHead (v "right")
    else binaryClause head (v "leftNegative")
  let third := if isAnd then
      ternaryClause head (v "leftNegative") (v "rightNegative")
    else binaryClause head (v "rightNegative")
  mkRule name
    [("root", "TptpFofNamed:Reference"),
     ("id", "TptpResolvedFof:Index"),
     ("source", "TptpFofSkolem:Formula"),
     ("left", "TptpFofNamed:Reference"),
     ("right", "TptpFofNamed:Reference"),
     ("tail", "TptpFofNamed:Definitions"),
     ("arity", "TptpResolvedFof:Index"),
     ("introducedTail", "TptpFofNamed:IntroducedList"),
     ("arguments", "TptpFofSkolem:Terms"),
     ("leftNegative", "TptpFofNamed:Reference"),
     ("rightNegative", "TptpFofNamed:Reference"),
     ("rest", "TptpFofCnf:Clauses")]
    [congruence
      (variablesRequest (v "arity") indexZero)
      (variablesResult (v "arity") indexZero (v "arguments")),
     congruence (negateRequest (v "left"))
      (negateResult (v "left") (v "leftNegative")),
     congruence (negateRequest (v "right"))
      (negateResult (v "right") (v "rightNegative")),
     congruence
      (clausesRequest (v "root") (v "tail") (v "introducedTail"))
      (clausesResult (v "root") (v "tail") (v "introducedTail")
        (v "rest"))]
    (clausesRequest (v "root")
      (TptpFofDefinitionalCnfLanguageDef.definitionsCons source (v "tail"))
      (TptpFofDefinitionalCnfLanguageDef.introducedCons
        (TptpFofDefinitionalCnfLanguageDef.introducedPredicate
          (v "id") (v "arity"))
        (v "introducedTail")))
    (clausesResult (v "root")
      (TptpFofDefinitionalCnfLanguageDef.definitionsCons source (v "tail"))
      (TptpFofDefinitionalCnfLanguageDef.introducedCons
        (TptpFofDefinitionalCnfLanguageDef.introducedPredicate
          (v "id") (v "arity"))
        (v "introducedTail"))
      (prependThree first second third (v "rest")))

@[simp] theorem definitionRule_left (name : String) (isAnd : Bool) :
    (definitionRule name isAnd).left =
      clausesRequest (v "root")
        (TptpFofDefinitionalCnfLanguageDef.definitionsCons
          (if isAnd then
            TptpFofDefinitionalCnfLanguageDef.definitionAnd
              (v "id") (v "source") (v "left") (v "right")
          else
            TptpFofDefinitionalCnfLanguageDef.definitionOr
              (v "id") (v "source") (v "left") (v "right"))
          (v "tail"))
        (TptpFofDefinitionalCnfLanguageDef.introducedCons
          (TptpFofDefinitionalCnfLanguageDef.introducedPredicate
            (v "id") (v "arity"))
          (v "introducedTail")) := by
  rfl

def clausesRewrites : List RewriteRule := [
  mkRule "tptp-fof-cnf-gen:clauses-nil"
    [("root", "TptpFofNamed:Reference")] []
    (clausesRequest (v "root")
      TptpFofDefinitionalCnfLanguageDef.definitionsNil
      TptpFofDefinitionalCnfLanguageDef.introducedNil)
    (clausesResult (v "root")
      TptpFofDefinitionalCnfLanguageDef.definitionsNil
      TptpFofDefinitionalCnfLanguageDef.introducedNil
      (TptpFofDefinitionalCnfLanguageDef.clausesCons
        (unitClause (v "root"))
        TptpFofDefinitionalCnfLanguageDef.clausesNil)),
  definitionRule "tptp-fof-cnf-gen:clauses-and" true,
  definitionRule "tptp-fof-cnf-gen:clauses-or" false
]

def generateRewrites : List RewriteRule := [
  mkRule "tptp-fof-cnf-gen:generate"
    [("root", "TptpFofNamed:Reference"),
     ("next", "TptpResolvedFof:Index"),
     ("definitions", "TptpFofNamed:Definitions"),
     ("introduced", "TptpFofNamed:IntroducedList"),
     ("clauses", "TptpFofCnf:Clauses")]
    [congruence
      (clausesRequest (v "root") (v "definitions") (v "introduced"))
      (clausesResult (v "root") (v "definitions") (v "introduced")
        (v "clauses"))]
    (generateRequest
      (TptpFofDefinitionalCnfLanguageDef.namedOutput
        (v "root") (v "next") (v "definitions") (v "introduced")))
    (generateResult
      (TptpFofDefinitionalCnfLanguageDef.namedOutput
        (v "root") (v "next") (v "definitions") (v "introduced"))
      (TptpFofDefinitionalCnfLanguageDef.cnfOutput
        (TptpFofDefinitionalCnfLanguageDef.namedOutput
          (v "root") (v "next") (v "definitions") (v "introduced"))
        (v "clauses")))
]

def rewrites : List RewriteRule :=
  variablesRewrites ++ negateRewrites ++ clausesRewrites ++ generateRewrites

theorem rewrite_count : rewrites.length = 14 := by decide

def language : LanguageDef.Source := {
  name := "TptpFofDefinitionalCnfGeneration"
  types := TptpFofDefinitionalCnfLanguageDef.language.types ++ [
    ("TptpFofCnfGeneration:VariablesResult" : TypeDecl),
    ("TptpFofCnfGeneration:NegateResult" : TypeDecl),
    ("TptpFofCnfGeneration:ClausesResult" : TypeDecl),
    ("TptpFofCnfGeneration:GenerateResult" : TypeDecl)]
  terms := TptpFofDefinitionalCnfLanguageDef.language.terms ++ operationTerms
  equations := []
  rewrites
}

@[simp] theorem language_rewrites : language.rewrites = rewrites := rfl

private def constructorLabelNamespaced (label : String) : Bool :=
  label.startsWith "tptp-fof-"

private theorem constructorLabels_namespaced :
    (RewriteValidationCertificate.constructorLabels language).all
      constructorLabelNamespaced = true := by
  decide +kernel

private theorem plainName_not_constructor (name : String)
    (plain : constructorLabelNamespaced name = false) :
    name ∉ RewriteValidationCertificate.constructorLabels language := by
  intro membership
  have namespaced := (List.all_eq_true.mp constructorLabels_namespaced)
    name membership
  simp [plain] at namespaced

private def requiredTypes : List String := [
  "TptpFofSymbol:PredicateHead",
  "String", "TptpResolvedFof:Index", "TptpFofSkolem:Term",
  "TptpFofSkolem:Terms", "TptpFofSkolem:Formula",
  "TptpFofNamed:Reference", "TptpFofNamed:Definition",
  "TptpFofNamed:Definitions", "TptpFofNamed:IntroducedPredicate",
  "TptpFofNamed:IntroducedList", "TptpFofNamed:Output",
  "TptpFofCnf:Clause", "TptpFofCnf:Clauses", "TptpFofCnf:Output"]

private theorem requiredTypes_declared :
    requiredTypes.all (fun name => decide (name ∈ language.typeNames)) = true := by
  decide +kernel

@[simp] private theorem requiredType_declared (name : String)
    (membership : name ∈ requiredTypes) : name ∈ language.typeNames :=
  decide_eq_true_eq.mp
    (List.all_eq_true.mp requiredTypes_declared name membership)

private def requiredSignatures : List (String × Nat) := [
  ("tptp-fof-resolved:index-zero", 0),
  ("tptp-fof-resolved:index-succ", 1),
  ("tptp-fof-skolem:term-variable", 1),
  ("tptp-fof-skolem:terms-nil", 0),
  ("tptp-fof-skolem:terms-cons", 2),
  ("tptp-fof-named:ref-verum", 0),
  ("tptp-fof-named:ref-falsum", 0),
  ("tptp-fof-named:ref-original-positive", 2),
  ("tptp-fof-named:ref-original-negative", 2),
  ("tptp-fof-named:ref-equal", 2),
  ("tptp-fof-named:ref-not-equal", 2),
  ("tptp-fof-named:ref-defined-positive", 2),
  ("tptp-fof-named:ref-defined-negative", 2),
  ("tptp-fof-named:definition-and", 4),
  ("tptp-fof-named:definition-or", 4),
  ("tptp-fof-named:definitions-nil", 0),
  ("tptp-fof-named:definitions-cons", 2),
  ("tptp-fof-named:introduced-predicate", 2),
  ("tptp-fof-named:introduced-nil", 0),
  ("tptp-fof-named:introduced-cons", 2),
  ("tptp-fof-named:output", 4),
  ("tptp-fof-cnf:clause-nil", 0),
  ("tptp-fof-cnf:clause-cons", 2),
  ("tptp-fof-cnf:clauses-nil", 0),
  ("tptp-fof-cnf:clauses-cons", 2),
  ("tptp-fof-cnf:output", 2),
  ("tptp-fof-cnf-gen:variables-request", 2),
  ("tptp-fof-cnf-gen:variables-result", 3),
  ("tptp-fof-cnf-gen:negate-request", 1),
  ("tptp-fof-cnf-gen:negate-result", 2),
  ("tptp-fof-cnf-gen:clauses-request", 3),
  ("tptp-fof-cnf-gen:clauses-result", 4),
  ("tptp-fof-cnf-gen:generate-request", 1),
  ("tptp-fof-cnf-gen:generate-result", 2)]

private theorem requiredSignatures_declared :
    requiredSignatures.all (fun signature => decide
      (signature ∈ RewriteValidationCertificate.constructorSignatures
        language)) = true := by
  decide +kernel

@[simp] private theorem requiredSignature_declared
    (signature : String × Nat) (membership : signature ∈ requiredSignatures) :
    signature ∈ RewriteValidationCertificate.constructorSignatures language :=
  decide_eq_true_eq.mp
    (List.all_eq_true.mp requiredSignatures_declared signature membership)

private def vocabulary :
    Mettapedia.GSLT.LanguageDef.RewriteValidationCertificate.Vocabulary :=
  ⟨requiredTypes, requiredSignatures, fun name =>
    !List.isPrefixOf "tptp-fof-".toList name.toList⟩

private theorem variablesRewrites_checked :
    variablesRewrites.all vocabulary.check = true := by decide +kernel

private theorem negateRewrites_checked :
    negateRewrites.all vocabulary.check = true := by decide +kernel

private theorem clausesRewrites_checked :
    clausesRewrites.all vocabulary.check = true := by decide +kernel

private theorem generateRewrites_checked :
    generateRewrites.all vocabulary.check = true := by decide +kernel

private theorem rewrites_checked : rewrites.all vocabulary.check = true := by
  simp only [rewrites, List.all_append, Bool.and_true, variablesRewrites_checked,
    negateRewrites_checked,
    clausesRewrites_checked,
    generateRewrites_checked]

private theorem certificate_of_membership (rewrite : RewriteRule) (member : rewrite ∈ rewrites) :
    RewriteValidationCertificate.Certificate language rewrite := by
  apply vocabulary.certificate_of_check requiredType_declared requiredSignature_declared
  · intro name allowed
    apply plainName_not_constructor name
    apply String.startsWith_string_eq_false_iff.mpr
    have flag : List.isPrefixOf "tptp-fof-".toList name.toList = false := by
      simpa [vocabulary] using allowed
    intro isPrefix
    have accepted : List.isPrefixOf "tptp-fof-".toList name.toList = true :=
      List.isPrefixOf_iff_prefix.mpr isPrefix
    rw [flag] at accepted
    cases accepted
  · exact List.all_eq_true.mp rewrites_checked rewrite member

private theorem constructorLabels_nodup :
    (language.terms.map (fun term => term.label)).Nodup := by
  decide +kernel

theorem language_validate : language.validate = [] := by
  apply LanguageDef.Source.validate_eq_nil_of_concreteSyntaxAndRewrites
  case hrewriteValid =>
    intro rewrite membership
    exact RewriteValidationCertificate.validateRewrite_eq_nil
      constructorLabels_nodup (certificate_of_membership rewrite membership)
  all_goals decide +kernel

def validated : ValidatedLanguageDef := ⟨language, language_validate⟩

def sourceInclusion :
    StructuralMorphism TptpFofDefinitionalCnfLanguageDef.validated validated :=
  StructuralMorphism.ofDeclarationInclusion {
    types := fun _ member => List.mem_append_left _ member
    terms := fun _ member => List.mem_append_left _ member
    equations := by
      change TptpFofDefinitionalCnfLanguageDef.language.equations ⊆ _
      exact TptpFofDefinitionalCnfLanguageDef.no_equations ▸ List.nil_subset _
    rewrites := by
      change TptpFofDefinitionalCnfLanguageDef.language.rewrites ⊆ _
      exact TptpFofDefinitionalCnfLanguageDef.no_rewrites ▸ List.nil_subset _ }

theorem language_supported : CanonicalWire.languageSupported language := by
  decide +kernel

theorem wire_isSome :
    (CanonicalWire.renderLanguage? language).isSome := by
  rw [CanonicalWire.renderLanguage?_isSome_eq_supported]
  exact language_supported

def wire : String := (CanonicalWire.renderLanguage? language).getD ""

def writeWire (path : System.FilePath) : IO Unit := IO.FS.writeFile path wire

#print axioms language_validate
#print axioms sourceInclusion
#print axioms language_supported
#print axioms wire_isSome

end Mettapedia.GSLT.LanguageDef.TptpFofDefinitionalCnfGenerationLanguageDef
