module

public import Mettapedia.GSLT.LanguageDef.RewriteValidationVocabulary
import all Mettapedia.GSLT.LanguageDef.RewriteValidationVocabulary
public import Mettapedia.GSLT.LanguageDef.BaseSortDeclarations
import all Mettapedia.GSLT.LanguageDef.BaseSortDeclarations
public import Mettapedia.GSLT.LanguageDef.BaseSortOperatorRows
import all Mettapedia.GSLT.LanguageDef.BaseSortOperatorRows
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
# Authored linear definitional naming transformation

This LanguageDef.Source removes only a leading universal prefix and names the
remaining quantifier-free Skolem matrix.  The traversal accumulates definition
and fresh-predicate rows in reverse postorder, then reverses each ledger once.
Thus every source node is visited once and no subtree list is repeatedly
appended.

There is deliberately no rule for an existential or for a universal below a
Boolean connective.  Such inputs remain unreduced.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.TptpFofDefinitionalNamingLanguageDef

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
  variablesRequest "tptp-fof-name:variables-request" "TptpFofName:VariablesResult"
    [(remaining : "TptpResolvedFof:Index"), (next : "TptpResolvedFof:Index")],
  variablesResult "tptp-fof-name:variables-result" "TptpFofName:VariablesResult"
    [(remaining : "TptpResolvedFof:Index"), (next : "TptpResolvedFof:Index"),
     (arguments : "TptpFofSkolem:Terms")],
  nameRequest "tptp-fof-name:name-request" "TptpFofName:NameResult"
    [(depth : "TptpResolvedFof:Index"), (frontier : "TptpResolvedFof:Index"),
     (source : "TptpFofSkolem:Formula"), (definitions : "TptpFofNamed:Definitions"),
     (introduced : "TptpFofNamed:IntroducedList")],
  nameResult "tptp-fof-name:name-result" "TptpFofName:NameResult"
    [(depth : "TptpResolvedFof:Index"), (frontier : "TptpResolvedFof:Index"),
     (source : "TptpFofSkolem:Formula"), (root : "TptpFofNamed:Reference"),
     (next : "TptpResolvedFof:Index"), (definitions : "TptpFofNamed:Definitions"),
     (introduced : "TptpFofNamed:IntroducedList")],
  reverseDefinitionsRequest "tptp-fof-name:reverse-definitions-request" "TptpFofName:ReverseDefinitionsResult"
    [(source : "TptpFofNamed:Definitions"), (accumulator : "TptpFofNamed:Definitions")],
  reverseDefinitionsResult "tptp-fof-name:reverse-definitions-result" "TptpFofName:ReverseDefinitionsResult"
    [(source : "TptpFofNamed:Definitions"), (accumulator : "TptpFofNamed:Definitions"),
     (target : "TptpFofNamed:Definitions")],
  reverseIntroducedRequest "tptp-fof-name:reverse-introduced-request" "TptpFofName:ReverseIntroducedResult"
    [(source : "TptpFofNamed:IntroducedList"), (accumulator : "TptpFofNamed:IntroducedList")],
  reverseIntroducedResult "tptp-fof-name:reverse-introduced-result" "TptpFofName:ReverseIntroducedResult"
    [(source : "TptpFofNamed:IntroducedList"), (accumulator : "TptpFofNamed:IntroducedList"),
     (target : "TptpFofNamed:IntroducedList")],
  openRequest "tptp-fof-name:open-request" "TptpFofName:OpenResult"
    [(depth : "TptpResolvedFof:Index"), (frontier : "TptpResolvedFof:Index"),
     (source : "TptpFofSkolem:Formula")],
  openResult "tptp-fof-name:open-result" "TptpFofName:OpenResult"
    [(depth : "TptpResolvedFof:Index"), (frontier : "TptpResolvedFof:Index"),
     (source : "TptpFofSkolem:Formula"), (target : "TptpFofNamed:Output")]
]

def variablesRewrites : List RewriteRule := [
  mkRule "tptp-fof-name:variables-zero"
    [("next", "TptpResolvedFof:Index")] []
    (variablesRequest indexZero (v "next"))
    (variablesResult indexZero (v "next")
      TptpFofSkolemLanguageDef.termsNil),
  mkRule "tptp-fof-name:variables-succ"
    [("remaining", "TptpResolvedFof:Index"),
     ("next", "TptpResolvedFof:Index"),
     ("tail", "TptpFofSkolem:Terms")]
    [congruence
      (variablesRequest (v "remaining")
        (indexSucc (v "next")))
      (variablesResult (v "remaining")
        (indexSucc (v "next")) (v "tail"))]
    (variablesRequest
      (indexSucc (v "remaining")) (v "next"))
    (variablesResult
      (indexSucc (v "remaining")) (v "next")
      (TptpFofSkolemLanguageDef.termsCons
        (TptpFofSkolemLanguageDef.termVariable (v "next")) (v "tail")))
]

def leafNameRule (ruleName : String)
    (extraContext : List (String × String))
    (source root : Pattern) : RewriteRule :=
  mkRule ruleName
    ([ ("depth", "TptpResolvedFof:Index"),
       ("frontier", "TptpResolvedFof:Index"),
       ("definitions", "TptpFofNamed:Definitions"),
       ("introduced", "TptpFofNamed:IntroducedList") ] ++ extraContext) []
    (nameRequest (v "depth") (v "frontier") source
      (v "definitions") (v "introduced"))
    (nameResult (v "depth") (v "frontier") source root (v "frontier")
      (v "definitions") (v "introduced"))

def leafNameRewrites : List RewriteRule := [
  leafNameRule "tptp-fof-name:verum" []
    TptpFofSkolemLanguageDef.verum
    TptpFofDefinitionalCnfLanguageDef.refVerum,
  leafNameRule "tptp-fof-name:falsum" []
    TptpFofSkolemLanguageDef.falsum
    TptpFofDefinitionalCnfLanguageDef.refFalsum,
  leafNameRule "tptp-fof-name:positive"
    [("relation", "TptpFofSymbol:PredicateHead"),
     ("arguments", "TptpFofSkolem:Terms")]
    (TptpFofSkolemLanguageDef.positive (v "relation") (v "arguments"))
    (TptpFofDefinitionalCnfLanguageDef.refOriginalPositive
      (v "relation") (v "arguments")),
  leafNameRule "tptp-fof-name:negative"
    [("relation", "TptpFofSymbol:PredicateHead"),
     ("arguments", "TptpFofSkolem:Terms")]
    (TptpFofSkolemLanguageDef.negative (v "relation") (v "arguments"))
    (TptpFofDefinitionalCnfLanguageDef.refOriginalNegative
      (v "relation") (v "arguments")),
  leafNameRule "tptp-fof-name:equal"
    [("left", "TptpFofSkolem:Term"), ("right", "TptpFofSkolem:Term")]
    (TptpFofSkolemLanguageDef.equal (v "left") (v "right"))
    (TptpFofDefinitionalCnfLanguageDef.refEqual (v "left") (v "right")),
  leafNameRule "tptp-fof-name:not-equal"
    [("left", "TptpFofSkolem:Term"), ("right", "TptpFofSkolem:Term")]
    (TptpFofSkolemLanguageDef.notEqual (v "left") (v "right"))
    (TptpFofDefinitionalCnfLanguageDef.refNotEqual (v "left") (v "right"))
]

def connectiveNameRule (ruleName : String) (isAnd : Bool) : RewriteRule :=
  let source := if isAnd then
      TptpFofSkolemLanguageDef.and (v "left") (v "right")
    else TptpFofSkolemLanguageDef.or (v "left") (v "right")
  let definition := if isAnd then
      TptpFofDefinitionalCnfLanguageDef.definitionAnd (v "rightNext")
        source (v "leftRoot") (v "rightRoot")
    else TptpFofDefinitionalCnfLanguageDef.definitionOr (v "rightNext")
        source (v "leftRoot") (v "rightRoot")
  mkRule ruleName
    [("depth", "TptpResolvedFof:Index"),
     ("frontier", "TptpResolvedFof:Index"),
     ("left", "TptpFofSkolem:Formula"),
     ("right", "TptpFofSkolem:Formula"),
     ("definitions", "TptpFofNamed:Definitions"),
     ("introduced", "TptpFofNamed:IntroducedList"),
     ("leftRoot", "TptpFofNamed:Reference"),
     ("leftNext", "TptpResolvedFof:Index"),
     ("leftDefinitions", "TptpFofNamed:Definitions"),
     ("leftIntroduced", "TptpFofNamed:IntroducedList"),
     ("rightRoot", "TptpFofNamed:Reference"),
     ("rightNext", "TptpResolvedFof:Index"),
     ("rightDefinitions", "TptpFofNamed:Definitions"),
     ("rightIntroduced", "TptpFofNamed:IntroducedList"),
     ("arguments", "TptpFofSkolem:Terms")]
    [congruence
      (nameRequest (v "depth") (v "frontier") (v "left")
        (v "definitions") (v "introduced"))
      (nameResult (v "depth") (v "frontier") (v "left")
        (v "leftRoot") (v "leftNext") (v "leftDefinitions")
        (v "leftIntroduced")),
     congruence
      (nameRequest (v "depth") (v "leftNext") (v "right")
        (v "leftDefinitions") (v "leftIntroduced"))
      (nameResult (v "depth") (v "leftNext") (v "right")
        (v "rightRoot") (v "rightNext") (v "rightDefinitions")
        (v "rightIntroduced")),
     congruence
      (variablesRequest (v "depth") indexZero)
      (variablesResult (v "depth") indexZero
        (v "arguments"))]
    (nameRequest (v "depth") (v "frontier") source
      (v "definitions") (v "introduced"))
    (nameResult (v "depth") (v "frontier") source
      (TptpFofDefinitionalCnfLanguageDef.refDefinedPositive
        (v "rightNext") (v "arguments"))
      (indexSucc (v "rightNext"))
      (TptpFofDefinitionalCnfLanguageDef.definitionsCons definition
        (v "rightDefinitions"))
      (TptpFofDefinitionalCnfLanguageDef.introducedCons
        (TptpFofDefinitionalCnfLanguageDef.introducedPredicate
          (v "rightNext") (v "depth"))
        (v "rightIntroduced")))

def connectiveNameRewrites : List RewriteRule := [
  connectiveNameRule "tptp-fof-name:and" true,
  connectiveNameRule "tptp-fof-name:or" false
]

def reverseRewrites : List RewriteRule := [
  mkRule "tptp-fof-name:reverse-definitions-nil"
    [("accumulator", "TptpFofNamed:Definitions")] []
    (reverseDefinitionsRequest
      TptpFofDefinitionalCnfLanguageDef.definitionsNil (v "accumulator"))
    (reverseDefinitionsResult
      TptpFofDefinitionalCnfLanguageDef.definitionsNil (v "accumulator")
      (v "accumulator")),
  mkRule "tptp-fof-name:reverse-definitions-cons"
    [("head", "TptpFofNamed:Definition"),
     ("tail", "TptpFofNamed:Definitions"),
     ("accumulator", "TptpFofNamed:Definitions"),
     ("target", "TptpFofNamed:Definitions")]
    [congruence
      (reverseDefinitionsRequest (v "tail")
        (TptpFofDefinitionalCnfLanguageDef.definitionsCons
          (v "head") (v "accumulator")))
      (reverseDefinitionsResult (v "tail")
        (TptpFofDefinitionalCnfLanguageDef.definitionsCons
          (v "head") (v "accumulator")) (v "target"))]
    (reverseDefinitionsRequest
      (TptpFofDefinitionalCnfLanguageDef.definitionsCons
        (v "head") (v "tail")) (v "accumulator"))
    (reverseDefinitionsResult
      (TptpFofDefinitionalCnfLanguageDef.definitionsCons
        (v "head") (v "tail")) (v "accumulator") (v "target")),
  mkRule "tptp-fof-name:reverse-introduced-nil"
    [("accumulator", "TptpFofNamed:IntroducedList")] []
    (reverseIntroducedRequest
      TptpFofDefinitionalCnfLanguageDef.introducedNil (v "accumulator"))
    (reverseIntroducedResult
      TptpFofDefinitionalCnfLanguageDef.introducedNil (v "accumulator")
      (v "accumulator")),
  mkRule "tptp-fof-name:reverse-introduced-cons"
    [("head", "TptpFofNamed:IntroducedPredicate"),
     ("tail", "TptpFofNamed:IntroducedList"),
     ("accumulator", "TptpFofNamed:IntroducedList"),
     ("target", "TptpFofNamed:IntroducedList")]
    [congruence
      (reverseIntroducedRequest (v "tail")
        (TptpFofDefinitionalCnfLanguageDef.introducedCons
          (v "head") (v "accumulator")))
      (reverseIntroducedResult (v "tail")
        (TptpFofDefinitionalCnfLanguageDef.introducedCons
          (v "head") (v "accumulator")) (v "target"))]
    (reverseIntroducedRequest
      (TptpFofDefinitionalCnfLanguageDef.introducedCons
        (v "head") (v "tail")) (v "accumulator"))
    (reverseIntroducedResult
      (TptpFofDefinitionalCnfLanguageDef.introducedCons
        (v "head") (v "tail")) (v "accumulator") (v "target"))
]

def openMatrixRule (ruleName : String)
    (extraContext : List (String × String)) (source : Pattern) : RewriteRule :=
  mkRule ruleName
    ([ ("depth", "TptpResolvedFof:Index"),
       ("frontier", "TptpResolvedFof:Index") ] ++ extraContext ++ [
       ("root", "TptpFofNamed:Reference"),
       ("next", "TptpResolvedFof:Index"),
       ("reverseDefinitions", "TptpFofNamed:Definitions"),
       ("reverseIntroduced", "TptpFofNamed:IntroducedList"),
       ("definitions", "TptpFofNamed:Definitions"),
       ("introduced", "TptpFofNamed:IntroducedList") ])
    [congruence
      (nameRequest (v "depth") (v "frontier") source
        TptpFofDefinitionalCnfLanguageDef.definitionsNil
        TptpFofDefinitionalCnfLanguageDef.introducedNil)
      (nameResult (v "depth") (v "frontier") source (v "root")
        (v "next") (v "reverseDefinitions") (v "reverseIntroduced")),
     congruence
      (reverseDefinitionsRequest (v "reverseDefinitions")
        TptpFofDefinitionalCnfLanguageDef.definitionsNil)
      (reverseDefinitionsResult (v "reverseDefinitions")
        TptpFofDefinitionalCnfLanguageDef.definitionsNil (v "definitions")),
     congruence
      (reverseIntroducedRequest (v "reverseIntroduced")
        TptpFofDefinitionalCnfLanguageDef.introducedNil)
      (reverseIntroducedResult (v "reverseIntroduced")
        TptpFofDefinitionalCnfLanguageDef.introducedNil (v "introduced"))]
    (openRequest (v "depth") (v "frontier") source)
    (openResult (v "depth") (v "frontier") source
      (TptpFofDefinitionalCnfLanguageDef.namedOutput
        (v "root") (v "next") (v "definitions") (v "introduced")))

def openRewrites : List RewriteRule := [
  mkRule "tptp-fof-name:open-all"
    [("depth", "TptpResolvedFof:Index"),
     ("frontier", "TptpResolvedFof:Index"),
     ("body", "TptpFofSkolem:Formula"),
     ("target", "TptpFofNamed:Output")]
    [congruence
      (openRequest (indexSucc (v "depth"))
        (v "frontier") (v "body"))
      (openResult (indexSucc (v "depth"))
        (v "frontier") (v "body") (v "target"))]
    (openRequest (v "depth") (v "frontier")
      (TptpFofSkolemLanguageDef.all (v "body")))
    (openResult (v "depth") (v "frontier")
      (TptpFofSkolemLanguageDef.all (v "body")) (v "target")),
  openMatrixRule "tptp-fof-name:open-verum" []
    TptpFofSkolemLanguageDef.verum,
  openMatrixRule "tptp-fof-name:open-falsum" []
    TptpFofSkolemLanguageDef.falsum,
  openMatrixRule "tptp-fof-name:open-positive"
    [("relation", "TptpFofSymbol:PredicateHead"),
     ("arguments", "TptpFofSkolem:Terms")]
    (TptpFofSkolemLanguageDef.positive (v "relation") (v "arguments")),
  openMatrixRule "tptp-fof-name:open-negative"
    [("relation", "TptpFofSymbol:PredicateHead"),
     ("arguments", "TptpFofSkolem:Terms")]
    (TptpFofSkolemLanguageDef.negative (v "relation") (v "arguments")),
  openMatrixRule "tptp-fof-name:open-equal"
    [("left", "TptpFofSkolem:Term"), ("right", "TptpFofSkolem:Term")]
    (TptpFofSkolemLanguageDef.equal (v "left") (v "right")),
  openMatrixRule "tptp-fof-name:open-not-equal"
    [("left", "TptpFofSkolem:Term"), ("right", "TptpFofSkolem:Term")]
    (TptpFofSkolemLanguageDef.notEqual (v "left") (v "right")),
  openMatrixRule "tptp-fof-name:open-and"
    [("left", "TptpFofSkolem:Formula"),
     ("right", "TptpFofSkolem:Formula")]
    (TptpFofSkolemLanguageDef.and (v "left") (v "right")),
  openMatrixRule "tptp-fof-name:open-or"
    [("left", "TptpFofSkolem:Formula"),
     ("right", "TptpFofSkolem:Formula")]
    (TptpFofSkolemLanguageDef.or (v "left") (v "right"))
]

def rewrites : List RewriteRule :=
  variablesRewrites ++ leafNameRewrites ++ connectiveNameRewrites ++
    reverseRewrites ++ openRewrites

theorem rewrite_count : rewrites.length = 23 := by decide

def language : LanguageDef.Source := {
  name := "TptpFofDefinitionalNaming"
  types := TptpFofDefinitionalCnfLanguageDef.language.types ++ [
    ("TptpFofName:VariablesResult" : TypeDecl),
    ("TptpFofName:NameResult" : TypeDecl),
    ("TptpFofName:ReverseDefinitionsResult" : TypeDecl),
    ("TptpFofName:ReverseIntroducedResult" : TypeDecl),
    ("TptpFofName:OpenResult" : TypeDecl)]
  terms := TptpFofDefinitionalCnfLanguageDef.language.terms ++ operationTerms
  equations := []
  rewrites
}

@[simp] theorem language_rewrites : language.rewrites = rewrites := rfl

private theorem language_typeNames :
    language.typeNames =
      TptpFofDefinitionalCnfLanguageDef.language.typeNames ++ [
        "TptpFofName:VariablesResult", "TptpFofName:NameResult",
        "TptpFofName:ReverseDefinitionsResult",
        "TptpFofName:ReverseIntroducedResult", "TptpFofName:OpenResult"] := by
  rfl

private theorem language_constructorSignatures :
    RewriteValidationCertificate.constructorSignatures language =
      RewriteValidationCertificate.constructorSignatures
        TptpFofDefinitionalCnfLanguageDef.language ++ [
        ("tptp-fof-name:variables-request", 2),
        ("tptp-fof-name:variables-result", 3),
        ("tptp-fof-name:name-request", 5),
        ("tptp-fof-name:name-result", 7),
        ("tptp-fof-name:reverse-definitions-request", 2),
        ("tptp-fof-name:reverse-definitions-result", 3),
        ("tptp-fof-name:reverse-introduced-request", 2),
        ("tptp-fof-name:reverse-introduced-result", 3),
        ("tptp-fof-name:open-request", 3),
        ("tptp-fof-name:open-result", 4)] := by
  simp [RewriteValidationCertificate.constructorSignatures, language,
    operationTerms, ctor]

private theorem language_constructorLabels :
    RewriteValidationCertificate.constructorLabels language =
      RewriteValidationCertificate.constructorLabels
        TptpFofDefinitionalCnfLanguageDef.language ++ [
        "tptp-fof-name:variables-request",
        "tptp-fof-name:variables-result",
        "tptp-fof-name:name-request", "tptp-fof-name:name-result",
        "tptp-fof-name:reverse-definitions-request",
        "tptp-fof-name:reverse-definitions-result",
        "tptp-fof-name:reverse-introduced-request",
        "tptp-fof-name:reverse-introduced-result",
        "tptp-fof-name:open-request", "tptp-fof-name:open-result"] := by
  simp [RewriteValidationCertificate.constructorLabels, language,
    operationTerms, ctor]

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
  "TptpFofNamed:IntroducedList", "TptpFofNamed:Output"]

private theorem requiredTypes_declared :
    requiredTypes.all (fun name => decide (name ∈ language.typeNames)) =
      true := by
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
  ("tptp-fof-skolem:verum", 0),
  ("tptp-fof-skolem:falsum", 0),
  ("tptp-fof-skolem:positive", 2),
  ("tptp-fof-skolem:negative", 2),
  ("tptp-fof-skolem:equal", 2),
  ("tptp-fof-skolem:not-equal", 2),
  ("tptp-fof-skolem:and", 2),
  ("tptp-fof-skolem:or", 2),
  ("tptp-fof-skolem:all", 1),
  ("tptp-fof-named:ref-verum", 0),
  ("tptp-fof-named:ref-falsum", 0),
  ("tptp-fof-named:ref-original-positive", 2),
  ("tptp-fof-named:ref-original-negative", 2),
  ("tptp-fof-named:ref-equal", 2),
  ("tptp-fof-named:ref-not-equal", 2),
  ("tptp-fof-named:ref-defined-positive", 2),
  ("tptp-fof-named:definition-and", 4),
  ("tptp-fof-named:definition-or", 4),
  ("tptp-fof-named:definitions-nil", 0),
  ("tptp-fof-named:definitions-cons", 2),
  ("tptp-fof-named:introduced-predicate", 2),
  ("tptp-fof-named:introduced-nil", 0),
  ("tptp-fof-named:introduced-cons", 2),
  ("tptp-fof-named:output", 4),
  ("tptp-fof-name:variables-request", 2),
  ("tptp-fof-name:variables-result", 3),
  ("tptp-fof-name:name-request", 5),
  ("tptp-fof-name:name-result", 7),
  ("tptp-fof-name:reverse-definitions-request", 2),
  ("tptp-fof-name:reverse-definitions-result", 3),
  ("tptp-fof-name:reverse-introduced-request", 2),
  ("tptp-fof-name:reverse-introduced-result", 3),
  ("tptp-fof-name:open-request", 3),
  ("tptp-fof-name:open-result", 4)]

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

private theorem leafNameRewrites_checked :
    leafNameRewrites.all vocabulary.check = true := by decide +kernel

private theorem connectiveNameRewrites_checked :
    connectiveNameRewrites.all vocabulary.check = true := by decide +kernel

private theorem reverseRewrites_checked :
    reverseRewrites.all vocabulary.check = true := by decide +kernel

private theorem openRewrites_checked :
    openRewrites.all vocabulary.check = true := by decide +kernel

private theorem rewrites_checked : rewrites.all vocabulary.check = true := by
  simp only [rewrites, List.all_append, Bool.and_true, variablesRewrites_checked,
    leafNameRewrites_checked,
    connectiveNameRewrites_checked,
    reverseRewrites_checked,
    openRewrites_checked]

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
    (language.terms.map (·.label)).Nodup := by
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

end Mettapedia.GSLT.LanguageDef.TptpFofDefinitionalNamingLanguageDef
