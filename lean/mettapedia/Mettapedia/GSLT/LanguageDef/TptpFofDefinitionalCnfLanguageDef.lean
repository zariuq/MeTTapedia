module

public import Mettapedia.GSLT.LanguageDef.BaseSortOperatorRows
public import Mettapedia.GSLT.LanguageDef.StructuralInclusion
public import Mettapedia.GSLT.LanguageDef.RewriteFreeLanguage
public import Mettapedia.GSLT.LanguageDef.TptpFofSkolemLanguageDef
public import Mettapedia.GSLT.LanguageDef.TptpFofDefinitionalCnfSemantics
public import Mettapedia.GSLT.LanguageDef.RewriteValidationCertificate
public import Mettapedia.GSLT.LanguageDef.CanonicalWire
public import Mettapedia.GSLT.LanguageDef.StructuralCategory
public import Mettapedia.GSLT.LanguageDef.TotalGSLT

/-!
# Canonical evidence-bearing definitional CNF carrier

This inert LanguageDef.Source extends Skolem FOF with two explicit intermediate data
languages.  Named output retains its topologically ordered full-equivalence
definitions and fresh-predicate ledger.  CNF output retains that named object
beside the generated clause list, so later serialization or proof production
cannot erase the evidence connecting clauses to their source matrix.

The carrier has no equations, rewrites, or evaluation policy.  Authored
transformations into the carrier are separate LanguageDefs.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.TptpFofDefinitionalCnfLanguageDef

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.GSLT.LanguageDef.TotalGSLT
open Mettapedia.OSLF.Framework.TypeSynthesis

def ctor (label category : String)
    (parameters : List (String × String)) : GrammarRule := {
  label
  category
  params := parameters.map fun parameter =>
    .simple parameter.1 (.base parameter.2)
  syntaxPattern := [.terminal label]
  evalPolicy? := none
}

def a (label : String) (arguments : List Pattern := []) : Pattern :=
  .apply label arguments

declare_base_sort_operators targetTerms (a, ctor) [
  refVerum "tptp-fof-named:ref-verum" "TptpFofNamed:Reference" [],
  refFalsum "tptp-fof-named:ref-falsum" "TptpFofNamed:Reference" [],
  refOriginalPositive "tptp-fof-named:ref-original-positive" "TptpFofNamed:Reference"
    [(relation : "TptpFofSymbol:PredicateHead"), (arguments : "TptpFofSkolem:Terms")],
  refOriginalNegative "tptp-fof-named:ref-original-negative" "TptpFofNamed:Reference"
    [(relation : "TptpFofSymbol:PredicateHead"), (arguments : "TptpFofSkolem:Terms")],
  refEqual "tptp-fof-named:ref-equal" "TptpFofNamed:Reference"
    [(left : "TptpFofSkolem:Term"), (right : "TptpFofSkolem:Term")],
  refNotEqual "tptp-fof-named:ref-not-equal" "TptpFofNamed:Reference"
    [(left : "TptpFofSkolem:Term"), (right : "TptpFofSkolem:Term")],
  refDefinedPositive "tptp-fof-named:ref-defined-positive" "TptpFofNamed:Reference"
    [(id : "TptpResolvedFof:Index"), (arguments : "TptpFofSkolem:Terms")],
  refDefinedNegative "tptp-fof-named:ref-defined-negative" "TptpFofNamed:Reference"
    [(id : "TptpResolvedFof:Index"), (arguments : "TptpFofSkolem:Terms")],
  definitionAnd "tptp-fof-named:definition-and" "TptpFofNamed:Definition"
    [(id : "TptpResolvedFof:Index"), (source : "TptpFofSkolem:Formula"),
     (left : "TptpFofNamed:Reference"), (right : "TptpFofNamed:Reference")],
  definitionOr "tptp-fof-named:definition-or" "TptpFofNamed:Definition"
    [(id : "TptpResolvedFof:Index"), (source : "TptpFofSkolem:Formula"),
     (left : "TptpFofNamed:Reference"), (right : "TptpFofNamed:Reference")],
  definitionsNil "tptp-fof-named:definitions-nil" "TptpFofNamed:Definitions" [],
  definitionsCons "tptp-fof-named:definitions-cons" "TptpFofNamed:Definitions"
    [(head : "TptpFofNamed:Definition"), (tail : "TptpFofNamed:Definitions")],
  introducedPredicate "tptp-fof-named:introduced-predicate" "TptpFofNamed:IntroducedPredicate"
    [(id : "TptpResolvedFof:Index"), (arity : "TptpResolvedFof:Index")],
  introducedNil "tptp-fof-named:introduced-nil" "TptpFofNamed:IntroducedList" [],
  introducedCons "tptp-fof-named:introduced-cons" "TptpFofNamed:IntroducedList"
    [(head : "TptpFofNamed:IntroducedPredicate"), (tail : "TptpFofNamed:IntroducedList")],
  namedOutput "tptp-fof-named:output" "TptpFofNamed:Output"
    [(root : "TptpFofNamed:Reference"), (next : "TptpResolvedFof:Index"),
     (definitions : "TptpFofNamed:Definitions"), (introduced : "TptpFofNamed:IntroducedList")],
  clauseNil "tptp-fof-cnf:clause-nil" "TptpFofCnf:Clause" [],
  clauseCons "tptp-fof-cnf:clause-cons" "TptpFofCnf:Clause"
    [(head : "TptpFofNamed:Reference"), (tail : "TptpFofCnf:Clause")],
  clausesNil "tptp-fof-cnf:clauses-nil" "TptpFofCnf:Clauses" [],
  clausesCons "tptp-fof-cnf:clauses-cons" "TptpFofCnf:Clauses"
    [(head : "TptpFofCnf:Clause"), (tail : "TptpFofCnf:Clauses")],
  cnfOutput "tptp-fof-cnf:output" "TptpFofCnf:Output"
    [(named : "TptpFofNamed:Output"), (clauses : "TptpFofCnf:Clauses")]
]

def language : LanguageDef.Source := {
  name := "TptpFofDefinitionalCnf"
  types := TptpFofSkolemLanguageDef.language.types ++ [
    ("TptpFofNamed:Reference" : TypeDecl),
    ("TptpFofNamed:Definition" : TypeDecl),
    ("TptpFofNamed:Definitions" : TypeDecl),
    ("TptpFofNamed:IntroducedPredicate" : TypeDecl),
    ("TptpFofNamed:IntroducedList" : TypeDecl),
    ("TptpFofNamed:Output" : TypeDecl),
    ("TptpFofCnf:Clause" : TypeDecl),
    ("TptpFofCnf:Clauses" : TypeDecl),
    ("TptpFofCnf:Output" : TypeDecl)]
  terms := TptpFofSkolemLanguageDef.language.terms ++ targetTerms
  equations := []
  rewrites := []
}

/-! The explicit inventories let later authored transformations certify their
rows without repeatedly unfolding the complete inherited FOF carrier. -/

@[simp] theorem typeNames_exact : language.typeNames =
    TptpFofSkolemLanguageDef.language.typeNames ++ [
      "TptpFofNamed:Reference", "TptpFofNamed:Definition",
      "TptpFofNamed:Definitions", "TptpFofNamed:IntroducedPredicate",
      "TptpFofNamed:IntroducedList", "TptpFofNamed:Output",
      "TptpFofCnf:Clause", "TptpFofCnf:Clauses", "TptpFofCnf:Output"] := by
  rfl

@[simp] theorem constructorSignatures_exact :
    RewriteValidationCertificate.constructorSignatures language =
      RewriteValidationCertificate.constructorSignatures
        TptpFofSkolemLanguageDef.language ++ [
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
        ("tptp-fof-cnf:output", 2)] := by
  simp [RewriteValidationCertificate.constructorSignatures, language,
    targetTerms, ctor]

@[simp] theorem constructorLabels_exact :
    RewriteValidationCertificate.constructorLabels language =
      RewriteValidationCertificate.constructorLabels
        TptpFofSkolemLanguageDef.language ++ [
        "tptp-fof-named:ref-verum", "tptp-fof-named:ref-falsum",
        "tptp-fof-named:ref-original-positive",
        "tptp-fof-named:ref-original-negative",
        "tptp-fof-named:ref-equal", "tptp-fof-named:ref-not-equal",
        "tptp-fof-named:ref-defined-positive",
        "tptp-fof-named:ref-defined-negative",
        "tptp-fof-named:definition-and", "tptp-fof-named:definition-or",
        "tptp-fof-named:definitions-nil",
        "tptp-fof-named:definitions-cons",
        "tptp-fof-named:introduced-predicate",
        "tptp-fof-named:introduced-nil",
        "tptp-fof-named:introduced-cons", "tptp-fof-named:output",
        "tptp-fof-cnf:clause-nil", "tptp-fof-cnf:clause-cons",
        "tptp-fof-cnf:clauses-nil", "tptp-fof-cnf:clauses-cons",
        "tptp-fof-cnf:output"] := by
  simp [RewriteValidationCertificate.constructorLabels, language,
    targetTerms, ctor]

theorem language_validate : language.validate = [] := by
  decide +kernel

def validated : ValidatedLanguageDef := ⟨language, language_validate⟩

def sourceInclusion :
    StructuralMorphism TptpFofSkolemLanguageDef.validated validated :=
  StructuralMorphism.ofDeclarationInclusion {
    types := fun _ member => List.mem_append_left _ member
    terms := fun _ member => List.mem_append_left _ member
    equations := by
      change TptpFofSkolemLanguageDef.language.equations ⊆ _
      exact TptpFofSkolemLanguageDef.no_equations ▸ List.nil_subset _
    rewrites := by
      change TptpFofSkolemLanguageDef.language.rewrites ⊆ _
      exact TptpFofSkolemLanguageDef.no_rewrites ▸ List.nil_subset _ }

theorem every_constructor_is_inert :
    language.terms.all (fun term => term.evalPolicy? = none) = true := by
  decide +kernel

theorem no_equations : language.equations = [] := rfl
theorem no_rewrites : language.rewrites = [] := rfl

def theory : Mettapedia.GSLT.GSLT :=
  languageGSLT language (ReductionRespectsEquations.of_equation_free rfl)

theorem theory_no_step (source target : Pattern) :
    Not (theory.Step source target) :=
  languageGSLT_no_step_of_no_rewrites (language := language)
    (laws := ReductionRespectsEquations.of_equation_free rfl) no_rewrites

/-! ## Canonical semantic encoding -/

open Mettapedia.GSLT.LanguageDef.TptpFofDefinitionalNamingSemantics

noncomputable def encodeNamedTerm {depth : Nat} (term : Term depth) : Pattern :=
  LO.FirstOrder.Semiterm.rec (motive := fun _ => Pattern)
    (fun index => TptpFofSkolemLanguageDef.termVariable
      (TptpResolvedFofLanguageDef.encodeIndex index))
    (fun impossible => nomatch impossible)
    (fun {arity}
      (function : TptpFofSkolemizationSemantics.FunctionSymbol arity)
      _ encodedArguments =>
      match function with
      | TptpFofSkolemizationSemantics.FunctionSymbol.original sourceFunction =>
          TptpFofSkolemLanguageDef.termOriginal
            (TptpFofSymbolLanguageDef.encodeFunctionHead
              ⟨sourceFunction.kind, sourceFunction.name⟩)
            (TptpFofSkolemLanguageDef.encodeTermPatterns
              (List.ofFn encodedArguments))
      | TptpFofSkolemizationSemantics.FunctionSymbol.generated id =>
          TptpFofSkolemLanguageDef.termGenerated
            (TptpResolvedFofLanguageDef.encodeNatIndex id)
            (TptpFofSkolemLanguageDef.encodeTermPatterns
              (List.ofFn encodedArguments)))
    term

noncomputable def encodeNamedTerms {depth arity : Nat}
    (terms : Fin arity → Term depth) : Pattern :=
  TptpFofSkolemLanguageDef.encodeTermPatterns
    (List.ofFn (fun index => encodeNamedTerm (terms index)))

theorem encodeNamedTerm_translateTerm_exact {depth : Nat}
    (term : Source.Term depth) :
    encodeNamedTerm (translateTerm term) =
      TptpFofSkolemLanguageDef.encodeTerm term := by
  induction term with
  | bvar index => rfl
  | fvar impossible => exact nomatch impossible
  | func function arguments inductionHypothesis =>
      cases function with
      | original sourceFunction =>
          simp only [translateTerm, encodeNamedTerm,
            TptpFofSkolemLanguageDef.encodeTerm]
          congr 2
          exact List.ofFn_inj.mpr (funext inductionHypothesis)
      | generated id =>
          simp only [translateTerm, encodeNamedTerm,
            TptpFofSkolemLanguageDef.encodeTerm]
          congr 2
          exact List.ofFn_inj.mpr (funext inductionHypothesis)

noncomputable def encodeReference {depth : Nat} : Reference depth → Pattern
  | .verum => refVerum
  | .falsum => refFalsum
  | .positive (.original (.predicate predicate)) arguments =>
      refOriginalPositive
        (TptpFofSymbolLanguageDef.encodePredicateHead ⟨predicate.kind, predicate.name⟩)
        (encodeNamedTerms arguments)
  | .positive (.original .equality) arguments =>
      refEqual
        (encodeNamedTerm (arguments 0))
        (encodeNamedTerm (arguments 1))
  | .positive (.defined id) arguments =>
      refDefinedPositive
        (TptpResolvedFofLanguageDef.encodeNatIndex id)
        (encodeNamedTerms arguments)
  | .negative (.original (.predicate predicate)) arguments =>
      refOriginalNegative
        (TptpFofSymbolLanguageDef.encodePredicateHead ⟨predicate.kind, predicate.name⟩)
        (encodeNamedTerms arguments)
  | .negative (.original .equality) arguments =>
      refNotEqual
        (encodeNamedTerm (arguments 0))
        (encodeNamedTerm (arguments 1))
  | .negative (.defined id) arguments =>
      refDefinedNegative
        (TptpResolvedFofLanguageDef.encodeNatIndex id)
        (encodeNamedTerms arguments)

noncomputable def encodeDefinition {depth : Nat}
    (definition : Definition depth)
    (quantifierFree : QuantifierFree definition.source) : Pattern :=
  match definition.connective with
  | .and => definitionAnd
      (TptpResolvedFofLanguageDef.encodeNatIndex definition.id)
      (TptpFofSkolemLanguageDef.encodeFormula definition.source
        quantifierFree.existentialFree)
      (encodeReference definition.left) (encodeReference definition.right)
  | .or => definitionOr
      (TptpResolvedFofLanguageDef.encodeNatIndex definition.id)
      (TptpFofSkolemLanguageDef.encodeFormula definition.source
        quantifierFree.existentialFree)
      (encodeReference definition.left) (encodeReference definition.right)

noncomputable def encodeDefinitions {depth : Nat}
    (definitions : List (Definition depth))
    (quantifierFree : ∀ definition ∈ definitions,
      QuantifierFree definition.source) : Pattern :=
  match definitions with
  | [] => definitionsNil
  | head :: tail => definitionsCons
      (encodeDefinition head (quantifierFree head (by simp)))
      (encodeDefinitions tail (fun definition membership =>
        quantifierFree definition (by simp [membership])))

def encodeIntroducedPredicate (predicate : IntroducedPredicate) : Pattern :=
  introducedPredicate
    (TptpResolvedFofLanguageDef.encodeNatIndex predicate.id)
    (TptpResolvedFofLanguageDef.encodeNatIndex predicate.arity)

def encodeIntroduced : List IntroducedPredicate → Pattern
  | [] => introducedNil
  | head :: tail => introducedCons
      (encodeIntroducedPredicate head) (encodeIntroduced tail)

noncomputable def encodeNamedOutput {depth : Nat}
    (output : Output depth)
    (quantifierFree : ∀ definition ∈ output.definitions,
      QuantifierFree definition.source) : Pattern :=
  namedOutput (encodeReference output.root)
    (TptpResolvedFofLanguageDef.encodeNatIndex output.next)
    (encodeDefinitions output.definitions quantifierFree)
    (encodeIntroduced output.introduced)

noncomputable def encodeNameFrom {depth : Nat}
    (source : Source.Formula depth) (quantifierFree : QuantifierFree source)
    (frontier : Nat) : Pattern :=
  encodeNamedOutput (nameFrom source quantifierFree frontier)
    (fun definition membership =>
      nameFrom_definition_sources_quantifierFree source quantifierFree
        frontier definition membership)

noncomputable def encodeClause {depth : Nat}
    (clause : TptpFofDefinitionalCnfSemantics.Clause depth) : Pattern :=
  match clause with
  | [] => clauseNil
  | head :: tail => clauseCons (encodeReference head) (encodeClause tail)

noncomputable def encodeClauses {depth : Nat}
    (clauses : List (TptpFofDefinitionalCnfSemantics.Clause depth)) : Pattern :=
  match clauses with
  | [] => clausesNil
  | head :: tail => clausesCons (encodeClause head) (encodeClauses tail)

noncomputable def encodeCnfOutput {depth : Nat}
    (output : Output depth)
    (quantifierFree : ∀ definition ∈ output.definitions,
      QuantifierFree definition.source) : Pattern :=
  cnfOutput (encodeNamedOutput output quantifierFree)
    (encodeClauses
      (TptpFofDefinitionalCnfSemantics.clausesForOutput output))

theorem original_and_defined_references_are_distinct
    (relation arguments id : Pattern) :
    refOriginalPositive relation arguments ≠
      refDefinedPositive id arguments := by
  simp [refOriginalPositive, refDefinedPositive, a]

theorem empty_clause_is_represented_distinctly_from_empty_clause_list :
    clauseNil ≠ clausesNil := by
  simp [clauseNil, clausesNil, a]

theorem language_supported : CanonicalWire.languageSupported language := by
  decide +kernel

theorem wire_isSome :
    (CanonicalWire.renderLanguage? language).isSome := by
  rw [CanonicalWire.renderLanguage?_isSome_eq_supported]
  exact language_supported

def wire : String :=
  (CanonicalWire.renderLanguage? language).getD ""

def writeWire (path : System.FilePath) : IO Unit :=
  IO.FS.writeFile path wire

#print axioms language_validate
#print axioms sourceInclusion
#print axioms theory_no_step
#print axioms original_and_defined_references_are_distinct
#print axioms empty_clause_is_represented_distinctly_from_empty_clause_list
#print axioms language_supported
#print axioms wire_isSome

end Mettapedia.GSLT.LanguageDef.TptpFofDefinitionalCnfLanguageDef
