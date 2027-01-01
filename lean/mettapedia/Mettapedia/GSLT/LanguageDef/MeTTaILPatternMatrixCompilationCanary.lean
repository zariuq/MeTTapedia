module

public import Mettapedia.GSLT.LanguageDef.ScopedPatternMatrix
public import Mettapedia.GSLT.LanguageDef.StructuralCategory

/-!
# Transfer and mutation canary for MeTTaIL pattern-matrix compilation

This small rewrite language is independent of the PeTTa call guard.  It tests
three properties of the generic compiler at once:

* source order remains observable when two rules produce reducts;
* a repeated-variable row may pass structural selection while the canonical
  matcher rejects it;
* reordering authored rows changes residual execution in exactly the same way
  as it changes the source semantics.

Both source languages pass the ordinary `LanguageDef.Source` validator.  The canary
therefore exercises the reusable compilation boundary rather than a private
fixture representation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.MeTTaILPatternMatrixCompilationCanary

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.OSLF.MeTTaIL.ScopedReduction (rewriteAt)

namespace Matrix

export Mettapedia.GSLT.LanguageDef.MeTTaILPatternMatrixCompilation.Matrix
  (scopedRun scopedRun_eq)

end Matrix

def termType : TypeDecl := TypeDecl.plain "Term"

def parameter (name : String) : TermParam :=
  .simple name (.base termType.name)

def constructor (label : String) (parameters : List TermParam) :
    GrammarRule :=
  { label, category := termType.name, params := parameters, syntaxPattern := [] }

def terms : List GrammarRule :=
  [ constructor "Left" []
  , constructor "Right" []
  , constructor "Unknown" []
  , constructor "Pair" [parameter "left", parameter "right"]
  , constructor "Specific" [parameter "value"]
  , constructor "Same" [parameter "value"]
  , constructor "Fallback" [parameter "left", parameter "right"]
  ]

def specificRule : RewriteRule :=
  RewriteRule.mk (bindings := none) "SpecificRule" [] []
    (.apply "Pair" [.apply "Left" [], .fvar "X"])
    (.apply "Specific" [.fvar "X"])

def repeatedRule : RewriteRule :=
  RewriteRule.mk (bindings := none) "RepeatedRule" [] []
    (.apply "Pair" [.fvar "X", .fvar "X"])
    (.apply "Same" [.fvar "X"])

def fallbackRule : RewriteRule :=
  RewriteRule.mk (bindings := none) "FallbackRule" [] []
    (.apply "Pair" [.fvar "X", .fvar "Y"])
    (.apply "Fallback" [.fvar "X", .fvar "Y"])

/-- The original authored order: specific, repeated-variable, fallback. -/
def language : LanguageDef.Source :=
  LanguageDef.Source.ofRows "PatternMatrixTransferCanary" [termType] terms []
    [specificRule, repeatedRule, fallbackRule]

/-- A load-bearing mutation that moves the fallback rule first. -/
def reorderedLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "PatternMatrixTransferCanaryReordered" [termType] terms []
    [fallbackRule, repeatedRule, specificRule]

private theorem term_category_of_mem {term : GrammarRule}
    (membership : term ∈ terms) : term.category = termType.name := by
  have categories : ∀ item ∈ terms, item.category = termType.name := by
    simp [terms, constructor]
  exact categories term membership

private theorem parameter_type_of_mem {term : GrammarRule}
    (termMembership : term ∈ terms) {param : TermParam}
    (paramMembership : param ∈ term.params) {typeName : String}
    (typeMembership : typeName ∈ param.typeExpr.baseNames) :
    typeName = termType.name := by
  have parameterTypes : ∀ item ∈ terms, ∀ itemParameter ∈ item.params,
      ∀ name ∈ itemParameter.typeExpr.baseNames,
        name = termType.name := by
    simp [terms, constructor, parameter, TermParam.typeExpr,
      TypeExpr.baseNames, termType, TypeDecl.plain]
  exact parameterTypes term termMembership param paramMembership typeName
    typeMembership

private theorem syntax_of_mem {term : GrammarRule}
    (membership : term ∈ terms) :
    term.syntaxPattern = [] ∨
      term.syntaxPattern = term.params.map (fun param =>
        SyntaxItem.nonTerminal param.bodyName) := by
  have syntaxValid : ∀ item ∈ terms,
      item.syntaxPattern = [] ∨
        item.syntaxPattern = item.params.map (fun param =>
          SyntaxItem.nonTerminal param.bodyName) := by
    simp [terms, constructor]
  exact syntaxValid term membership

theorem language_validate : language.validate = [] := by
  apply LanguageDef.Source.validate_eq_nil_of_constructorAndRewrites
  case hequations => rfl
  case htypes =>
    simp [language, LanguageDef.Source.ofRows, LanguageDef.Source.typeNames, termType,
      TypeDecl.plain]
  case hconstructors => decide
  case hrewrites => decide
  case hcategory =>
    intro term membership
    have category := term_category_of_mem (by
      simpa [language, LanguageDef.Source.ofRows] using membership)
    simpa [language, LanguageDef.Source.ofRows, LanguageDef.Source.typeNames] using category
  case hparams =>
    intro term termMembership param paramMembership typeName typeMembership
    have parameterType := parameter_type_of_mem
      (by simpa [language, LanguageDef.Source.ofRows] using termMembership)
      paramMembership typeMembership
    simpa [language, LanguageDef.Source.ofRows, LanguageDef.Source.typeNames] using
      parameterType
  case hsyntax =>
    intro term membership
    apply syntax_of_mem
    simpa [language, LanguageDef.Source.ofRows] using membership
  case hrewriteValid =>
    intro rule membership
    simp only [language, LanguageDef.Source.ofRows, List.mem_cons,
      List.mem_nil_iff, or_false] at membership
    rcases membership with rfl | rfl | rfl
    all_goals decide +kernel

theorem reorderedLanguage_validate : reorderedLanguage.validate = [] := by
  apply LanguageDef.Source.validate_eq_nil_of_constructorAndRewrites
  case hequations => rfl
  case htypes =>
    simp [reorderedLanguage, LanguageDef.Source.ofRows, LanguageDef.Source.typeNames,
      termType, TypeDecl.plain]
  case hconstructors => decide
  case hrewrites => decide
  case hcategory =>
    intro term membership
    have category := term_category_of_mem (by
      simpa [reorderedLanguage, LanguageDef.Source.ofRows] using membership)
    simpa [reorderedLanguage, LanguageDef.Source.ofRows, LanguageDef.Source.typeNames] using
      category
  case hparams =>
    intro term termMembership param paramMembership typeName typeMembership
    have parameterType := parameter_type_of_mem
      (by simpa [reorderedLanguage, LanguageDef.Source.ofRows] using termMembership)
      paramMembership typeMembership
    simpa [reorderedLanguage, LanguageDef.Source.ofRows, LanguageDef.Source.typeNames] using
      parameterType
  case hsyntax =>
    intro term membership
    apply syntax_of_mem
    simpa [reorderedLanguage, LanguageDef.Source.ofRows] using membership
  case hrewriteValid =>
    intro rule membership
    simp only [reorderedLanguage, LanguageDef.Source.ofRows, List.mem_cons,
      List.mem_nil_iff, or_false] at membership
    rcases membership with rfl | rfl | rfl
    all_goals decide +kernel

def validatedLanguage : ValidatedLanguageDef :=
  ⟨language, language_validate⟩

def validatedReorderedLanguage : ValidatedLanguageDef :=
  ⟨reorderedLanguage, reorderedLanguage_validate⟩

abbrev base : BasePremiseEvaluator :=
  fun _ _ _ => []

/-- Run the generic compiler with scoped rule application at depth one. -/
def run (definition : LanguageDef.Source) (source : Pattern) : List Pattern :=
  Matrix.scopedRun base definition 1 source

/-- Residual execution is exactly source execution for every language, not
only for the two canary values. -/
theorem run_eq_rewriteAt (definition : LanguageDef.Source) (source : Pattern) :
    run definition source = rewriteAt base definition 1 source :=
  Matrix.scopedRun_eq base definition 1 source

def unequalPair : Pattern :=
  .apply "Pair" [.apply "Left" [], .apply "Right" []]

def specificResult : Pattern :=
  .apply "Specific" [.apply "Right" []]

def fallbackResult : Pattern :=
  .apply "Fallback" [.apply "Left" [], .apply "Right" []]

/-- Positive control: both successful reducts appear in authored order; the
intervening repeated-variable rule contributes no result. -/
theorem original_results :
    run language unequalPair = [specificResult, fallbackResult] := by
  rw [run_eq_rewriteAt]
  decide +kernel

/-- Mutation control: changing only the authored row order changes the
residual result order accordingly. -/
theorem reordered_results :
    run reorderedLanguage unequalPair = [fallbackResult, specificResult] := by
  rw [run_eq_rewriteAt]
  decide +kernel

/-- The source-order mutation is operationally observable. -/
theorem row_order_is_load_bearing :
    run language unequalPair != run reorderedLanguage unequalPair := by
  rw [original_results, reordered_results]
  decide

/-- Negative control: an unrelated constructor has no source or compiled
reduct. -/
theorem unknown_rejected :
    run language (.apply "Unknown" []) = [] := by
  rw [run_eq_rewriteAt]
  decide +kernel

#print axioms run_eq_rewriteAt
#print axioms original_results
#print axioms reordered_results
#print axioms row_order_is_load_bearing
#print axioms unknown_rejected

end Mettapedia.GSLT.LanguageDef.MeTTaILPatternMatrixCompilationCanary
