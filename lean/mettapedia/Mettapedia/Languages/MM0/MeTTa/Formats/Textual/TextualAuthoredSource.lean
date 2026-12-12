module

public import Mettapedia.GSLT.Parsing.DistinctNameCertificate.Tactic
public import Mettapedia.GSLT.Parsing.CanonicalSourceHornElaboration
public import Mettapedia.GSLT.Parsing.CanonicalSourceQualification
public import Mettapedia.OSLF.MeTTaIL.MeTTaPinnedSourceQuotation
public import Std.Data.String.ToInt
public import Lean.Meta.Eval
public meta import Mettapedia.GSLT.Parsing.CanonicalSourceHornElaboration
public meta import Mettapedia.GSLT.LanguageDef.CanonicalSourceGSLT
-- Kernel evaluation of the elaborated rows needs these upstream bodies (Nat and Int printing, integer parsing over string slices).
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.Iterators.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Iterate
import all Init.WFExtrinsicFix
import all Init.Data.Order.Factories
import all Init.Data.String.Pattern.Basic

/-!
# Admission of the retained authored MM0 sources

The exact retained syntax is compared independently with ordinary source
constructors. The existing canonical decoder and Horn elaborator supply the
admission boundaries. File reading is a quotation boundary; source digests
do not supply semantic judgments.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace Mettapedia.Languages.MM0.MeTTa.TextualAuthoredSource

open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.GSLT.Parsing
open HornCertificate
open Mettapedia.GSLT.LanguageDef.CanonicalSourceGSLT
open CanonicalSourceHornElaboration
open scoped Mettapedia.OSLF.MeTTaIL.MeTTaPinnedSourceQuotation

/-! Constructor caching is confined to static authored GSLT quotation. Every
cached value below must be compared with the retained S-expression in a
kernel proof before it supplies an admission theorem. -/
meta section

open Lean Elab Term

protected partial def sourceExpr (raw : SExpr) : Expr :=
  match raw with
  | .atom token => mkApp (mkConst ``SExpr.atom) (toExpr token)
  | .list items => mkApp (mkConst ``SExpr.list)
      (items.foldr (fun item tail => mkApp3 (mkConst ``List.cons [0])
        (mkConst ``SExpr) (TextualAuthoredSource.sourceExpr item) tail)
        (mkApp (mkConst ``List.nil [0]) (mkConst ``SExpr)))
open Mettapedia.Languages.MM0.MeTTa.TextualAuthoredSource (sourceExpr)

protected instance : ToExpr SExpr where
  toExpr := sourceExpr
  toTypeExpr := mkConst ``SExpr

protected instance : ToExpr Operator where
  toExpr operator := mkApp2 (mkConst ``Operator.mk)
    (toExpr operator.name) (toExpr operator.arity)
  toTypeExpr := mkConst ``Operator

protected instance : ToExpr Rewrite where
  toExpr rewrite := mkApp3 (mkConst ``Rewrite.mk)
    (toExpr rewrite.name) (toExpr rewrite.head) (toExpr rewrite.body)
  toTypeExpr := mkConst ``Rewrite

protected instance : ToExpr Source where
  toExpr source := mkApp4 (mkConst ``Source.mk) (toExpr source.name)
    (toExpr source.operators) (toExpr source.equations) (toExpr source.rewrites)
  toTypeExpr := mkConst ``Source

protected def cacheSource (raw : TSyntax `term) : TermElabM Expr := do
  let expression ← elabTerm raw (some (mkConst ``SExpr))
  let decoded ← unsafe Meta.evalExpr (Option Source) (toTypeExpr (Option Source))
    (mkApp (mkConst ``decode) expression)
  let some source := decoded | throwErrorAt raw "canonical source decoder refused quotation"
  pure (toExpr source)
open Mettapedia.Languages.MM0.MeTTa.TextualAuthoredSource (cacheSource)

syntax "authored_source% " term:max : term
elab_rules : term
  | `(authored_source% $raw:term) => cacheSource raw

mutual
  protected partial def termExpr : Mettapedia.GSLT.Parsing.HornCertificate.Term → Expr
    | .var index => mkApp (mkConst ``Mettapedia.GSLT.Parsing.HornCertificate.Term.var) (toExpr index)
    | .atom name => mkApp (mkConst ``Mettapedia.GSLT.Parsing.HornCertificate.Term.atom) (toExpr name)
    | .integer value => mkApp (mkConst ``Mettapedia.GSLT.Parsing.HornCertificate.Term.integer) (toExpr value)
    | .app name args => mkApp2 (mkConst ``Mettapedia.GSLT.Parsing.HornCertificate.Term.app) (toExpr name) (TextualAuthoredSource.termsExpr args)
  protected partial def termsExpr : Terms → Expr
    | .nil => mkConst ``Terms.nil
    | .cons head tail => mkApp2 (mkConst ``Terms.cons) (TextualAuthoredSource.termExpr head) (TextualAuthoredSource.termsExpr tail)
end
open Mettapedia.Languages.MM0.MeTTa.TextualAuthoredSource (termExpr)
open Mettapedia.Languages.MM0.MeTTa.TextualAuthoredSource (termsExpr)
protected instance : ToExpr Mettapedia.GSLT.Parsing.HornCertificate.Term where
  toExpr := termExpr
  toTypeExpr := mkConst ``Mettapedia.GSLT.Parsing.HornCertificate.Term
protected instance : ToExpr Terms where
  toExpr := termsExpr
  toTypeExpr := mkConst ``Terms
protected instance : ToExpr Atom where
  toExpr atom := mkApp2 (mkConst ``Atom.mk) (toExpr atom.relation) (toExpr atom.arguments)
  toTypeExpr := mkConst ``Atom
protected instance : ToExpr Rule where
  toExpr rule := mkApp3 (mkConst ``Rule.mk) (toExpr rule.name) (toExpr rule.head) (toExpr rule.body)
  toTypeExpr := mkConst ``Rule
protected def cacheRules (raw : TSyntax `term) : TermElabM Expr := do
  let expression ← elabTerm raw (some (toTypeExpr (List Rewrite)))
  let decoded ← unsafe Meta.evalExpr (Option (List ScopedRule)) (toTypeExpr (Option (List ScopedRule)))
    (mkApp (mkConst ``elaborateRewrites?) expression)
  let some rules := decoded | throwErrorAt raw "source rule elaborator refused quotation"
  pure (toExpr rules)
open Mettapedia.Languages.MM0.MeTTa.TextualAuthoredSource (cacheRules)
protected def cacheRows (raw : TSyntax `term) : TermElabM Expr := do
  let expression ← elabTerm raw (some (toTypeExpr (List Rewrite)))
  let rows ← unsafe Meta.evalExpr (List Rewrite) (toTypeExpr (List Rewrite)) expression
  pure (toExpr rows)
open Mettapedia.Languages.MM0.MeTTa.TextualAuthoredSource (cacheRows)
syntax "authored_rows% " term:max : term
elab_rules : term
  | `(authored_rows% $raw:term) => cacheRows raw

syntax "authored_rules% " term:max : term
elab_rules : term
  | `(authored_rules% $raw:term) => cacheRules raw

end

/-- Retained source order of the authored assertion environment target. -/
def groundCapabilitySyntax : SExpr := metta_sexpr_pinned_file% petta
      "../../../../../../../../metta/mm0/syntax/shared/ground_relations_v1.metta"
      sha256 "cf6eae2778f3afc5db8358eba83c7d0e856f7a184bb963af315fe5822db27314"
def groundProviderSyntax : SExpr := metta_sexpr_pinned_file% petta
      "../../../../../../../../metta/mm0/syntax/shared/cetta_petta_ground_relations_v1.metta"
      sha256 "64c59d3cb00ee87e834ab9f0e7d3568c0e3cc6b52c5427618229f5a66d784e5b"
def sourceFoldSyntax : SExpr := metta_sexpr_pinned_file% petta
      "../../../../../../../../metta/mm0/syntax/source_fold_v1.metta"
      sha256 "e0ebb182137c5b117051bf12b7b2c5247e710397ff1a1522d281d4325256da0c"
def sortEnvironmentSyntax : SExpr := metta_sexpr_pinned_file% petta
      "../../../../../../../../metta/mm0/syntax/sort_environment_v1.metta"
      sha256 "3d6c33aeaae750f3fe3090048633b3301c8ed5678e72dfe7f6be76209edff4b4"
def termEnvironmentSyntax : SExpr := metta_sexpr_pinned_file% petta
      "../../../../../../../../metta/mm0/syntax/term_environment_v1.metta"
      sha256 "5c2c3197f8a52fbe1623818dfa9ebb659d01da84d24ad2173762c02cc28f97bf"
def secondaryLexerSyntax : SExpr := metta_sexpr_pinned_file% petta
      "../../../../../../../../metta/mm0/syntax/secondary_lexer_v1.metta"
      sha256 "a1c24d261cbb1e50e2132047a5d6990327d1c86f8e7373d5f3e5ec4493b6707e"
def notationEnvironmentSyntax : SExpr := metta_sexpr_pinned_file% petta
      "../../../../../../../../metta/mm0/syntax/notation_environment_v1.metta"
      sha256 "a972ec3cfebb09ee1ad2eda1763841f696ec1f407670ce7329afe3510041fa9a"
def dynamicPrattSyntax : SExpr := metta_sexpr_pinned_file% petta
      "../../../../../../../../metta/mm0/syntax/common/dynamic_pratt_v1.metta"
      sha256 "fa8004f1363009cb2f32b72b647a54a5763084557bc6b86d96ebcb2f88ff8ca1"
def mathParserSyntax : SExpr := metta_sexpr_pinned_file% petta
      "../../../../../../../../metta/mm0/syntax/math_parser_v1.metta"
      sha256 "bf197e06eea1fae15ed7c7e666704f6ac46d727db464cbf87f537fb1c75fafa4"
def expressionEnvironmentSyntax : SExpr := metta_sexpr_pinned_file% petta
      "../../../../../../../../metta/mm0/syntax/expression_environment_v1.metta"
      sha256 "2a72b6e18c981dc8c25c4574d9d551db08c7d7ec187e3a4de8f68cf1566ba5bd"
def assertionEnvironmentSyntax : SExpr := metta_sexpr_pinned_file% petta
      "../../../../../../../../metta/mm0/syntax/assertion_environment_v1.metta"
      sha256 "61c48a11c8a1825b0b383432aadac951959e89e764f52428283fb46917931d70"

def sourceSyntax : List SExpr := [groundCapabilitySyntax, groundProviderSyntax,
  sourceFoldSyntax, sortEnvironmentSyntax, termEnvironmentSyntax, secondaryLexerSyntax,
  notationEnvironmentSyntax, dynamicPrattSyntax, mathParserSyntax,
  expressionEnvironmentSyntax, assertionEnvironmentSyntax]

def groundCapabilitySource : Source := authored_source% groundCapabilitySyntax
theorem groundCapability_encoded : encode groundCapabilitySource = groundCapabilitySyntax := by decide +kernel

def groundProviderSource : Source := authored_source% groundProviderSyntax
theorem groundProvider_encoded : encode groundProviderSource = groundProviderSyntax := by decide +kernel

def sourceFoldSource : Source := authored_source% sourceFoldSyntax
theorem sourceFold_encoded : encode sourceFoldSource = sourceFoldSyntax := by decide +kernel

def sortEnvironmentSource : Source := authored_source% sortEnvironmentSyntax
theorem sortEnvironment_encoded : encode sortEnvironmentSource = sortEnvironmentSyntax := by decide +kernel

def termEnvironmentSource : Source := authored_source% termEnvironmentSyntax
theorem termEnvironment_encoded : encode termEnvironmentSource = termEnvironmentSyntax := by decide +kernel

def secondaryLexerSource : Source := authored_source% secondaryLexerSyntax
theorem secondaryLexer_encoded : encode secondaryLexerSource = secondaryLexerSyntax := by decide +kernel

def notationEnvironmentSource : Source := authored_source% notationEnvironmentSyntax
theorem notationEnvironment_encoded : encode notationEnvironmentSource = notationEnvironmentSyntax := by decide +kernel

def dynamicPrattSource : Source := authored_source% dynamicPrattSyntax
theorem dynamicPratt_encoded : encode dynamicPrattSource = dynamicPrattSyntax := by decide +kernel

def mathParserSource : Source := authored_source% mathParserSyntax
theorem mathParser_encoded : encode mathParserSource = mathParserSyntax := by decide +kernel

def expressionEnvironmentSource : Source := authored_source% expressionEnvironmentSyntax
theorem expressionEnvironment_encoded : encode expressionEnvironmentSource = expressionEnvironmentSyntax := by decide +kernel

def assertionEnvironmentSource : Source := authored_source% assertionEnvironmentSyntax
theorem assertionEnvironment_encoded : encode assertionEnvironmentSource = assertionEnvironmentSyntax := by decide +kernel

/-- Ordinary source constructors independently compared with every retained row. -/
def sources : List Source := [groundCapabilitySource, groundProviderSource, sourceFoldSource, sortEnvironmentSource, termEnvironmentSource, secondaryLexerSource, notationEnvironmentSource, dynamicPrattSource, mathParserSource, expressionEnvironmentSource, assertionEnvironmentSource]

theorem sources_decoded : decodeList decode sourceSyntax = some sources := by
  unfold sourceSyntax sources
  rw [← groundCapability_encoded, ← groundProvider_encoded, ← sourceFold_encoded, ← sortEnvironment_encoded, ← termEnvironment_encoded, ← secondaryLexer_encoded, ← notationEnvironment_encoded, ← dynamicPratt_encoded, ← mathParser_encoded, ← expressionEnvironment_encoded, ← assertionEnvironment_encoded]
  simpa only [sources, List.map_cons, List.map_nil] using
    Mettapedia.GSLT.LanguageDef.CanonicalSourceGSLT.decodeList_map_encode
      decode encode Mettapedia.GSLT.LanguageDef.CanonicalSourceGSLT.decode_encode sources



/-! The following complete partition bounds proof reduction. It changes no
source occurrence, signature entry, variable scope, or rule multiplicity. -/

@[local simp] private theorem intToken2 : "2".toInt? = some (2 : Int) := Nat.toInt?_repr 2
@[local simp] private theorem intToken10 : "10".toInt? = some (10 : Int) := Nat.toInt?_repr 10
@[local simp] private theorem intToken32 : "32".toInt? = some (32 : Int) := Nat.toInt?_repr 32
@[local simp] private theorem intToken40 : "40".toInt? = some (40 : Int) := Nat.toInt?_repr 40
@[local simp] private theorem intToken41 : "41".toInt? = some (41 : Int) := Nat.toInt?_repr 41
@[local simp] private theorem intToken48 : "48".toInt? = some (48 : Int) := Nat.toInt?_repr 48
@[local simp] private theorem intToken49 : "49".toInt? = some (49 : Int) := Nat.toInt?_repr 49
@[local simp] private theorem intToken50 : "50".toInt? = some (50 : Int) := Nat.toInt?_repr 50
@[local simp] private theorem intToken51 : "51".toInt? = some (51 : Int) := Nat.toInt?_repr 51
@[local simp] private theorem intToken52 : "52".toInt? = some (52 : Int) := Nat.toInt?_repr 52
@[local simp] private theorem intToken53 : "53".toInt? = some (53 : Int) := Nat.toInt?_repr 53
@[local simp] private theorem intToken54 : "54".toInt? = some (54 : Int) := Nat.toInt?_repr 54
@[local simp] private theorem intToken55 : "55".toInt? = some (55 : Int) := Nat.toInt?_repr 55
@[local simp] private theorem intToken56 : "56".toInt? = some (56 : Int) := Nat.toInt?_repr 56
@[local simp] private theorem intToken57 : "57".toInt? = some (57 : Int) := Nat.toInt?_repr 57
@[local simp] private theorem intToken97 : "97".toInt? = some (97 : Int) := Nat.toInt?_repr 97
@[local simp] private theorem intToken109 : "109".toInt? = some (109 : Int) := Nat.toInt?_repr 109
@[local simp] private theorem intToken120 : "120".toInt? = some (120 : Int) := Nat.toInt?_repr 120

private theorem source_reference_validity (sourceList : List Source) (operators : List Operator)
    (emptyEquations : sourceList.all (fun source => source.equations.isEmpty) = true)
    (supported : (compositionRewrites sourceList).all (fun row =>
      termSupported operators row.head && termsSupported operators row.body) = true) :
    sourceList.all (Source.termsValidIn operators) = true := by
  simp only [compositionRewrites, List.all_flatMap] at supported
  apply List.all_eq_true.mpr
  intro source member
  have equationsEmpty := List.nil_of_isEmpty (List.all_eq_true.mp emptyEquations source member)
  simpa only [Source.termsValidIn, equationsEmpty, List.all_nil, Bool.true_and] using
    List.all_eq_true.mp supported source member

private theorem elaborateRewrites_append (left right : List Rewrite) :
    elaborateRewrites? (left ++ right) = (do
      let first ← elaborateRewrites? left
      let second ← elaborateRewrites? right
      some (first ++ second)) := by
  simp only [elaborateRewrites?, List.mapM_append]
  rfl

def rows0 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 0).take 10)
private theorem rows0_captured : ((compositionRewrites sources).drop 0).take 10 = rows0 := rfl
def named0 : List ScopedRule := authored_rules% rows0
private theorem rows0_references : rows0.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named0_elaborated : elaborateRewrites? rows0 = some named0 := by
  simp [rows0, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows1 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 10).take 10)
private theorem rows1_captured : ((compositionRewrites sources).drop 10).take 10 = rows1 := rfl
def named1 : List ScopedRule := authored_rules% rows1
private theorem rows1_references : rows1.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named1_elaborated : elaborateRewrites? rows1 = some named1 := by
  simp [rows1, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows2 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 20).take 10)
private theorem rows2_captured : ((compositionRewrites sources).drop 20).take 10 = rows2 := rfl
def named2 : List ScopedRule := authored_rules% rows2
private theorem rows2_references : rows2.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named2_elaborated : elaborateRewrites? rows2 = some named2 := by
  simp [rows2, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows3 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 30).take 10)
private theorem rows3_captured : ((compositionRewrites sources).drop 30).take 10 = rows3 := rfl
def named3 : List ScopedRule := authored_rules% rows3
private theorem rows3_references : rows3.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named3_elaborated : elaborateRewrites? rows3 = some named3 := by
  simp [rows3, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows4 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 40).take 10)
private theorem rows4_captured : ((compositionRewrites sources).drop 40).take 10 = rows4 := rfl
def named4 : List ScopedRule := authored_rules% rows4
private theorem rows4_references : rows4.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named4_elaborated : elaborateRewrites? rows4 = some named4 := by
  simp [rows4, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows5 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 50).take 10)
private theorem rows5_captured : ((compositionRewrites sources).drop 50).take 10 = rows5 := rfl
def named5 : List ScopedRule := authored_rules% rows5
private theorem rows5_references : rows5.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named5_elaborated : elaborateRewrites? rows5 = some named5 := by
  simp [rows5, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows6 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 60).take 10)
private theorem rows6_captured : ((compositionRewrites sources).drop 60).take 10 = rows6 := rfl
def named6 : List ScopedRule := authored_rules% rows6
private theorem rows6_references : rows6.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named6_elaborated : elaborateRewrites? rows6 = some named6 := by
  simp [rows6, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows7 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 70).take 10)
private theorem rows7_captured : ((compositionRewrites sources).drop 70).take 10 = rows7 := rfl
def named7 : List ScopedRule := authored_rules% rows7
private theorem rows7_references : rows7.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named7_elaborated : elaborateRewrites? rows7 = some named7 := by
  simp [rows7, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows8 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 80).take 10)
private theorem rows8_captured : ((compositionRewrites sources).drop 80).take 10 = rows8 := rfl
def named8 : List ScopedRule := authored_rules% rows8
private theorem rows8_references : rows8.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named8_elaborated : elaborateRewrites? rows8 = some named8 := by
  simp [rows8, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows9 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 90).take 10)
private theorem rows9_captured : ((compositionRewrites sources).drop 90).take 10 = rows9 := rfl
def named9 : List ScopedRule := authored_rules% rows9
private theorem rows9_references : rows9.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named9_elaborated : elaborateRewrites? rows9 = some named9 := by
  simp [rows9, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows10 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 100).take 10)
private theorem rows10_captured : ((compositionRewrites sources).drop 100).take 10 = rows10 := rfl
def named10 : List ScopedRule := authored_rules% rows10
private theorem rows10_references : rows10.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named10_elaborated : elaborateRewrites? rows10 = some named10 := by
  simp [rows10, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows11 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 110).take 10)
private theorem rows11_captured : ((compositionRewrites sources).drop 110).take 10 = rows11 := rfl
def named11 : List ScopedRule := authored_rules% rows11
private theorem rows11_references : rows11.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named11_elaborated : elaborateRewrites? rows11 = some named11 := by
  simp [rows11, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows12 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 120).take 10)
private theorem rows12_captured : ((compositionRewrites sources).drop 120).take 10 = rows12 := rfl
def named12 : List ScopedRule := authored_rules% rows12
private theorem rows12_references : rows12.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named12_elaborated : elaborateRewrites? rows12 = some named12 := by
  simp [rows12, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows13 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 130).take 10)
private theorem rows13_captured : ((compositionRewrites sources).drop 130).take 10 = rows13 := rfl
def named13 : List ScopedRule := authored_rules% rows13
private theorem rows13_references : rows13.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named13_elaborated : elaborateRewrites? rows13 = some named13 := by
  simp [rows13, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows14 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 140).take 10)
private theorem rows14_captured : ((compositionRewrites sources).drop 140).take 10 = rows14 := rfl
def named14 : List ScopedRule := authored_rules% rows14
private theorem rows14_references : rows14.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named14_elaborated : elaborateRewrites? rows14 = some named14 := by
  simp [rows14, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows15 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 150).take 10)
private theorem rows15_captured : ((compositionRewrites sources).drop 150).take 10 = rows15 := rfl
def named15 : List ScopedRule := authored_rules% rows15
private theorem rows15_references : rows15.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named15_elaborated : elaborateRewrites? rows15 = some named15 := by
  simp [rows15, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows16 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 160).take 10)
private theorem rows16_captured : ((compositionRewrites sources).drop 160).take 10 = rows16 := rfl
def named16 : List ScopedRule := authored_rules% rows16
private theorem rows16_references : rows16.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named16_elaborated : elaborateRewrites? rows16 = some named16 := by
  simp [rows16, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows17 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 170).take 10)
private theorem rows17_captured : ((compositionRewrites sources).drop 170).take 10 = rows17 := rfl
def named17 : List ScopedRule := authored_rules% rows17
private theorem rows17_references : rows17.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named17_elaborated : elaborateRewrites? rows17 = some named17 := by
  simp [rows17, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows18 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 180).take 10)
private theorem rows18_captured : ((compositionRewrites sources).drop 180).take 10 = rows18 := rfl
def named18 : List ScopedRule := authored_rules% rows18
private theorem rows18_references : rows18.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named18_elaborated : elaborateRewrites? rows18 = some named18 := by
  simp [rows18, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows19 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 190).take 10)
private theorem rows19_captured : ((compositionRewrites sources).drop 190).take 10 = rows19 := rfl
def named19 : List ScopedRule := authored_rules% rows19
private theorem rows19_references : rows19.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named19_elaborated : elaborateRewrites? rows19 = some named19 := by
  simp [rows19, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows20 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 200).take 10)
private theorem rows20_captured : ((compositionRewrites sources).drop 200).take 10 = rows20 := rfl
def named20 : List ScopedRule := authored_rules% rows20
private theorem rows20_references : rows20.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named20_elaborated : elaborateRewrites? rows20 = some named20 := by
  simp [rows20, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows21 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 210).take 10)
private theorem rows21_captured : ((compositionRewrites sources).drop 210).take 10 = rows21 := rfl
def named21 : List ScopedRule := authored_rules% rows21
private theorem rows21_references : rows21.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named21_elaborated : elaborateRewrites? rows21 = some named21 := by
  simp [rows21, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows22 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 220).take 10)
private theorem rows22_captured : ((compositionRewrites sources).drop 220).take 10 = rows22 := rfl
def named22 : List ScopedRule := authored_rules% rows22
private theorem rows22_references : rows22.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named22_elaborated : elaborateRewrites? rows22 = some named22 := by
  simp [rows22, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows23 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 230).take 10)
private theorem rows23_captured : ((compositionRewrites sources).drop 230).take 10 = rows23 := rfl
def named23 : List ScopedRule := authored_rules% rows23
private theorem rows23_references : rows23.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named23_elaborated : elaborateRewrites? rows23 = some named23 := by
  simp [rows23, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows24 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 240).take 10)
private theorem rows24_captured : ((compositionRewrites sources).drop 240).take 10 = rows24 := rfl
def named24 : List ScopedRule := authored_rules% rows24
private theorem rows24_references : rows24.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named24_elaborated : elaborateRewrites? rows24 = some named24 := by
  simp [rows24, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows25 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 250).take 10)
private theorem rows25_captured : ((compositionRewrites sources).drop 250).take 10 = rows25 := rfl
def named25 : List ScopedRule := authored_rules% rows25
private theorem rows25_references : rows25.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named25_elaborated : elaborateRewrites? rows25 = some named25 := by
  simp [rows25, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows26 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 260).take 10)
private theorem rows26_captured : ((compositionRewrites sources).drop 260).take 10 = rows26 := rfl
def named26 : List ScopedRule := authored_rules% rows26
private theorem rows26_references : rows26.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named26_elaborated : elaborateRewrites? rows26 = some named26 := by
  simp [rows26, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows27 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 270).take 10)
private theorem rows27_captured : ((compositionRewrites sources).drop 270).take 10 = rows27 := rfl
def named27 : List ScopedRule := authored_rules% rows27
private theorem rows27_references : rows27.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named27_elaborated : elaborateRewrites? rows27 = some named27 := by
  simp [rows27, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows28 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 280).take 10)
private theorem rows28_captured : ((compositionRewrites sources).drop 280).take 10 = rows28 := rfl
def named28 : List ScopedRule := authored_rules% rows28
private theorem rows28_references : rows28.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named28_elaborated : elaborateRewrites? rows28 = some named28 := by
  simp [rows28, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows29 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 290).take 10)
private theorem rows29_captured : ((compositionRewrites sources).drop 290).take 10 = rows29 := rfl
def named29 : List ScopedRule := authored_rules% rows29
private theorem rows29_references : rows29.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named29_elaborated : elaborateRewrites? rows29 = some named29 := by
  simp [rows29, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows30 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 300).take 10)
private theorem rows30_captured : ((compositionRewrites sources).drop 300).take 10 = rows30 := rfl
def named30 : List ScopedRule := authored_rules% rows30
private theorem rows30_references : rows30.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named30_elaborated : elaborateRewrites? rows30 = some named30 := by
  simp [rows30, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows31 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 310).take 10)
private theorem rows31_captured : ((compositionRewrites sources).drop 310).take 10 = rows31 := rfl
def named31 : List ScopedRule := authored_rules% rows31
private theorem rows31_references : rows31.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named31_elaborated : elaborateRewrites? rows31 = some named31 := by
  simp [rows31, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows32 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 320).take 10)
private theorem rows32_captured : ((compositionRewrites sources).drop 320).take 10 = rows32 := rfl
def named32 : List ScopedRule := authored_rules% rows32
private theorem rows32_references : rows32.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named32_elaborated : elaborateRewrites? rows32 = some named32 := by
  simp [rows32, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows33 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 330).take 10)
private theorem rows33_captured : ((compositionRewrites sources).drop 330).take 10 = rows33 := rfl
def named33 : List ScopedRule := authored_rules% rows33
private theorem rows33_references : rows33.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named33_elaborated : elaborateRewrites? rows33 = some named33 := by
  simp [rows33, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows34 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 340).take 10)
private theorem rows34_captured : ((compositionRewrites sources).drop 340).take 10 = rows34 := rfl
def named34 : List ScopedRule := authored_rules% rows34
private theorem rows34_references : rows34.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named34_elaborated : elaborateRewrites? rows34 = some named34 := by
  simp [rows34, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows35 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 350).take 10)
private theorem rows35_captured : ((compositionRewrites sources).drop 350).take 10 = rows35 := rfl
def named35 : List ScopedRule := authored_rules% rows35
private theorem rows35_references : rows35.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named35_elaborated : elaborateRewrites? rows35 = some named35 := by
  simp [rows35, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows36 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 360).take 10)
private theorem rows36_captured : ((compositionRewrites sources).drop 360).take 10 = rows36 := rfl
def named36 : List ScopedRule := authored_rules% rows36
private theorem rows36_references : rows36.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named36_elaborated : elaborateRewrites? rows36 = some named36 := by
  simp [rows36, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows37 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 370).take 10)
private theorem rows37_captured : ((compositionRewrites sources).drop 370).take 10 = rows37 := rfl
def named37 : List ScopedRule := authored_rules% rows37
private theorem rows37_references : rows37.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named37_elaborated : elaborateRewrites? rows37 = some named37 := by
  simp [rows37, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows38 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 380).take 10)
private theorem rows38_captured : ((compositionRewrites sources).drop 380).take 10 = rows38 := rfl
def named38 : List ScopedRule := authored_rules% rows38
private theorem rows38_references : rows38.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named38_elaborated : elaborateRewrites? rows38 = some named38 := by
  simp [rows38, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows39 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 390).take 10)
private theorem rows39_captured : ((compositionRewrites sources).drop 390).take 10 = rows39 := rfl
def named39 : List ScopedRule := authored_rules% rows39
private theorem rows39_references : rows39.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named39_elaborated : elaborateRewrites? rows39 = some named39 := by
  simp [rows39, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows40 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 400).take 10)
private theorem rows40_captured : ((compositionRewrites sources).drop 400).take 10 = rows40 := rfl
def named40 : List ScopedRule := authored_rules% rows40
private theorem rows40_references : rows40.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named40_elaborated : elaborateRewrites? rows40 = some named40 := by
  simp [rows40, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows41 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 410).take 10)
private theorem rows41_captured : ((compositionRewrites sources).drop 410).take 10 = rows41 := rfl
def named41 : List ScopedRule := authored_rules% rows41
private theorem rows41_references : rows41.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named41_elaborated : elaborateRewrites? rows41 = some named41 := by
  simp [rows41, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows42 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 420).take 10)
private theorem rows42_captured : ((compositionRewrites sources).drop 420).take 10 = rows42 := rfl
def named42 : List ScopedRule := authored_rules% rows42
private theorem rows42_references : rows42.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named42_elaborated : elaborateRewrites? rows42 = some named42 := by
  simp [rows42, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows43 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 430).take 10)
private theorem rows43_captured : ((compositionRewrites sources).drop 430).take 10 = rows43 := rfl
def named43 : List ScopedRule := authored_rules% rows43
private theorem rows43_references : rows43.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named43_elaborated : elaborateRewrites? rows43 = some named43 := by
  simp [rows43, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows44 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 440).take 10)
private theorem rows44_captured : ((compositionRewrites sources).drop 440).take 10 = rows44 := rfl
def named44 : List ScopedRule := authored_rules% rows44
private theorem rows44_references : rows44.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named44_elaborated : elaborateRewrites? rows44 = some named44 := by
  simp [rows44, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows45 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 450).take 10)
private theorem rows45_captured : ((compositionRewrites sources).drop 450).take 10 = rows45 := rfl
def named45 : List ScopedRule := authored_rules% rows45
private theorem rows45_references : rows45.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named45_elaborated : elaborateRewrites? rows45 = some named45 := by
  simp [rows45, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows46 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 460).take 10)
private theorem rows46_captured : ((compositionRewrites sources).drop 460).take 10 = rows46 := rfl
def named46 : List ScopedRule := authored_rules% rows46
private theorem rows46_references : rows46.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named46_elaborated : elaborateRewrites? rows46 = some named46 := by
  simp [rows46, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows47 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 470).take 10)
private theorem rows47_captured : ((compositionRewrites sources).drop 470).take 10 = rows47 := rfl
def named47 : List ScopedRule := authored_rules% rows47
private theorem rows47_references : rows47.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named47_elaborated : elaborateRewrites? rows47 = some named47 := by
  simp [rows47, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows48 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 480).take 10)
private theorem rows48_captured : ((compositionRewrites sources).drop 480).take 10 = rows48 := rfl
def named48 : List ScopedRule := authored_rules% rows48
private theorem rows48_references : rows48.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named48_elaborated : elaborateRewrites? rows48 = some named48 := by
  simp [rows48, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows49 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 490).take 10)
private theorem rows49_captured : ((compositionRewrites sources).drop 490).take 10 = rows49 := rfl
def named49 : List ScopedRule := authored_rules% rows49
private theorem rows49_references : rows49.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named49_elaborated : elaborateRewrites? rows49 = some named49 := by
  simp [rows49, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows50 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 500).take 10)
private theorem rows50_captured : ((compositionRewrites sources).drop 500).take 10 = rows50 := rfl
def named50 : List ScopedRule := authored_rules% rows50
private theorem rows50_references : rows50.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named50_elaborated : elaborateRewrites? rows50 = some named50 := by
  simp [rows50, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows51 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 510).take 10)
private theorem rows51_captured : ((compositionRewrites sources).drop 510).take 10 = rows51 := rfl
def named51 : List ScopedRule := authored_rules% rows51
private theorem rows51_references : rows51.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named51_elaborated : elaborateRewrites? rows51 = some named51 := by
  simp [rows51, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows52 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 520).take 10)
private theorem rows52_captured : ((compositionRewrites sources).drop 520).take 10 = rows52 := rfl
def named52 : List ScopedRule := authored_rules% rows52
private theorem rows52_references : rows52.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named52_elaborated : elaborateRewrites? rows52 = some named52 := by
  simp [rows52, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows53 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 530).take 10)
private theorem rows53_captured : ((compositionRewrites sources).drop 530).take 10 = rows53 := rfl
def named53 : List ScopedRule := authored_rules% rows53
private theorem rows53_references : rows53.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named53_elaborated : elaborateRewrites? rows53 = some named53 := by
  simp [rows53, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows54 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 540).take 10)
private theorem rows54_captured : ((compositionRewrites sources).drop 540).take 10 = rows54 := rfl
def named54 : List ScopedRule := authored_rules% rows54
private theorem rows54_references : rows54.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named54_elaborated : elaborateRewrites? rows54 = some named54 := by
  simp [rows54, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows55 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 550).take 10)
private theorem rows55_captured : ((compositionRewrites sources).drop 550).take 10 = rows55 := rfl
def named55 : List ScopedRule := authored_rules% rows55
private theorem rows55_references : rows55.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named55_elaborated : elaborateRewrites? rows55 = some named55 := by
  simp [rows55, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows56 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 560).take 10)
private theorem rows56_captured : ((compositionRewrites sources).drop 560).take 10 = rows56 := rfl
def named56 : List ScopedRule := authored_rules% rows56
private theorem rows56_references : rows56.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named56_elaborated : elaborateRewrites? rows56 = some named56 := by
  simp [rows56, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows57 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 570).take 10)
private theorem rows57_captured : ((compositionRewrites sources).drop 570).take 10 = rows57 := rfl
def named57 : List ScopedRule := authored_rules% rows57
private theorem rows57_references : rows57.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named57_elaborated : elaborateRewrites? rows57 = some named57 := by
  simp [rows57, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows58 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 580).take 10)
private theorem rows58_captured : ((compositionRewrites sources).drop 580).take 10 = rows58 := rfl
def named58 : List ScopedRule := authored_rules% rows58
private theorem rows58_references : rows58.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named58_elaborated : elaborateRewrites? rows58 = some named58 := by
  simp [rows58, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows59 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 590).take 10)
private theorem rows59_captured : ((compositionRewrites sources).drop 590).take 10 = rows59 := rfl
def named59 : List ScopedRule := authored_rules% rows59
private theorem rows59_references : rows59.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named59_elaborated : elaborateRewrites? rows59 = some named59 := by
  simp [rows59, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows60 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 600).take 10)
private theorem rows60_captured : ((compositionRewrites sources).drop 600).take 10 = rows60 := rfl
def named60 : List ScopedRule := authored_rules% rows60
private theorem rows60_references : rows60.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named60_elaborated : elaborateRewrites? rows60 = some named60 := by
  simp [rows60, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows61 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 610).take 10)
private theorem rows61_captured : ((compositionRewrites sources).drop 610).take 10 = rows61 := rfl
def named61 : List ScopedRule := authored_rules% rows61
private theorem rows61_references : rows61.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named61_elaborated : elaborateRewrites? rows61 = some named61 := by
  simp [rows61, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows62 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 620).take 10)
private theorem rows62_captured : ((compositionRewrites sources).drop 620).take 10 = rows62 := rfl
def named62 : List ScopedRule := authored_rules% rows62
private theorem rows62_references : rows62.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named62_elaborated : elaborateRewrites? rows62 = some named62 := by
  simp [rows62, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows63 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 630).take 10)
private theorem rows63_captured : ((compositionRewrites sources).drop 630).take 10 = rows63 := rfl
def named63 : List ScopedRule := authored_rules% rows63
private theorem rows63_references : rows63.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named63_elaborated : elaborateRewrites? rows63 = some named63 := by
  simp [rows63, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows64 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 640).take 10)
private theorem rows64_captured : ((compositionRewrites sources).drop 640).take 10 = rows64 := rfl
def named64 : List ScopedRule := authored_rules% rows64
private theorem rows64_references : rows64.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named64_elaborated : elaborateRewrites? rows64 = some named64 := by
  simp [rows64, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows65 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 650).take 10)
private theorem rows65_captured : ((compositionRewrites sources).drop 650).take 10 = rows65 := rfl
def named65 : List ScopedRule := authored_rules% rows65
private theorem rows65_references : rows65.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named65_elaborated : elaborateRewrites? rows65 = some named65 := by
  simp [rows65, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows66 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 660).take 10)
private theorem rows66_captured : ((compositionRewrites sources).drop 660).take 10 = rows66 := rfl
def named66 : List ScopedRule := authored_rules% rows66
private theorem rows66_references : rows66.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named66_elaborated : elaborateRewrites? rows66 = some named66 := by
  simp [rows66, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows67 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 670).take 10)
private theorem rows67_captured : ((compositionRewrites sources).drop 670).take 10 = rows67 := rfl
def named67 : List ScopedRule := authored_rules% rows67
private theorem rows67_references : rows67.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named67_elaborated : elaborateRewrites? rows67 = some named67 := by
  simp [rows67, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows68 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 680).take 10)
private theorem rows68_captured : ((compositionRewrites sources).drop 680).take 10 = rows68 := rfl
def named68 : List ScopedRule := authored_rules% rows68
private theorem rows68_references : rows68.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named68_elaborated : elaborateRewrites? rows68 = some named68 := by
  simp [rows68, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows69 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 690).take 10)
private theorem rows69_captured : ((compositionRewrites sources).drop 690).take 10 = rows69 := rfl
def named69 : List ScopedRule := authored_rules% rows69
private theorem rows69_references : rows69.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named69_elaborated : elaborateRewrites? rows69 = some named69 := by
  simp [rows69, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows70 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 700).take 10)
private theorem rows70_captured : ((compositionRewrites sources).drop 700).take 10 = rows70 := rfl
def named70 : List ScopedRule := authored_rules% rows70
private theorem rows70_references : rows70.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named70_elaborated : elaborateRewrites? rows70 = some named70 := by
  simp [rows70, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows71 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 710).take 10)
private theorem rows71_captured : ((compositionRewrites sources).drop 710).take 10 = rows71 := rfl
def named71 : List ScopedRule := authored_rules% rows71
private theorem rows71_references : rows71.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named71_elaborated : elaborateRewrites? rows71 = some named71 := by
  simp [rows71, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows72 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 720).take 10)
private theorem rows72_captured : ((compositionRewrites sources).drop 720).take 10 = rows72 := rfl
def named72 : List ScopedRule := authored_rules% rows72
private theorem rows72_references : rows72.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named72_elaborated : elaborateRewrites? rows72 = some named72 := by
  simp [rows72, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

def rows73 : List Rewrite := authored_rows% (((compositionRewrites sources).drop 730).take 10)
private theorem rows73_captured : ((compositionRewrites sources).drop 730).take 10 = rows73 := rfl
def named73 : List ScopedRule := authored_rules% rows73
private theorem rows73_references : rows73.all (fun row =>
    termSupported (compositionOperators sources) row.head && termsSupported (compositionOperators sources) row.body) = true := by decide +kernel
private theorem named73_elaborated : elaborateRewrites? rows73 = some named73 := by
  simp [rows73, elaborateRewrites?, elaborateRewrite?, elaborateRewriteCandidate?,
    elaborateAtom?, elaborateAtoms?, elaborateTerm?, elaborateTerms?]
  decide +kernel

private theorem rewrites_partition : compositionRewrites sources = rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22 ++ rows23 ++ rows24 ++ rows25 ++ rows26 ++ rows27 ++ rows28 ++ rows29 ++ rows30 ++ rows31 ++ rows32 ++ rows33 ++ rows34 ++ rows35 ++ rows36 ++ rows37 ++ rows38 ++ rows39 ++ rows40 ++ rows41 ++ rows42 ++ rows43 ++ rows44 ++ rows45 ++ rows46 ++ rows47 ++ rows48 ++ rows49 ++ rows50 ++ rows51 ++ rows52 ++ rows53 ++ rows54 ++ rows55 ++ rows56 ++ rows57 ++ rows58 ++ rows59 ++ rows60 ++ rows61 ++ rows62 ++ rows63 ++ rows64 ++ rows65 ++ rows66 ++ rows67 ++ rows68 ++ rows69 ++ rows70 ++ rows71 ++ rows72 ++ rows73 := rfl

/-- Every authored rule identity is retained once in its original occurrence. -/
theorem rewrite_names_unique : (compositionRewriteNames sources).Nodup := by
  certify_distinct_names 35864

theorem source_names_unique : (sources.map Source.name).Nodup := by decide +kernel

theorem source_schemas_valid : sources.all Source.hasValidSchema = true := by decide +kernel

theorem source_equations_empty : sources.all (fun source => source.equations.isEmpty) = true := by decide +kernel

theorem source_references_valid : sources.all (Source.termsValidIn (compositionOperators sources)) = true := by
  apply source_reference_validity _ _ source_equations_empty
  rw [rewrites_partition]
  simp only [List.all_append, rows0_references, rows1_references, rows2_references, rows3_references, rows4_references, rows5_references, rows6_references, rows7_references, rows8_references, rows9_references, rows10_references, rows11_references, rows12_references, rows13_references, rows14_references, rows15_references, rows16_references, rows17_references, rows18_references, rows19_references, rows20_references, rows21_references, rows22_references, rows23_references, rows24_references, rows25_references, rows26_references, rows27_references, rows28_references, rows29_references, rows30_references, rows31_references, rows32_references, rows33_references, rows34_references, rows35_references, rows36_references, rows37_references, rows38_references, rows39_references, rows40_references, rows41_references, rows42_references, rows43_references, rows44_references, rows45_references, rows46_references, rows47_references, rows48_references, rows49_references, rows50_references, rows51_references, rows52_references, rows53_references, rows54_references, rows55_references, rows56_references, rows57_references, rows58_references, rows59_references, rows60_references, rows61_references, rows62_references, rows63_references, rows64_references, rows65_references, rows66_references, rows67_references, rows68_references, rows69_references, rows70_references, rows71_references, rows72_references, rows73_references, Bool.and_self]

/-- The existing closed-source guard, including all operator references. -/
theorem composition_admitted : compositionValid sources = true := by
  simp only [compositionValid, source_names_unique, rewrite_names_unique, source_schemas_valid,
    source_references_valid, decide_true, Bool.and_true]
  rfl

/-- Plain Horn constructors from the existing elaborator, checked below against
all retained source rows. This cache supplies no admission judgment by itself. -/
def namedRules : List ScopedRule := named0 ++ named1 ++ named2 ++ named3 ++ named4 ++ named5 ++ named6 ++ named7 ++ named8 ++ named9 ++ named10 ++ named11 ++ named12 ++ named13 ++ named14 ++ named15 ++ named16 ++ named17 ++ named18 ++ named19 ++ named20 ++ named21 ++ named22 ++ named23 ++ named24 ++ named25 ++ named26 ++ named27 ++ named28 ++ named29 ++ named30 ++ named31 ++ named32 ++ named33 ++ named34 ++ named35 ++ named36 ++ named37 ++ named38 ++ named39 ++ named40 ++ named41 ++ named42 ++ named43 ++ named44 ++ named45 ++ named46 ++ named47 ++ named48 ++ named49 ++ named50 ++ named51 ++ named52 ++ named53 ++ named54 ++ named55 ++ named56 ++ named57 ++ named58 ++ named59 ++ named60 ++ named61 ++ named62 ++ named63 ++ named64 ++ named65 ++ named66 ++ named67 ++ named68 ++ named69 ++ named70 ++ named71 ++ named72 ++ named73

theorem namedRules_elaborated : elaborateRewrites? (compositionRewrites sources) = some namedRules := by
  rw [rewrites_partition]
  simp only [elaborateRewrites_append, named0_elaborated, named1_elaborated, named2_elaborated, named3_elaborated, named4_elaborated, named5_elaborated, named6_elaborated, named7_elaborated, named8_elaborated, named9_elaborated, named10_elaborated, named11_elaborated, named12_elaborated, named13_elaborated, named14_elaborated, named15_elaborated, named16_elaborated, named17_elaborated, named18_elaborated, named19_elaborated, named20_elaborated, named21_elaborated, named22_elaborated, named23_elaborated, named24_elaborated, named25_elaborated, named26_elaborated, named27_elaborated, named28_elaborated, named29_elaborated, named30_elaborated, named31_elaborated, named32_elaborated, named33_elaborated, named34_elaborated, named35_elaborated, named36_elaborated, named37_elaborated, named38_elaborated, named39_elaborated, named40_elaborated, named41_elaborated, named42_elaborated, named43_elaborated, named44_elaborated, named45_elaborated, named46_elaborated, named47_elaborated, named48_elaborated, named49_elaborated, named50_elaborated, named51_elaborated, named52_elaborated, named53_elaborated, named54_elaborated, named55_elaborated, named56_elaborated, named57_elaborated, named58_elaborated, named59_elaborated, named60_elaborated, named61_elaborated, named62_elaborated, named63_elaborated, named64_elaborated, named65_elaborated, named66_elaborated, named67_elaborated, named68_elaborated, named69_elaborated, named70_elaborated, named71_elaborated, named72_elaborated, named73_elaborated]
  rfl

/-- The existing ordered Horn program; definition names and source occurrence
indices retain their complete authored ordering. -/
def program : Program := programOf namedRules

theorem program_elaborated : elaborateProgram? sources = some program := by
  simp only [elaborateProgram?, elaborateComposition?, composition_admitted,
    source_equations_empty, Bool.and_self, ↓reduceIte, namedRules_elaborated]
  rfl

theorem program_preserves_source_names : program.map Rule.name =
    (compositionRewrites sources).map Rewrite.name :=
  elaborateProgram?_preserves_names program_elaborated

theorem source_count : sources.length = 11 := rfl

theorem rule_count : (compositionRewrites sources).length = 731 := rfl

theorem program_count : program.length = 731 := by
  rw [elaborateProgram?_preserves_length program_elaborated, rule_count]

/-! Refusal controls concern the complete existing admission boundaries. -/

/-- Repeating the retained source composition collides with its actual source
identities even though the individual source data remains well formed. -/
theorem repeated_sources_refused : elaborateProgram? (sources ++ sources) = none := by
  have collision : ¬ ((sources ++ sources).map Source.name).Nodup := by decide +kernel
  have invalid : compositionValid (sources ++ sources) = false := by
    simp only [compositionValid, collision, decide_false, Bool.and_false, Bool.false_and]
  simp [elaborateProgram?, elaborateComposition?, invalid]

def malformedProviderBody : Rewrite :=
  { groundProviderSource.rewrites[0]'(by decide +kernel) with
    body := [.atom "not-a-relation-application"] }

/-- Reading an authentic head never admits a malformed body. -/
theorem retained_provider_with_malformed_body_refused :
    elaborateRewrite? malformedProviderBody = none := by decide +kernel

/-- Native variable spelling is outside the authored first-order source
variable convention; it cannot silently acquire a Horn variable identifier. -/
theorem host_variable_refused :
    elaborateTerm? ["?name"] (.atom "$name") = none := by decide +kernel

/-- A singleton list is retained as a list and is refused where the exact
source schema requires the source name to be an atom. -/
theorem list_source_name_refused : decode (.list [.atom "gslt-presentation-v1",
    .list [.atom "GroundRelationsV1"], .list [.atom "signature"],
    .list [.atom "equations"], .list [.atom "rewrites"]]) = none := rfl

end Mettapedia.Languages.MM0.MeTTa.TextualAuthoredSource
