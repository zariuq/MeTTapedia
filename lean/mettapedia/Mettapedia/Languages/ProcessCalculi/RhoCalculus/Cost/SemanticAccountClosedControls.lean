module

public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.SemanticAccountOccurrenceModel

import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.SemanticAccountOccurrenceModel
import all Mettapedia.GSLT.LanguageDef.BindingCollectionEquationFamily
import all Mettapedia.OSLF.Syntax.BindingEqualityCertificates
import all Mettapedia.OSLF.Syntax.SignatureMorphismMetas
import all Mettapedia.GSLT.LanguageDef.Cost.AtomicSignatureInterpretation
import all Mettapedia.OSLF.MeTTaIL.LawNormalTyping
import all Mettapedia.GSLT.LanguageDef.BindingSignature
import all Mettapedia.OSLF.Syntax.EquationalQuotient
import all Mettapedia.OSLF.Syntax.EquationTransport
import all Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefContinuedInteraction
import all Mettapedia.GSLT.LanguageDef.Cost.LiteralSignatureCommitment
import all Mettapedia.GSLT.LanguageDef.Cost.SignatureSyntax
import all Mettapedia.OSLF.MeTTaIL.LawNormalInstantiation
import all Mettapedia.OSLF.MeTTaIL.GeneralPremiseSchemaTyping
import all Mettapedia.GSLT.LanguageDef.WellSorted
import all Mettapedia.OSLF.Syntax.BindingSignature
import all Mettapedia.GSLT.LanguageDef.EquationSemantics
import all Mettapedia.OSLF.Syntax.PositionEnumeration
import all Mettapedia.OSLF.Syntax.ContextualMetavariableAssignment
import all Mettapedia.OSLF.Syntax.IntrinsicScopedOperationalPresheafEquations
import all Mettapedia.OSLF.Syntax.SecondOrderBindingModelRestriction
import all Mettapedia.GSLT.LanguageDef.BindingSignatureOpenReification
import all Mettapedia.OSLF.Syntax.BindingCloneContextComparison
import all Mettapedia.OSLF.MeTTaIL.PatternCode
import all Mettapedia.OSLF.MeTTaIL.LawNormalMatching
import all Mettapedia.GSLT.LanguageDef.WellSortedChecker
import all Mettapedia.OSLF.MeTTaIL.ReferenceStepAgreement
import all Mettapedia.GSLT.LanguageDef.StructuralCategory
import all Mettapedia.OSLF.MeTTaIL.ScopedPattern
import all Mettapedia.OSLF.MeTTaIL.ContextualStep
import all Mettapedia.OSLF.MeTTaIL.DerivedContexts
import all Mettapedia.GSLT.LanguageDef.WellSortedClosing
import all Mettapedia.GSLT.LanguageDef.WellSortedOpening
import all Mettapedia.OSLF.MeTTaIL.ClosingRepresentation
import all Mathlib.Data.List.Sort
import all Mathlib.Data.Nat.Pairing
import all Mathlib.Data.Nat.Sqrt
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Finset.Basic
import all Mathlib.Data.Finset.Empty
import all Mathlib.Data.Finset.Insert
import all Mathlib.Data.Finset.Sort
import all Mathlib.Data.Finset.Card
import all Mathlib.Data.Finset.Fold
import all Mathlib.Data.Finset.Image
import all Mathlib.Data.Finset.Lattice.Fold
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Multiset.Basic
import all Mathlib.Data.Multiset.Sort
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.List.Nodup
import all Mathlib.Data.List.Dedup
import all Mathlib.Data.List.Perm.Basic
public section

/-!
# Closed generated processes with observable occurrence accounts

An actual closed generated output supplies a process occurrence. Signing it
by the unit leaves its observation unchanged; committing an actual key adds
one ordered account atom. Semantic Mark keeps the chronological order of two
different atoms. These are native account observations, not purse authority
or executable funding claims.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.SemanticAccountClosedControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.FreeBindingTerms
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.BindingSyntax
open Mettapedia.GSLT.LanguageDef.Cost
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefContinuedInteraction
open SemanticAccountOccurrenceModel
open _root_.CategoryTheory

def baseZero : Term (signatureOf language) [] baseSort :=
  CollectionEquationFamily.nullary (GeneratedCollectionEquationModel.unitRule .base)
    (GeneratedCollectionEquationModel.unit_member .base) rfl

def wrappedZero : Term (signatureOf language) [] wrappedSort :=
  CollectionEquationFamily.nullary (GeneratedCollectionEquationModel.unitRule .wrapped)
    (GeneratedCollectionEquationModel.unit_member .wrapped) rfl

theorem quote_shape : (costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[2]).params =
    [.simple "p" baseSort] := by
  decide +kernel

theorem output_shape : (costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[4]).params =
    [.simple "n" (.base (costBaseSortName "Name")), .simple "q" wrappedSort] := by
  decide +kernel

private theorem quote_not_bare :
    ¬ WellSorted.UsesBareCollection (costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[2]) := by
  simp [WellSorted.UsesBareCollection, GrammarRule.bareParams_cons_iff, quote_shape, baseSort]

private theorem output_not_bare :
    ¬ WellSorted.UsesBareCollection (costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[4]) := by
  simp [WellSorted.UsesBareCollection, GrammarRule.bareParams_cons_iff, output_shape]

def quotedZero : Term (signatureOf language) [] (.base (costBaseSortName "Name")) :=
  .op (.constructor (costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[2]) (by decide +kernel)
    quote_not_bare
    (by rw [quote_shape]
        exact .cons (.simple _ _) .nil)) (.cons baseZero .nil)

/-- The real generated output uses a wrapped continuation payload. -/
def outputOperator : (signatureOf language).Op baseSort :=
  .constructor (costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[4]) (by decide +kernel)
    output_not_bare
    (by rw [output_shape]
        exact .cons (.simple _ _) (.cons (.simple _ _) .nil))

def outputArguments : Args (signatureOf language) ((signatureOf language).arity outputOperator) [] :=
  .cons quotedZero (.cons wrappedZero .nil)

def output : Term (signatureOf language) [] baseSort := .op outputOperator outputArguments

def firstSignature : Term (signatureOf language) [] signatureSort :=
  AtomicSignatureValuation.commit (by decide +kernel)
    (AtomicSignatureValuation.leaf (by decide +kernel))

def secondSignature : Term (signatureOf language) [] signatureSort :=
  AtomicSignatureValuation.commit (by decide +kernel)
    (AtomicSignatureValuation.branch (by decide +kernel)
      (AtomicSignatureValuation.leaf (by decide +kernel))
      (AtomicSignatureValuation.leaf (by decide +kernel)))

def returned : Term signature [] wrappedSort :=
  .op (.inl apparatus.signed) (.cons (SemanticAccountSignature.embedOriginal output)
    (.cons (.op (.inl apparatus.unit) .nil) .nil))

def signedFirst : Term signature [] wrappedSort :=
  .op (.inl apparatus.signed) (.cons (SemanticAccountSignature.embedOriginal output)
    (.cons (SemanticAccountSignature.embedOriginal firstSignature) .nil))

def marked (account : Term (signatureOf language) [] signatureSort)
    (body : Term signature [] wrappedSort) : Term signature [] wrappedSort :=
  SemanticAccountSignature.mark (SemanticAccountSignature.embedOriginal account) body

def emptyAssignment (sort : TypeExpr) (position : Var [] sort) : Valuation.Value Base sort :=
  nomatch position

abbrev observe {sort : TypeExpr} (term : Term signature [] sort) : Valuation.Value Base sort :=
  read (BindingCloneFoldSubstitution.interpret algebra term) emptyAssignment

theorem first_observation : observe (SemanticAccountSignature.embedOriginal firstSignature) = firstAtom := by exact Eq.refl _

theorem second_observation : observe (SemanticAccountSignature.embedOriginal secondSignature) = secondAtom := by exact Eq.refl _

theorem marked_observation (account : Term (signatureOf language) [] signatureSort)
    (body : Term signature [] wrappedSort) :
    observe (marked account body) = prependWord
      (observe (SemanticAccountSignature.embedOriginal account)) (observe body) :=
  SemanticAccountValuation.read_mark constructors signatureSort wrappedSort markMeaning
    (SemanticAccountSignature.embedOriginal account) body emptyAssignment

theorem output_meaning {arity : List (List TypeExpr × TypeExpr)}
    (member : costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[4] ∈ language.terms)
    (ordinary : ¬WellSorted.UsesBareCollection (costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[4]))
    (scopes : ParameterScopes (costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[4]).params arity)
    (values : Valuation.Family language Base arity) :
    constructors.ordinary (costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[4])
      member ordinary scopes values = (show Base (costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[4]).category
        from by change Occurrences; exact seed) := by
  have notLeaf : costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[4] ≠ costKeyLeafConstructor := by
    decide +kernel
  have notBranch : costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[4] ≠ costKeyBranchConstructor := by
    decide +kernel
  have notUnit : costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[4] ≠ costSignatureUnitConstructor := by
    decide +kernel
  have notProduct : costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[4] ≠ costSignatureProductConstructor := by
    decide +kernel
  have notCommit : costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[4] ≠ costSignatureCommitConstructor := by
    decide +kernel
  have notSigned : costBaseConstructor rhoCIGSLT.cut rhoCalc.terms[4] ≠ costSignedConstructor "Proc" := by
    decide +kernel
  simp only [constructors, AtomicSignatureValuation.constructors, dite_eq_right notLeaf,
    dite_eq_right notBranch, dite_eq_right notUnit, dite_eq_right notProduct, dite_eq_right notCommit,
    remaining, dite_eq_right notSigned]
  change @Eq Occurrences _ _
  exact (dite_eq_left rfl).trans rfl

theorem output_observation : observe (SemanticAccountSignature.embedOriginal output) = seed := by
  let inputs := SemanticAccountValuation.toOriginalFamily signatureSort wrappedSort
    ((signatureOf language).arity outputOperator)
    ((SemanticAccountValuation.model constructors signatureSort wrappedSort markMeaning).tupleArgs
      (SecondOrderContext.toAmbientArgs ⟨[]⟩
        (foldArgs algebra.toRaw (embedArgs outputArguments))) PUnit (𝟙 _)
          (fun type position => TypeCat.ofHom (fun _ => emptyAssignment type position)) PUnit.unit)
  exact output_meaning (by decide +kernel)
    output_not_bare
    (by rw [output_shape]; exact .cons (.simple _ _) (.cons (.simple _ _) .nil)) inputs

theorem closed_return : observe returned = seed := by
  have signed := signed_value
    (BindingCloneFoldSubstitution.interpret algebra (SemanticAccountSignature.embedOriginal output))
    unitElement PUnit (𝟙 _) (fun type position => TypeCat.ofHom (fun _ => emptyAssignment type position))
    PUnit.unit
  change observe returned = prependWord 1
    (observe (SemanticAccountSignature.embedOriginal output)) at signed
  exact signed.trans ((congrArg (prependWord 1) output_observation).trans (prefix_one seed))

theorem closed_signed : observe signedFirst = prependWord firstAtom seed := by
  have signed := signed_value
    (BindingCloneFoldSubstitution.interpret algebra (SemanticAccountSignature.embedOriginal output))
    (BindingCloneFoldSubstitution.interpret algebra (SemanticAccountSignature.embedOriginal firstSignature))
    PUnit (𝟙 _) (fun type position => TypeCat.ofHom (fun _ => emptyAssignment type position)) PUnit.unit
  change observe signedFirst = prependWord firstAtom
    (observe (SemanticAccountSignature.embedOriginal output)) at signed
  exact signed.trans (congrArg (prependWord firstAtom) output_observation)

theorem closed_signed_nontrivial : observe signedFirst ≠ observe returned := by
  rw [closed_signed, closed_return]
  exact prefix_nontrivial

theorem closed_two_atoms :
    observe (marked firstSignature (marked secondSignature returned)) =
      prependWord firstAtom (prependWord secondAtom seed) := by
  rw [marked_observation, marked_observation, first_observation, second_observation, closed_return]

theorem closed_order_matters :
    observe (marked firstSignature (marked secondSignature returned)) ≠
      observe (marked secondSignature (marked firstSignature returned)) := by
  rw [marked_observation, marked_observation, marked_observation, marked_observation,
    first_observation, second_observation, closed_return]
  exact prefix_order_matters

theorem closed_unit_identity :
    observe (marked (AtomicSignatureValuation.unit (by decide +kernel)) signedFirst) = observe signedFirst := by
  rw [marked_observation]
  change prependWord 1 (observe signedFirst) = observe signedFirst
  exact prefix_one _

end Mettapedia.Languages.ProcessCalculi.RhoCalculus.Cost.SemanticAccountClosedControls

end
