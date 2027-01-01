module

public import Mettapedia.GSLT.Corpus.Pi
public import Mettapedia.GSLT.Corpus.CCS
public import Mettapedia.GSLT.Corpus.AmbientComm
public import Mettapedia.GSLT.Corpus.AmbientNu
public import Mettapedia.GSLT.Corpus.Rho
public import Mettapedia.GSLT.LanguageDef.BagNormalFormEquivalence
public import Mettapedia.GSLT.LanguageDef.Interaction.Fire
public import Mettapedia.GSLT.LanguageDef.SortedStep
public import Mettapedia.GSLT.LanguageDef.WellSortedOccurrenceReplacement
-- Kernel evaluation of the bag normal form sorts with List.mergeSort and Mathlib's list sort bodies.
import all Init.Data.List.Sort.Basic
import all Mathlib.Data.List.Sort

/-! # A collection representative can hide a labelled equation move

Restriction of the inactive process is the inactive process in π, CCS
and the ambient presentations. Reading this ground equation backwards
can act on an explicit unit that disappears when a parallel bag is
normalized. The control keeps the rule name, direction and one move.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.CollectionQuotientSearch.Restrictions

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ContextualStep Mettapedia.OSLF.MeTTaIL.Match
open LanguageDef.EquationSemantics
open LanguageDef (mem_subtermsOf_fill subtermsOf)

def restrictionNil (nu unit : String) : Equation :=
  ⟨"RestrictionNil@0", [], [], .apply nu [.lambda none (.apply unit [])], .apply unit [], none⟩

theorem authored :
    restrictionNil "PiNu" "PiNil" ∈ Corpus.pi.equations ∧
    restrictionNil "CNu" "CNil" ∈ Corpus.ccs.equations ∧
    restrictionNil "ANu" "AZero" ∈ Corpus.ambientComm.equations ∧
    restrictionNil "ANu" "AZero" ∈ Corpus.ambientNu.equations := by decide +kernel

/-- The contextual converse of a ground equation. A single occurrence
of its right side is replaced by its left side in the same context. -/
def converse (row : Equation) (source target : Pattern) : Prop :=
  ∃ context : OneHoleContext, context.fill row.right = source ∧ context.fill row.left = target

/-- These replacements really are equation moves of the source language. -/
theorem equation_step {language : LanguageDef.Source} {nu unit : String}
    (present : restrictionNil nu unit ∈ language.equations) (base : BasePremiseEvaluator)
    {s t : Pattern} (move : converse (restrictionNil nu unit) s t) : EquationContextStep base language s t := by
  obtain ⟨c, rfl, rfl⟩ := move
  apply EquationContextStep.inContext c
  apply Or.inl
  refine ⟨0, EquationInstanceAt.reverse (initialBindings := []) (finalBindings := []) present rfl ?_ (.nil _) ?_
    (keepsPlace_of_closed rfl (by simp [restrictionNil, Pattern.freeFvarNames])
      (by simp [restrictionNil, Pattern.freeFvarNames]))⟩
  · simp [restrictionNil, matchPattern, matchArgs]
  · simp [restrictionNil, applyBindings]

protected def atom : Pattern := .fvar "P"
open Mettapedia.GSLT.Compilation.CollectionQuotientSearch.Restrictions (atom)
protected def withUnit (unit : String) : Pattern := .collection .hashBag [atom, .apply unit []] none
open Mettapedia.GSLT.Compilation.CollectionQuotientSearch.Restrictions (withUnit)

theorem hidden_move (nu unit : String) :
    let row := restrictionNil nu unit
    let normalize := LanguageDef.BagNormalForm.normalForm (some unit)
    (∃ t, converse row (withUnit unit) t ∧ normalize t ≠ normalize (withUnit unit)) ∧
      ∀ t, ¬ converse row (normalize (withUnit unit)) t := by
  dsimp only
  let context := OneHoleContext.collection .hashBag [atom] .hole [] none
  have collapses : LanguageDef.BagNormalForm.normalForm (some unit) (withUnit unit) = atom := by
    simp [withUnit, atom, LanguageDef.BagNormalForm.normalForm, LanguageDef.BagNormalForm.normalFormList,
      LanguageDef.BagNormalForm.normalizeBag, LanguageDef.BagNormalForm.bagContents,
      LanguageDef.BagNormalForm.splice, LanguageDef.BagNormalForm.collapse,
      Mettapedia.OSLF.MeTTaIL.PatternCode.sortPatterns]
  refine ⟨⟨context.fill (restrictionNil nu unit).left, ⟨context, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [collapses]
    have node : LanguageDef.BagNormalForm.IsBagNode
        (LanguageDef.BagNormalForm.normalForm (some unit) (context.fill (restrictionNil nu unit).left)) := by
      simp only [context, OneHoleContext.fill, restrictionNil,
        LanguageDef.BagNormalForm.normalForm, ite_eq_left, and_self]
      apply LanguageDef.BagNormalForm.normalizeBag_isBagNode_of_length
      simp [atom, LanguageDef.BagNormalForm.normalForm, LanguageDef.BagNormalForm.normalFormList,
        LanguageDef.BagNormalForm.bagContents, LanguageDef.BagNormalForm.splice]
    obtain ⟨contents, eq⟩ := node
    rw [eq]; simp [atom]
  · rw [collapses]
    rintro _ ⟨c, source, _⟩
    have member := mem_subtermsOf_fill c (restrictionNil nu unit).right
    rw [source] at member
    simp [restrictionNil, atom, subtermsOf] at member

/-- Every restriction/unit presentation above fails the local lifting
condition for this exact labelled converse, even if a search is allowed
any number of successor representatives to choose from. -/
theorem no_converse_lift (nu unit : String) :
    let row := restrictionNil nu unit
    let nf := LanguageDef.BagNormalForm.normalForm (some unit)
    ¬ ∀ s t, converse row s t → ∃ u, converse row (nf s) u ∧ nf u = nf t := by
  dsimp only
  intro lift
  obtain ⟨⟨t, edge, _⟩, stuck⟩ := hidden_move nu unit
  obtain ⟨u, rep, _⟩ := lift _ t edge
  exact stuck u rep

namespace Pi

open LanguageDef.WellSorted LanguageDef.SortedRewriting

protected def proc : TypeExpr := .base "Proc"
open Mettapedia.GSLT.Compilation.CollectionQuotientSearch.Restrictions.Pi (proc)
protected def row := restrictionNil "PiNu" "PiNil"
open Mettapedia.GSLT.Compilation.CollectionQuotientSearch.Restrictions.Pi (row)
protected def message : Pattern := .apply "PiNu" [.lambda none (.apply "PiOut" [.bvar 0, .bvar 0])]
open Mettapedia.GSLT.Compilation.CollectionQuotientSearch.Restrictions.Pi (message)
protected def place : OneHoleContext := .collection .hashBag [message] .hole [] none
open Mettapedia.GSLT.Compilation.CollectionQuotientSearch.Restrictions.Pi (place)

/-- At a well-sorted closed π process, the backwards restriction equation
really is an enabled equation move at a Proc-typed place. Normalizing the
bag first removes its only occurrence of the redex. -/
theorem closed_typed_obstruction (base : BasePremiseEvaluator) :
    OpenPatternWellSorted Corpus.pi FreeTypeContext.empty [] proc (place.fill row.right) ∧
    SortedEquationContextStep base Corpus.pi [] proc (place.fill row.right) (place.fill row.left) ∧
    LanguageDef.BagNormalForm.normalForm (some "PiNil") (place.fill row.right) = message ∧
    LanguageDef.BagNormalForm.normalForm (some "PiNil") (place.fill row.left) ≠ message ∧
    ∀ t, ¬ converse row message t := by
  refine ⟨checkOpenPatternWellSorted_sound (by decide +kernel), ?_, by decide +kernel, ?_, ?_⟩
  · apply SortedEquationContextStep.inContext place (holeBound := []) (holeType := proc)
    · apply TypedAt.collectionConstructor (rule := Corpus.pi.terms[1]'(by decide +kernel))
        (parameter := "ps") (element := proc)
      · exact List.getElem_mem _
      · decide +kernel
      · exact checkElementsHaveType_sound (by decide +kernel)
      · exact .here (checkHasType_sound (by decide +kernel))
    · exact representationCompatible_apply _ _ _ _
    · apply Or.inl
      refine ⟨0, SortedEquationInstanceAt.oriented (equation := row) (orientation := .reverse)
        (scope := BinderScope.empty) (initialBindings := []) (finalBindings := []) authored.1 rfl
        (checkOpenPatternWellSorted_sound (by decide +kernel)) (by decide +kernel) (.nil _)
        (ruleTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
        (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩
  · have wrapped : LanguageDef.BagNormalForm.IsBagNode
        (LanguageDef.BagNormalForm.normalForm (some "PiNil") (place.fill row.left)) := by
      apply LanguageDef.BagNormalForm.normalizeBag_isBagNode_of_length
      decide +kernel
    obtain ⟨xs, eq⟩ := wrapped
    rw [eq]; simp [message]
  · rintro _ ⟨c, source, _⟩
    have member := mem_subtermsOf_fill c row.right
    rw [source] at member
    exact (by decide +kernel : row.right ∉ subtermsOf message) member

/-- Inverting the actual matcher at every possible hole in the
representative excludes the row in both directions, independently of
any choice of premises, substitutions, or one-hole context. -/
theorem representative_has_no_match (c : OneHoleContext) (redex : Pattern)
    (decomposition : c.fill redex = message) :
    matchPattern row.right redex = [] ∧ matchPattern row.left redex = [] := by
  have all : (subtermsOf message).all
      (fun p => (matchPattern row.right p).isEmpty && (matchPattern row.left p).isEmpty) = true :=
    by decide +kernel
  have occurs := mem_subtermsOf_fill c redex
  rw [decomposition] at occurs
  simpa using (List.all_eq_true.mp all) redex occurs

end Pi

/-- On closed ρ names, bag normalization alone distinguishes the two
ends of the authored quote/drop equation. -/
theorem rho_quoteDrop_gap (base : BasePremiseEvaluator) :
    let name : Pattern := .apply "NQuote" [.apply "PZero" []]
    let shell : Pattern := .apply "NQuote" [.apply "PDrop" [name]]
    EquationInstanceAt base Corpus.rho 0 shell name ∧
      LanguageDef.BagNormalForm.normalForm (some "PZero") shell ≠
        LanguageDef.BagNormalForm.normalForm (some "PZero") name := by
  let row := Corpus.rho.equations[0]'(by decide +kernel)
  constructor
  · apply EquationInstanceAt.forward (equation := row)
      (initialBindings := [("N", .apply "NQuote" [.apply "PZero" []])])
      (finalBindings := [("N", .apply "NQuote" [.apply "PZero" []])]) (plain := by decide +kernel)
    · exact List.getElem_mem _
    · decide +kernel
    · decide +kernel
    · exact .nil _
    · decide +kernel
  · decide +kernel

end Mettapedia.GSLT.Compilation.CollectionQuotientSearch.Restrictions
