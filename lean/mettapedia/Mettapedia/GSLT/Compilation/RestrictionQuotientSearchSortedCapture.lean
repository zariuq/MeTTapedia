module

public import Mettapedia.GSLT.Compilation.RestrictionQuotientSearchControls
public import Mettapedia.GSLT.LanguageDef.Interaction.Fire
public import Mettapedia.GSLT.LanguageDef.RestrictionBlocks.Extensions
public import Mettapedia.GSLT.LanguageDef.BagNormalFormEquivalence

/-! # The sorted verdict on the closed π capture

The necessary tests for an authored equation retain the actual matcher,
the scope-aware result builder of its reading, and both orientations.
Presentation-derived bag steps preserve the independent bag normal form.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace Mettapedia.GSLT.Compilation.RestrictionQuotientSearch.SortedCapture

open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.ContextualStep Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule Orientation)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (matchRule ruleReduct?)
open LanguageDef.EquationSemantics LanguageDef.WellSorted
open LanguageDef (subtermsOf mem_subtermsOf_fill)
open Uniform.TypedEquationsPiCalculus (piDeclaredCanonical)
open Controls (restrict outside captured bag out)

def candidates (L : LanguageDef.Source) (permitted : Equation → Orientation → Bool) (s : Pattern) : List Pattern :=
  L.equations.flatMap fun e =>
    [.forward,.reverse].flatMap fun dir =>
      let rule := orientedRule e dir
      if readsRaw e then
        if permitted e dir then (matchPattern rule.left s).map (applyBindingsForRule L rule) else []
      else (matchRule rule s).filterMap (ruleReduct? rule)

theorem sorted_instance_listed {L : LanguageDef.Source} {bound : List TypeExpr} {type : TypeExpr}
    {permitted : Equation → Orientation → Bool}
    (empty : ∀ e ∈ L.equations, e.premises = []) {s t : Pattern}
    (allowed : ∀ e ∈ L.equations, ∀ dir scope A,
      LanguageDef.SortedRewriting.RuleTyping L (orientedRule e dir) scope A → permitted e dir = true)
    (h : SortedEquationInstance base L bound type s t) : t ∈ candidates L permitted s := by
  obtain ⟨n, h⟩ := h
  cases h with
  | oriented member raw _object matched premises typed _bindings _spliced applied =>
    rename_i e dir _scope initial final
    rw [empty _ member] at premises
    cases premises
    apply List.mem_flatMap.mpr
    refine ⟨e, member, List.mem_flatMap.mpr ⟨dir, by cases dir <;> simp, ?_⟩⟩
    simp only [raw, allowed e member dir _ _ typed, ite_true]
    exact List.mem_map.mpr ⟨_, matched, applied⟩
  | declared member raw _prem _specIs _object matched _typed _bindings _spliced applied =>
    rename_i e dir _scope _spec bs
    apply List.mem_flatMap.mpr
    refine ⟨e, member, List.mem_flatMap.mpr ⟨dir, by cases dir <;> simp, ?_⟩⟩
    simp only [raw, Bool.false_eq_true, ite_false]
    exact List.mem_filterMap.mpr ⟨bs, matched, applied⟩

/-- If the context places a different result at its hole, its source
and target subterms are among the respective finite lists. -/
def permitted (e : Equation) : Orientation → Bool
  | .forward => true
  | .reverse => e.name != "ScopeExtrusion@0"

private theorem typed_permitted : ∀ e ∈ piDeclaredCanonical.equations, ∀ dir scope A,
    LanguageDef.SortedRewriting.RuleTyping piDeclaredCanonical (orientedRule e dir) scope A →
      permitted e dir = true := by
  intro e member dir scope A typed
  cases dir with
  | forward => rfl
  | reverse =>
    by_contra rejected
    have label : e.name = "ScopeExtrusion@0" := by simpa [permitted] using rejected
    let extrusion := piDeclaredCanonical.equations[2]'(by decide +kernel)
    have unique : ∀ row ∈ piDeclaredCanonical.equations, row.name = "ScopeExtrusion@0" →
        row = extrusion := by decide +kernel
    obtain rfl := unique e member label
    have sort := Uniform.EquationSorts.orientationSorts_complete (by decide_cbv)
      (collectionChoiceDeterministic_of_check (by decide_cbv)) (by decide_cbv) (by decide_cbv) (by decide_cbv) typed
    have none : Uniform.EquationSorts.orientationSorts piDeclaredCanonical extrusion .reverse = [] := by decide_cbv
    rw [none] at sort
    cases sort

def disjointChanges (s t : Pattern) : Bool :=
  (subtermsOf s).all fun x => (candidates piDeclaredCanonical permitted x).all fun y =>
    y == x || !(subtermsOf t).contains y

def original := restrict outside
def bad := restrict captured

theorem authored_changes_excluded :
    disjointChanges original bad = true ∧
    disjointChanges bad original = true := by decide_cbv

private theorem no_authored_at {s t : Pattern} {redex result : Pattern}
    {bound : List TypeExpr} {type : TypeExpr} (c : OneHoleContext)
    (start : c.fill redex = s) (finish : c.fill result = t) (different : s ≠ t)
    (separated : disjointChanges s t = true)
    (instance_ : SortedEquationInstance base piDeclaredCanonical bound type redex result) : False := by
  have left := mem_subtermsOf_fill c redex
  have right := mem_subtermsOf_fill c result
  rw [start] at left
  rw [finish] at right
  have excluded := List.all_eq_true.mp (List.all_eq_true.mp separated redex left) result
    (sorted_instance_listed (by decide +kernel) typed_permitted instance_)
  have equal : result = redex := by simpa [right] using excluded
  exact different (start.symm.trans ((congrArg c.fill equal.symm).trans finish))

private abbrev bagLanguage := {piDeclaredCanonical with equations := []}

private theorem onlyBag : LanguageDef.BagNormalForm.BagTheory bagLanguage
    (bagLanguage.terms[1]'(by decide +kernel)) (some "PiNil") :=
  LanguageDef.BagNormalForm.bagTheory_of_check (by decide +kernel)

def bagNF := LanguageDef.BagNormalForm.normalForm (some "PiNil")

theorem different_bag_forms : bagNF original ≠ bagNF bad := by
  have node : LanguageDef.BagNormalForm.IsBagNode (bagNF outside) := by
    apply LanguageDef.BagNormalForm.normalizeBag_isBagNode_of_length
    decide +kernel
  obtain ⟨xs, isBag⟩ := node
  change LanguageDef.BagNormalForm.normalForm (some "PiNil") (restrict outside) ≠
    LanguageDef.BagNormalForm.normalForm (some "PiNil") (restrict captured)
  change LanguageDef.BagNormalForm.normalForm (some "PiNil") outside = .collection .hashBag xs none at isBag
  simp only [restrict, captured, LanguageDef.BagNormalForm.normalForm, LanguageDef.BagNormalForm.normalFormList,
    isBag]
  simp

private theorem no_sorted_equation {s t : Pattern} (separated : disjointChanges s t = true)
    (different : bagNF s ≠ bagNF t) :
    ¬ SortedEquationContextStep base piDeclaredCanonical [] (.base "Proc") s t := by
  rintro ⟨c, _, _, instance_ | derived⟩
  · exact no_authored_at c rfl rfl (fun eq => different (congrArg bagNF eq)) separated instance_
  · apply different
    apply LanguageDef.BagNormalForm.normalForm_fill_congr
    apply LanguageDef.BagNormalForm.normalForm_derived (onlyBag.asBare rfl)
    apply LanguageDef.RestrictionBlocks.derived_mono (first := piDeclaredCanonical)
      (show piDeclaredCanonical.terms ⊆ bagLanguage.terms by rfl)
    exact derivedInstance_of_sorted derived

theorem no_equation_either_way :
    ¬ SortedEquationContextStep base piDeclaredCanonical [] (.base "Proc") original bad ∧
    ¬ SortedEquationContextStep base piDeclaredCanonical [] (.base "Proc") bad original :=
  ⟨no_sorted_equation authored_changes_excluded.1 different_bag_forms,
   no_sorted_equation authored_changes_excluded.2 (Ne.symm different_bag_forms)⟩

def sourceObject : LanguageDef.SortedRewriting.ObjectTerm piDeclaredCanonical [] (.base "Proc") :=
  ⟨original, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

def capturedObject : LanguageDef.SortedRewriting.ObjectTerm piDeclaredCanonical [] (.base "Proc") :=
  ⟨bad, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

/-- The closed capture has no single sorted object move of any kind.
This includes rewrites and typed equation steps in either direction. -/
theorem no_capture_move :
    ¬ Uniform.TypedEquations.ObjectMove Mettapedia.OSLF.MeTTaIL.Engine.RelationEnv.empty
      piDeclaredCanonical [] (.base "Proc") sourceObject capturedObject := by
  rintro (reaction | equation | converse)
  · have raw := LanguageDef.SortedRewriting.step_of_sortedStep reaction
    have sameLayers (n : Nat) : rewriteAt base piDeclaredCanonical n = rewriteAt base Corpus.pi n :=
      rewriteAt_layers (L := piDeclaredCanonical) (K := Corpus.pi) (fun _ _ => rfl) n
    have listed := (Pi.raw_enumeration original bad).mpr ((step_of_layers sameLayers _ _).mp raw)
    exact (by decide +kernel : bad ∉ Mettapedia.OSLF.NativeTypes.GeneratedLogic.PiPartners.rawSuccessors original) listed
  · exact no_equation_either_way.1 equation
  · exact no_equation_either_way.2 converse

def safe := restrict (restrict (bag [out (.bvar 0), out (.bvar 1)]))

def safeObject : LanguageDef.SortedRewriting.ObjectTerm piDeclaredCanonical [] (.base "Proc") :=
  ⟨safe, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

/-- The same extrusion succeeds at its declared place, with the outer
channel weakened to index one. -/
theorem lawful_sorted_move :
    SortedEquationContextStep base piDeclaredCanonical [] (.base "Proc") original safe := by
  let row := piDeclaredCanonical.equations[2]'(by decide +kernel)
  let bs : Bindings := [("rest",bag [out (.bvar 0)]),("P",out (.bvar 0))]
  let inner := restrict (bag [out (.bvar 0), out (.bvar 1)])
  have generated : SortedEquationInstance base piDeclaredCanonical [.base "Name"] (.base "Proc")
      outside inner := by
    refine ⟨0, SortedEquationInstanceAt.oriented (equation := row) (orientation := .forward)
      (scope := LanguageDef.EquationSortInference.orientationScope piDeclaredCanonical row .forward (.base "Proc"))
      (initialBindings := bs) (finalBindings := bs) (List.getElem_mem _) (by decide_cbv)
      (checkOpenPatternWellSorted_sound (by decide +kernel)) (by decide_cbv) (.nil _)
      (LanguageDef.SortedRewriting.ruleTyping_of_check (by decide_cbv))
      (LanguageDef.SortedRewriting.sortedBindings_of_check (by decide_cbv))
      (LanguageDef.SortedRewriting.restsSpliced_of_check (by decide_cbv)) (by decide_cbv)⟩
  apply SortedEquationContextStep.inContext (.apply "PiNu" [] (.lambda none .hole) [])
    (redex := outside) (contractum := inner) (holeBound := [.base "Name"]) (holeType := .base "Proc")
  · apply TypedAt.application (rule := piDeclaredCanonical.terms[4]'(by decide +kernel))
      (beforeParams := []) (afterParams := [])
      (parameter := .abstractionNamed none "body" (.arrow (.base "Name") (.base "Proc")))
      (expected := .arrow (.base "Name") (.base "Proc"))
    · exact List.getElem_mem _
    · rw [← usesBareCollection?_eq_true_iff]; decide +kernel
    · exact checkArgumentsHaveTypes_sound_of (fun _ _ _ h => checkHasType_sound h) (by decide +kernel)
    · decide +kernel
    · rfl
    · rfl
    · exact .lambda (.here (checkHasType_sound (by decide +kernel)))
  · exact representationCompatible_of_not_binder inner (fun _ _ h => Pattern.noConfusion h)
      (fun _ _ _ h => Pattern.noConfusion h)
  · exact .inl generated

open Uniform.DemandTransformation (Moves)
open Uniform.EquationRules (moves placeRow clausesOf)
open Uniform.DemandRules (premiseRelations)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)

/-- On the emitted program the intended result is reachable by one
move, and the captured spelling is absent from the one-move relation. -/
theorem compiled_verdict :
    ∃ program, clausesOf piDeclaredCanonical [] = .ok program ∧
      Moves (premiseRelations RelationEnv.empty piDeclaredCanonical) program moves
        (placeRow [] (.base "Proc") original) (placeRow [] (.base "Proc") safe) ∧
      ¬ Moves (premiseRelations RelationEnv.empty piDeclaredCanonical) program moves
        (placeRow [] (.base "Proc") original) (placeRow [] (.base "Proc") bad) := by
  obtain ⟨program, emitted, _, compiled⟩ := Uniform.TypedEquationsPiCalculus.pi_compiledGSLT
  obtain ⟨move, _⟩ := compiled LanguageDef.SortedRewriting.nil_mem_collectionFreeContexts_empty
  refine ⟨program, emitted, (move sourceObject _).mpr ⟨safeObject, rfl, .inr (.inl lawful_sorted_move)⟩, ?_⟩
  intro capturedMove
  obtain ⟨actual, eq, fired⟩ := (move sourceObject _).mp capturedMove
  have same : capturedObject = actual := Subtype.ext (Uniform.EquationRules.placeRow_inj eq).2.2
  exact no_capture_move (same.symm ▸ fired)

end Mettapedia.GSLT.Compilation.RestrictionQuotientSearch.SortedCapture
