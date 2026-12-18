module

public import Mettapedia.GSLT.LanguageDef.EquationSemantics
public import Mettapedia.GSLT.LanguageDef.StructuralRenamingSemantics

/-!
# Mapping symbols keeps the places of an equation

A structural map of symbols renames constructors and moves no metavariable and no binder. So it keeps where a schema
binds its metavariables (`captureSitesOf_map_alike`), which orientations of an equation are read
(`readsOriented_mapEquation`), and whether an equation keeps its places (`keepsPlace_mapEquation`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SymbolMapPlaces

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.EquationSemantics (keepsPlace readsRaw)

mutual
theorem binderFree_mapPattern (symbols : LanguageDefSymbolMap) : ∀ pattern : Pattern,
    binderFree (mapPattern symbols pattern) = binderFree pattern
  | .bvar _ => by simp [mapPattern, binderFree]
  | .fvar _ => by simp [mapPattern, binderFree]
  | .apply _ arguments => by
    simp only [mapPattern, binderFree]
    exact binderFreeList_mapPatternList symbols arguments
  | .lambda _ _ => by simp [mapPattern, binderFree]
  | .multiLambda _ _ _ => by simp [mapPattern, binderFree]
  | .subst _ _ => by simp [mapPattern, binderFree]
  | .collection _ elements _ => by
    simp only [mapPattern, binderFree]
    exact binderFreeList_mapPatternList symbols elements

theorem binderFreeList_mapPatternList (symbols : LanguageDefSymbolMap) : ∀ patterns : List Pattern,
    binderFreeList (mapPatternList symbols patterns) = binderFreeList patterns
  | [] => by simp [mapPatternList, binderFreeList]
  | pattern :: patterns => by
    simp only [mapPatternList, binderFreeList, binderFree_mapPattern symbols pattern,
      binderFreeList_mapPatternList symbols patterns]
end

/-- **Mapping symbols keeps whether the ordinary matcher reads an equation.** -/
theorem readsRaw_mapEquation (symbols : LanguageDefSymbolMap) (equation : Equation) :
    readsRaw (mapEquation symbols equation) = readsRaw equation := by
  cases bindings : equation.bindings <;>
    simp [readsRaw, EquationSemantics.nullary, mapEquation, bindings, binderFree_mapPattern,
      mapRuleBindingSpec, mapMetavariableOccurrence, List.all_map, Function.comp_def]


open Mettapedia.OSLF.MeTTaIL.ReferenceStep (readsOriented keepsCaptures captureSitesOf premiseSites stepDepth
  inPlaceDepth notDeeper notDeeperList leftByCapture leftCapture)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences spineOccurrencesList)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.GSLT.LanguageDef.CaptureScope (CaptureAlike)

mutual
/-- Mapping symbols moves no metavariable and no binder, so the occurrences of a pattern are unchanged. -/
theorem spineOccurrences_mapPattern (symbols : LanguageDefSymbolMap) (capture : String → Nat)
    (site : RulePatternSite) : ∀ (path : List Nat) (depth : Nat) (pattern : Pattern),
      spineOccurrences capture site path depth (mapPattern symbols pattern) =
        spineOccurrences capture site path depth pattern
  | _, _, .bvar _ => by simp [mapPattern, spineOccurrences]
  | _, _, .fvar _ => by simp [mapPattern, spineOccurrences]
  | path, depth, .apply _ arguments => by
    simp only [mapPattern, spineOccurrences]
    exact spineOccurrencesList_mapPatternList symbols capture site path depth 0 arguments
  | path, depth, .lambda _ body => by
    simp only [mapPattern, spineOccurrences]
    exact spineOccurrences_mapPattern symbols capture site _ _ body
  | path, depth, .multiLambda _ _ body => by
    simp only [mapPattern, spineOccurrences]
    exact spineOccurrences_mapPattern symbols capture site _ _ body
  | path, depth, .subst body replacement => by
    simp only [mapPattern, spineOccurrences, spineOccurrences_mapPattern symbols capture site _ _ body,
      spineOccurrences_mapPattern symbols capture site _ _ replacement]
  | path, depth, .collection _ elements _ => by
    simp only [mapPattern, spineOccurrences]
    rw [spineOccurrencesList_mapPatternList symbols capture site path depth 0 elements, mapPatternList_eq_map,
      List.length_map]

theorem spineOccurrencesList_mapPatternList (symbols : LanguageDefSymbolMap) (capture : String → Nat)
    (site : RulePatternSite) : ∀ (path : List Nat) (depth index : Nat) (patterns : List Pattern),
      spineOccurrencesList capture site path depth index (mapPatternList symbols patterns) =
        spineOccurrencesList capture site path depth index patterns
  | _, _, _, [] => by simp [mapPatternList, spineOccurrencesList]
  | path, depth, index, pattern :: patterns => by
    simp only [mapPatternList, spineOccurrencesList, spineOccurrences_mapPattern symbols capture site _ _ pattern,
      spineOccurrencesList_mapPatternList symbols capture site path depth (index + 1) patterns]
end

theorem orientedRule_mapEquation_left (symbols : LanguageDefSymbolMap) (equation : Equation)
    (orientation : Orientation) :
    (orientedRule (mapEquation symbols equation) orientation).left =
      mapPattern symbols (orientedRule equation orientation).left := by
  cases orientation <;> rfl

theorem orientedRule_mapEquation_right (symbols : LanguageDefSymbolMap) (equation : Equation)
    (orientation : Orientation) :
    (orientedRule (mapEquation symbols equation) orientation).right =
      mapPattern symbols (orientedRule equation orientation).right := by
  cases orientation <;> rfl

theorem keepsCaptures_mapPattern (symbols : LanguageDefSymbolMap) (matched produced : Pattern) :
    keepsCaptures (mapPattern symbols matched) (mapPattern symbols produced) = keepsCaptures matched produced := by
  simp only [keepsCaptures, spineOccurrences_mapPattern, StructuralRenamingSemantics.captureDepth_mapPattern]

/-- Mapping symbols keeps whether an undeclared left side reads by capture. -/
theorem leftByCapture_mapPattern (symbols : LanguageDefSymbolMap) {rule rule' : RewriteRule}
    (left : rule'.left = mapPattern symbols rule.left) (undeclared' : rule'.bindings = none)
    (undeclared : rule.bindings = none) : leftByCapture rule' = leftByCapture rule := by
  have capture : leftCapture rule' = leftCapture rule := funext fun name => by
    simp only [leftCapture, left, StructuralRenamingSemantics.captureDepth_mapPattern]
  unfold leftByCapture
  rw [capture, left, spineOccurrences_mapPattern, undeclared', undeclared]
  simp only [StructuralRenamingSemantics.captureDepth_mapPattern]

/-- **Mapping symbols keeps which orientations of an equation are read.** -/
theorem readsOriented_mapEquation (symbols : LanguageDefSymbolMap) (equation : Equation)
    (orientation : Orientation) :
    readsOriented (mapEquation symbols equation) orientation = readsOriented equation orientation := by
  have byCapture := leftByCapture_mapPattern symbols
    (rule := { orientedRule equation orientation with bindings := none })
    (rule' := { orientedRule (mapEquation symbols equation) orientation with bindings := none })
    (orientedRule_mapEquation_left symbols equation orientation) rfl rfl
  unfold readsOriented
  rw [readsRaw_mapEquation, byCapture, orientedRule_mapEquation_left, orientedRule_mapEquation_right,
    keepsCaptures_mapPattern]

theorem inPlaceDepth_mapPattern (symbols : LanguageDefSymbolMap) {first second : Pattern}
    (alike : CaptureAlike first second) (source : Pattern) :
    inPlaceDepth first (mapPattern symbols source) = inPlaceDepth second source := by
  cases source <;> simp [inPlaceDepth, mapPattern, alike _]

theorem stepDepth_mapPremise (symbols : LanguageDefSymbolMap) {first second : Pattern}
    (alike : CaptureAlike first second) (premise : Premise) :
    stepDepth first (mapPremise symbols premise) = stepDepth second premise := by
  cases premise <;> simp [stepDepth, mapPremise, inPlaceDepth_mapPattern symbols alike]

theorem captureDepthList_map (symbols : LanguageDefSymbolMap) (name : String) (depth : Nat) (sites : List Pattern) :
    captureDepthList name depth (sites.map (mapPattern symbols)) = captureDepthList name depth sites := by
  have whole := StructuralRenamingSemantics.captureDepth_mapPattern symbols name depth (.apply "" sites)
  simpa [mapPattern, captureDepth, mapPatternList_eq_map] using whole

theorem premiseSites_map (symbols : LanguageDefSymbolMap) (sites : List Pattern) (premise : Premise) :
    premiseSites (sites.map (mapPattern symbols)) (mapPremise symbols premise) =
      (premiseSites sites premise).map (mapPattern symbols) := by
  have alike : CaptureAlike (.apply "" (sites.map (mapPattern symbols))) (.apply "" sites) := fun name => by
    simp only [captureDepth, captureDepthList_map]
  have depth := stepDepth_mapPremise symbols alike premise
  cases premise <;> simp only [mapPremise] at depth <;> simp [premiseSites, mapPremise, mapPattern, depth]

/-- **Mapping symbols keeps where a schema binds its metavariables**, up to the names of constructors. -/
theorem captureSitesOf_map_alike (symbols : LanguageDefSymbolMap) (matched : Pattern) (premises : List Premise) :
    CaptureAlike (captureSitesOf (mapPattern symbols matched) (premises.map (mapPremise symbols)))
      (captureSitesOf matched premises) := by
  have folded : ∀ (premises : List Premise) (sites : List Pattern),
      (premises.map (mapPremise symbols)).foldl (fun sites premise => sites ++ premiseSites sites premise)
          (sites.map (mapPattern symbols)) =
        (premises.foldl (fun sites premise => sites ++ premiseSites sites premise) sites).map (mapPattern symbols) := by
    intro premises
    induction premises with
    | nil => intro sites; rfl
    | cons premise premises inner =>
      intro sites
      simp only [List.map_cons, List.foldl_cons, premiseSites_map, ← List.map_append]
      exact inner _
  intro name
  simp only [captureSitesOf, captureDepth]
  rw [show [mapPattern symbols matched] = [matched].map (mapPattern symbols) from rfl, folded, captureDepthList_map]

mutual
/-- Mapping symbols keeps how deep each metavariable stands, at sites that capture alike. -/
theorem notDeeper_mapPattern (symbols : LanguageDefSymbolMap) {first second : Pattern}
    (alike : CaptureAlike first second) : ∀ (depth : Nat) (pattern : Pattern),
      notDeeper first depth (mapPattern symbols pattern) = notDeeper second depth pattern
  | _, .fvar x => by simp [notDeeper, mapPattern, alike x]
  | _, .bvar _ => by simp [notDeeper, mapPattern]
  | depth, .apply _ arguments => by
    simp only [notDeeper, mapPattern]
    exact notDeeperList_mapPatternList symbols alike depth arguments
  | depth, .lambda _ body => by
    simp only [notDeeper, mapPattern]
    exact notDeeper_mapPattern symbols alike _ body
  | depth, .multiLambda _ _ body => by
    simp only [notDeeper, mapPattern]
    exact notDeeper_mapPattern symbols alike _ body
  | depth, .subst body replacement => by
    simp only [notDeeper, mapPattern, notDeeper_mapPattern symbols alike _ body,
      notDeeper_mapPattern symbols alike _ replacement]
  | depth, .collection _ elements rest => by
    simp only [notDeeper, mapPattern, notDeeperList_mapPatternList symbols alike depth elements]
    cases rest <;> simp [alike _]

theorem notDeeperList_mapPatternList (symbols : LanguageDefSymbolMap) {first second : Pattern}
    (alike : CaptureAlike first second) : ∀ (depth : Nat) (patterns : List Pattern),
      notDeeperList first depth (mapPatternList symbols patterns) = notDeeperList second depth patterns
  | _, [] => by simp [notDeeperList, mapPatternList]
  | depth, pattern :: patterns => by
    simp only [notDeeperList, mapPatternList, notDeeper_mapPattern symbols alike depth pattern,
      notDeeperList_mapPatternList symbols alike depth patterns]
end

/-- **Mapping symbols keeps whether an equation keeps its places.** -/
theorem keepsPlace_mapEquation (symbols : LanguageDefSymbolMap) (equation : Equation) :
    keepsPlace (mapEquation symbols equation) = keepsPlace equation := by
  have deeper : ∀ (matched produced : Pattern),
      notDeeper (captureSitesOf (mapPattern symbols matched) (equation.premises.map (mapPremise symbols))) 0
          (mapPattern symbols produced) =
        notDeeper (captureSitesOf matched equation.premises) 0 produced := by
    intro matched produced
    exact notDeeper_mapPattern symbols (captureSitesOf_map_alike symbols matched _) 0 produced
  simp only [keepsPlace, readsOriented_mapEquation]
  rw [show (mapEquation symbols equation).left = mapPattern symbols equation.left from rfl,
    show (mapEquation symbols equation).right = mapPattern symbols equation.right from rfl,
    show (mapEquation symbols equation).premises = equation.premises.map (mapPremise symbols) from rfl, deeper, deeper]


end Mettapedia.GSLT.LanguageDef.SymbolMapPlaces
