module

public import Mettapedia.GSLT.LanguageDef.CostInteraction

/-!
# Renaming schema names keeps the places of an equation

An injective renaming of the metavariables of an equation (`mapEquationSchemaNames`) moves no metavariable and no
binder. So it keeps the capture depth of each renamed metavariable (`captureDepth_rename`), where a schema binds its
metavariables (`captureSitesOf_rename`), which orientations of an equation are read (`readsOriented_rename`), and
whether an equation keeps its places (`keepsPlace_mapEquationSchemaNames`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchemaNamePlaces

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (readsOriented keepsCaptures captureSitesOf premiseSites stepDepth
  inPlaceDepth notDeeper notDeeperList leftByCapture leftCapture)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (SpineOccurrence spineOccurrences spineOccurrencesList)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (keepsPlace readsRaw)

variable {f : String → String}

theorem mapPatternListSchemaNames_eq_map (f : String → String) :
    ∀ patterns : List Pattern, mapPatternListSchemaNames f patterns = patterns.map (mapPatternSchemaNames f)
  | [] => rfl
  | pattern :: patterns => by
    simp only [mapPatternListSchemaNames, List.map_cons, mapPatternListSchemaNames_eq_map f patterns]

/-- An occurrence with its metavariable renamed. -/
def renamed (f : String → String) (entry : SpineOccurrence) : SpineOccurrence :=
  { entry with occurrence := { entry.occurrence with name := f entry.occurrence.name } }

mutual
/-- **The occurrences of a renamed pattern are the renamed occurrences**, at the same addresses and depths. -/
theorem spineOccurrences_rename (f : String → String) (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern),
      spineOccurrences capture site path depth (mapPatternSchemaNames f pattern) =
        (spineOccurrences (capture ∘ f) site path depth pattern).map (renamed f)
  | _, _, .bvar _ => by simp [mapPatternSchemaNames, spineOccurrences]
  | _, _, .fvar _ => by simp [mapPatternSchemaNames, spineOccurrences, renamed]
  | path, depth, .apply _ arguments => by
    simp only [mapPatternSchemaNames, spineOccurrences]
    exact spineOccurrencesList_rename f capture site path depth 0 arguments
  | path, depth, .lambda _ body => by
    simp only [mapPatternSchemaNames, spineOccurrences]
    exact spineOccurrences_rename f capture site _ _ body
  | path, depth, .multiLambda _ _ body => by
    simp only [mapPatternSchemaNames, spineOccurrences]
    exact spineOccurrences_rename f capture site _ _ body
  | path, depth, .subst body replacement => by
    simp only [mapPatternSchemaNames, spineOccurrences, List.map_append, spineOccurrences_rename f capture site _ _ body,
      spineOccurrences_rename f capture site _ _ replacement]
  | path, depth, .collection _ elements rest => by
    simp only [mapPatternSchemaNames, spineOccurrences, List.map_append]
    rw [spineOccurrencesList_rename f capture site path depth 0 elements]
    simp only [mapPatternListSchemaNames_eq_map, List.length_map]
    cases rest <;> simp [renamed]

theorem spineOccurrencesList_rename (f : String → String) (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth index : Nat) (patterns : List Pattern),
      spineOccurrencesList capture site path depth index (mapPatternListSchemaNames f patterns) =
        (spineOccurrencesList (capture ∘ f) site path depth index patterns).map (renamed f)
  | _, _, _, [] => by simp [mapPatternListSchemaNames, spineOccurrencesList]
  | path, depth, index, pattern :: patterns => by
    simp only [mapPatternListSchemaNames, spineOccurrencesList, List.map_append,
      spineOccurrences_rename f capture site _ _ pattern,
      spineOccurrencesList_rename f capture site path depth (index + 1) patterns]
end

mutual
/-- **A renamed metavariable is captured where it was.** -/
theorem captureDepth_rename (injective : Function.Injective f) (name : String) :
    ∀ (depth : Nat) (pattern : Pattern),
      captureDepth (f name) depth (mapPatternSchemaNames f pattern) = captureDepth name depth pattern
  | _, .fvar x => by
    simp only [mapPatternSchemaNames, captureDepth]
    by_cases same : x = name
    · subst same; simp
    · have differ : f x ≠ f name := fun equal => same (injective equal)
      simp [same, differ]
  | _, .bvar _ => rfl
  | depth, .apply _ arguments => by
    simp only [mapPatternSchemaNames, captureDepth]
    exact captureDepthList_rename injective name depth arguments
  | depth, .lambda _ body => by
    simp only [mapPatternSchemaNames, captureDepth]
    exact captureDepth_rename injective name _ body
  | depth, .multiLambda _ _ body => by
    simp only [mapPatternSchemaNames, captureDepth]
    exact captureDepth_rename injective name _ body
  | depth, .subst body replacement => by
    simp only [mapPatternSchemaNames, captureDepth, captureDepth_rename injective name _ body,
      captureDepth_rename injective name _ replacement]
  | depth, .collection _ elements rest => by
    simp only [mapPatternSchemaNames, captureDepth, captureDepthList_rename injective name depth elements]
    cases rest with
    | none => rfl
    | some rest =>
      by_cases same : rest = name
      · subst same; simp
      · have differ : f rest ≠ f name := fun equal => same (injective equal)
        simp [same, differ]

theorem captureDepthList_rename (injective : Function.Injective f) (name : String) :
    ∀ (depth : Nat) (patterns : List Pattern),
      captureDepthList (f name) depth (mapPatternListSchemaNames f patterns) = captureDepthList name depth patterns
  | _, [] => rfl
  | depth, pattern :: patterns => by
    simp only [mapPatternListSchemaNames, captureDepthList, captureDepth_rename injective name depth pattern,
      captureDepthList_rename injective name depth patterns]
end

mutual
theorem binderFree_rename (f : String → String) :
    ∀ pattern : Pattern, binderFree (mapPatternSchemaNames f pattern) = binderFree pattern
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .apply _ arguments => by
    simp only [mapPatternSchemaNames, binderFree]
    exact binderFreeList_rename f arguments
  | .lambda _ _ => rfl
  | .multiLambda _ _ _ => rfl
  | .subst _ _ => rfl
  | .collection _ elements _ => by
    simp only [mapPatternSchemaNames, binderFree]
    exact binderFreeList_rename f elements

theorem binderFreeList_rename (f : String → String) :
    ∀ patterns : List Pattern, binderFreeList (mapPatternListSchemaNames f patterns) = binderFreeList patterns
  | [] => rfl
  | pattern :: patterns => by
    simp only [mapPatternListSchemaNames, binderFreeList, binderFree_rename f pattern,
      binderFreeList_rename f patterns]
end

theorem readsRaw_mapEquationSchemaNames (f : String → String) (equation : Equation) :
    readsRaw (mapEquationSchemaNames f equation) = readsRaw equation := by
  cases spec : equation.bindings <;>
    simp [readsRaw, EquationSemantics.nullary, mapEquationSchemaNames, binderFree_rename,
      spec, mapBindingSchemaNames, List.all_map, Function.comp_def]

theorem orientedRule_rename_left (f : String → String) (equation : Equation) (orientation : Orientation) :
    (orientedRule (mapEquationSchemaNames f equation) orientation).left =
      mapPatternSchemaNames f (orientedRule equation orientation).left := by
  cases orientation <;> rfl

theorem orientedRule_rename_right (f : String → String) (equation : Equation) (orientation : Orientation) :
    (orientedRule (mapEquationSchemaNames f equation) orientation).right =
      mapPatternSchemaNames f (orientedRule equation orientation).right := by
  cases orientation <;> rfl

theorem keepsCaptures_rename (injective : Function.Injective f) (matched produced : Pattern) :
    keepsCaptures (mapPatternSchemaNames f matched) (mapPatternSchemaNames f produced) =
      keepsCaptures matched produced := by
  simp only [keepsCaptures, spineOccurrences_rename, List.all_map, Function.comp_def, renamed,
    captureDepth_rename injective]
  rfl

/-- Renaming keeps whether an undeclared left side reads by capture. -/
theorem leftByCapture_rename (injective : Function.Injective f) {rule rule' : RewriteRule}
    (left : rule'.left = mapPatternSchemaNames f rule.left) (undeclared' : rule'.bindings = none)
    (undeclared : rule.bindings = none) : leftByCapture rule' = leftByCapture rule := by
  have capture : leftCapture rule' ∘ f = leftCapture rule := funext fun name => by
    simp only [Function.comp_apply, leftCapture, left, captureDepth_rename injective]
  unfold leftByCapture
  rw [left, spineOccurrences_rename, capture, undeclared', undeclared]
  simp only [List.all_map, Function.comp_def, renamed, captureDepth_rename injective]

/-- **Renaming keeps which orientations of an equation are read.** -/
theorem readsOriented_rename (injective : Function.Injective f) (equation : Equation) (orientation : Orientation) :
    readsOriented (mapEquationSchemaNames f equation) orientation = readsOriented equation orientation := by
  have byCapture := leftByCapture_rename injective
    (rule := { orientedRule equation orientation with bindings := none })
    (rule' := { orientedRule (mapEquationSchemaNames f equation) orientation with bindings := none })
    (orientedRule_rename_left f equation orientation) rfl rfl
  unfold readsOriented
  rw [readsRaw_mapEquationSchemaNames, byCapture, orientedRule_rename_left, orientedRule_rename_right,
    keepsCaptures_rename injective]

/-- Two site patterns capture alike up to a renaming. -/
def RenamedAlike (f : String → String) (renamedSites sites : Pattern) : Prop :=
  ∀ name, captureDepth (f name) 0 renamedSites = captureDepth name 0 sites

mutual
/-- Renaming keeps how deep each metavariable stands, at sites that capture alike up to the renaming. -/
theorem notDeeper_rename {renamedSites sites : Pattern} (alike : RenamedAlike f renamedSites sites) :
    ∀ (depth : Nat) (pattern : Pattern),
      notDeeper renamedSites depth (mapPatternSchemaNames f pattern) = notDeeper sites depth pattern
  | _, .fvar x => by simp [notDeeper, mapPatternSchemaNames, alike x]
  | _, .bvar _ => by simp [notDeeper, mapPatternSchemaNames]
  | depth, .apply _ arguments => by
    simp only [notDeeper, mapPatternSchemaNames]
    exact notDeeperList_rename alike depth arguments
  | depth, .lambda _ body => by
    simp only [notDeeper, mapPatternSchemaNames]
    exact notDeeper_rename alike _ body
  | depth, .multiLambda _ _ body => by
    simp only [notDeeper, mapPatternSchemaNames]
    exact notDeeper_rename alike _ body
  | depth, .subst body replacement => by
    simp only [notDeeper, mapPatternSchemaNames, notDeeper_rename alike _ body, notDeeper_rename alike _ replacement]
  | depth, .collection _ elements rest => by
    simp only [notDeeper, mapPatternSchemaNames, notDeeperList_rename alike depth elements]
    cases rest <;> simp [alike _]

theorem notDeeperList_rename {renamedSites sites : Pattern} (alike : RenamedAlike f renamedSites sites) :
    ∀ (depth : Nat) (patterns : List Pattern),
      notDeeperList renamedSites depth (mapPatternListSchemaNames f patterns) = notDeeperList sites depth patterns
  | _, [] => by simp [notDeeperList, mapPatternListSchemaNames]
  | depth, pattern :: patterns => by
    simp only [notDeeperList, mapPatternListSchemaNames, notDeeper_rename alike depth pattern,
      notDeeperList_rename alike depth patterns]
end

theorem stepDepth_rename {renamedSites sites : Pattern} (alike : RenamedAlike f renamedSites sites)
    (premise : Premise) : stepDepth renamedSites (mapPremiseSchemaNames f premise) = stepDepth sites premise := by
  have inPlace : ∀ source : Pattern, inPlaceDepth renamedSites (mapPatternSchemaNames f source) =
      inPlaceDepth sites source := by
    intro source
    cases source <;> simp [inPlaceDepth, mapPatternSchemaNames, alike _]
  cases premise <;> simp [stepDepth, mapPremiseSchemaNames, inPlace]

theorem premiseSites_rename (injective : Function.Injective f) (sites : List Pattern) (premise : Premise) :
    premiseSites (sites.map (mapPatternSchemaNames f)) (mapPremiseSchemaNames f premise) =
      (premiseSites sites premise).map (mapPatternSchemaNames f) := by
  have alike : RenamedAlike f (.apply "" (sites.map (mapPatternSchemaNames f))) (.apply "" sites) := fun name => by
    have list := captureDepthList_rename injective name 0 sites
    rw [mapPatternListSchemaNames_eq_map] at list
    simpa only [captureDepth] using list
  have depth := stepDepth_rename alike premise
  cases premise <;> simp only [mapPremiseSchemaNames] at depth <;>
    simp [premiseSites, mapPremiseSchemaNames, mapPatternSchemaNames, depth, mapPatternListSchemaNames_eq_map]

/-- **Renaming keeps where a schema binds its metavariables**, up to the renaming. -/
theorem captureSitesOf_rename (injective : Function.Injective f) (matched : Pattern) (premises : List Premise) :
    RenamedAlike f (captureSitesOf (mapPatternSchemaNames f matched) (premises.map (mapPremiseSchemaNames f)))
      (captureSitesOf matched premises) := by
  have folded : ∀ (premises : List Premise) (sites : List Pattern),
      (premises.map (mapPremiseSchemaNames f)).foldl (fun sites premise => sites ++ premiseSites sites premise)
          (sites.map (mapPatternSchemaNames f)) =
        (premises.foldl (fun sites premise => sites ++ premiseSites sites premise) sites).map
          (mapPatternSchemaNames f) := by
    intro premises
    induction premises with
    | nil => intro sites; rfl
    | cons premise premises inner =>
      intro sites
      simp only [List.map_cons, List.foldl_cons, premiseSites_rename injective, ← List.map_append]
      exact inner _
  intro name
  have list := captureDepthList_rename injective name 0
    (premises.foldl (fun sites premise => sites ++ premiseSites sites premise) [matched])
  rw [mapPatternListSchemaNames_eq_map, ← folded] at list
  simpa only [captureSitesOf, captureDepth, List.map_cons, List.map_nil] using list

/-- **An injective renaming keeps whether an equation keeps its places.** -/
theorem keepsPlace_mapEquationSchemaNames (injective : Function.Injective f) (equation : Equation) :
    keepsPlace (mapEquationSchemaNames f equation) = keepsPlace equation := by
  have deeper : ∀ (matched produced : Pattern),
      notDeeper (captureSitesOf (mapPatternSchemaNames f matched) (equation.premises.map (mapPremiseSchemaNames f))) 0
          (mapPatternSchemaNames f produced) =
        notDeeper (captureSitesOf matched equation.premises) 0 produced := fun matched produced =>
    notDeeper_rename (captureSitesOf_rename injective matched _) 0 produced
  simp only [keepsPlace, readsOriented_rename injective]
  rw [show (mapEquationSchemaNames f equation).left = mapPatternSchemaNames f equation.left from rfl,
    show (mapEquationSchemaNames f equation).right = mapPatternSchemaNames f equation.right from rfl,
    show (mapEquationSchemaNames f equation).premises = equation.premises.map (mapPremiseSchemaNames f) from rfl,
    deeper, deeper]

/-- Changing the names of a declaration in two stages changes every
actual argument by the composite. Numeric binder positions stay fixed. -/
theorem names_comp (g f : String → String) (t : Pattern) :
    mapPatternSchemaNames g (mapPatternSchemaNames f t) =
      mapPatternSchemaNames (g ∘ f) t := by
  induction t using Pattern.inductionOn <;>
    simp_all [mapPatternSchemaNames, mapPatternListSchemaNames_eq_map,
      Option.map_map, List.map_map, List.map_inj_left]

private theorem map_id_on {α : Type} {g : α → α} {xs : List α}
    (h : ∀ x ∈ xs, g x = x) : xs.map g = xs :=
  (List.map_congr_left (g := id) h).trans (List.map_id _)

theorem names_id (t : Pattern) : mapPatternSchemaNames id t = t := by
  induction t using Pattern.inductionOn <;>
    simp_all [mapPatternSchemaNames, mapPatternListSchemaNames_eq_map] <;> apply map_id_on <;> assumption

theorem binding_comp (g f : String → String) (b : RuleBindingSpec) :
    mapBindingSchemaNames g (mapBindingSchemaNames f b) =
      mapBindingSchemaNames (g ∘ f) b := by
  simp [mapBindingSchemaNames, List.map_map, Function.comp_def, names_comp]

theorem binding_id (b : RuleBindingSpec) : mapBindingSchemaNames id b = b := by
  have args (xs : List Pattern) : xs.map (mapPatternSchemaNames id) = xs :=
    map_id_on (fun x _ => names_id x)
  simp [mapBindingSchemaNames, args]

/-- Only the argument of the occurrence mentions the free name
`input`. Moving the variable and leaving the argument behind changes
the application even though the visible endpoints have the same head. -/
private def supplied : Equation :=
  ⟨"observe", [("f",.base "T")], [], .fvar "f", .apply "Done" [],
    some ⟨[("f",[.base "T"])],
      [⟨"f",.left,[],[.apply "Wrap" [.fvar "input"]]⟩]⟩⟩

private def renameInput (x : String) := if x = "input" then "argument" else x

private theorem actual_moves :
    (mapEquationSchemaNames renameInput supplied).left = supplied.left ∧
    (mapEquationSchemaNames renameInput supplied).bindings ≠ supplied.bindings ∧
    (mapEquationSchemaNames renameInput supplied).bindings =
      some ⟨[("f",[.base "T"])],
        [⟨"f",.left,[],[.apply "Wrap" [.fvar "argument"]]⟩]⟩ := by decide +kernel

#print axioms binding_comp
#print axioms binding_id
#print axioms actual_moves

end Mettapedia.GSLT.LanguageDef.SchemaNamePlaces
