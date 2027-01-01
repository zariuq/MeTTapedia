module

public import Mettapedia.GSLT.Compilation.Uniform.TypedEquations
public import Mettapedia.GSLT.Compilation.Uniform.EquationSites
public import Mettapedia.GSLT.Compilation.Uniform.CollectionInputs
public import Mettapedia.GSLT.Compilation.Uniform.CollectionCuts
public import Mettapedia.GSLT.Compilation.Uniform.RuleInstances
public import Mettapedia.GSLT.Corpus.CCS
public import Mettapedia.GSLT.LanguageDef.FormationFibred.AddressSorts
public import Mettapedia.GSLT.LanguageDef.FormationFibred.AuthoredLanguages.CCS

import all Mathlib.Data.List.Sort

/-!
# Collection declaration and occurrence choices

A whole bag can contain left items or right items. Empty item bags have both
sorts, and the two item algebras give them different units. Each typed
occurrence has its own equation move in the emitted clauses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.CollectionChoiceControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites (SiteData generate generate_sound)
open Mettapedia.OSLF.MeTTaIL.Match (Bindings matchPattern)
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel matchPattern_iff_matchRel)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (AlgebraRule BinderScope SortedDerivedInstance)
open Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
  (Index CollectionVia SortedFramedAt bag_formed cnil collectionVia_of_checked proc tauNil tauRule
    tauRule_premises tauSum tauSum_formed typeAtVia viaChecked)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (SortedStepAt ruleTyping_of_check)
open Mettapedia.GSLT.Corpus (ccs)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Metagraph.ScopedPositions (Take Cut partOf restOf)
open RootRewritesOnTheStep (encode)
open DemandTransformation (Derives Clause)
open DemandRules (premiseRelations)
open EquationRules

def family (right : Bool) : String := if right then "Right" else "Left"
def unitName (right : Bool) : String := if right then "rightUnit" else "leftUnit"
def algebra (right : Bool) : CollectionAlgebra := { flatten := true, unit := some (unitName right) }

def items (right : Bool) : GrammarRule :=
  { label := family right ++ "Items", category := family right,
    params := [.simple "items" (.collection .hashBag (.base (family right)))],
    syntaxPattern := [], algebra? := some (algebra right) }

def outer (right : Bool) : GrammarRule :=
  { label := "WholeOf" ++ family right, category := "Whole",
    params := [.simple "items" (.collection .hashBag (.base (family right)))], syntaxPattern := [] }

def unitRule (right : Bool) : GrammarRule := Controls.constant (unitName right) (family right)

/-- Two declarations give the same outer bag kind and result sort different element sorts. -/
def language : LanguageDef.Source :=
  { LanguageDef.Source.empty "CollectionChoices" with
    types := ["Left", "Right", "Whole"],
    terms := [items false, items true, outer false, outer true, unitRule false, unitRule true] }

/-- The declarations really do offer different element sorts at the same place. -/
theorem choice_is_nondeterministic : ¬ CollectionChoiceDeterministic language := by
  intro unique
  have same := unique (leftRule := outer false) (rightRule := outer true)
    (by simp [language]) (by simp [language])
    (by show (outer false).bareParams = [.simple "items" (.collection .hashBag (.base "Left"))]; rfl)
    (by show (outer true).bareParams = [.simple "items" (.collection .hashBag (.base "Right"))]; rfl)
    rfl
  exact (by decide : TypeExpr.base "Left" ≠ TypeExpr.base "Right") same

def emptyItems : Pattern := .collection .hashBag [] none
def source : Pattern := .collection .hashBag [emptyItems, emptyItems] none

def context (right : Bool) : OneHoleContext :=
  if right then .collection .hashBag [emptyItems] .hole [] none
  else .collection .hashBag [] .hole [emptyItems] none

def target (right : Bool) : Pattern := (context right).fill (.apply (unitName right) [])

private theorem empty_typed (right : Bool) :
    HasType language FreeTypeContext.empty [] emptyItems (.base (family right)) :=
  .collectionConstructor (rule := items right) (by cases right <;> simp [language])
    (parameterName := "items") rfl (.nil _ _)

private theorem unit_typed (right : Bool) :
    HasType language FreeTypeContext.empty [] (.apply (unitName right) []) (.base (family right)) :=
  Controls.constant_typed (by cases right <;> simp [language, unitRule])

private theorem descend (right : Bool) {focus : Pattern}
    (typed : HasType language FreeTypeContext.empty [] focus (.base (family right))) :
    TypedAt language FreeTypeContext.empty focus (context right) [] (.base "Whole") [] (.base (family right)) := by
  cases right
  · exact .collectionConstructor (rule := outer false) (by simp [language])
      (parameter := "items") rfl (.cons typed (.cons (empty_typed false) (.nil _ _))) (.here typed)
  · exact .collectionConstructor (rule := outer true) (by simp [language])
      (parameter := "items") rfl (.cons (empty_typed true) (.cons typed (.nil _ _))) (.here typed)

private theorem empty_unit (right : Bool) : SortedDerivedInstance language [] (.base (family right))
    emptyItems (.apply (unitName right) []) := by
  have lawful : AlgebraRule language (items right) .hashBag (algebra right) :=
    ⟨by cases right <;> simp [language], rfl, ⟨"items", rfl⟩, fun unit name =>
      ⟨unitRule right, by cases right <;> simp [language], Option.some.inj name, rfl, rfl⟩⟩
  exact .emptyUnit lawful rfl

private theorem derives_unit (relEnv : RelationEnv) {program : List Clause}
    (computed : clausesOf language [] = .ok program) (right : Bool) :
    Derives (premiseRelations relEnv language) program equationRelation
      (placeRow [] (.base (family right)) emptyItems) (encode (.apply (unitName right) [])) := by
  have equations := (clausesOf_spec computed).2.1
  have notFree : language.isEquationFree = false := by decide
  exact lawStep_complete equations notFree (CollectionLaws.law_complete
    (equations.laws notFree _ (premiseRelations_names relEnv language)) (by decide) (.inl (empty_unit right)))

private theorem derives_choice (relEnv : RelationEnv) {program : List Clause}
    (computed : clausesOf language [] = .ok program) (right : Bool) :
    Derives (premiseRelations relEnv language) program equationRelation
      (placeRow [] (.base "Whole") source) (encode (target right)) := by
  have equations := (clausesOf_spec computed).2.1
  have notFree : language.isEquationFree = false := by decide
  have validated : language.validate = [] := by decide +kernel
  have input : (context right).fill emptyItems = source := by cases right <;> rfl
  rw [← input]
  exact complete_inContext validated equations notFree (derives_unit relEnv computed right)
    (descend right (empty_typed right))
    (descend right (unit_typed right)) (by rw [input]; decide) (by cases right <;> decide)

/-- Both typed choices lift to moves at the outer collection's result sort. -/
theorem both_choices (relEnv : RelationEnv) : ∃ program, clausesOf language [] = .ok program ∧
    Derives (premiseRelations relEnv language) program moveRelation
      (placeRow [] (.base "Whole") source) (placeRow [] (.base "Whole") (target false)) ∧
    Derives (premiseRelations relEnv language) program moveRelation
      (placeRow [] (.base "Whole") source) (placeRow [] (.base "Whole") (target true)) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf language [] = .ok program := ⟨_, rfl⟩
  have equations := (clausesOf_spec computed).2.1
  exact ⟨program, computed,
    (derives_move_iff equations).mpr ⟨_, rfl, .inr (derives_choice relEnv computed false)⟩,
    (derives_move_iff equations).mpr ⟨_, rfl, .inr (derives_choice relEnv computed true)⟩⟩

/-- The old carrier clause exposes the same input at either element sort. -/
theorem carrier_input_erasure :
    (carrierClause .hashBag (.base "Left") "Whole").input =
      (carrierClause .hashBag (.base "Right") "Whole").input := rfl

def mixedSource : Pattern := .collection .hashBag [emptyItems, .apply (unitName true) []] none
def mixedTarget : Pattern := .collection .hashBag [.apply (unitName false) [], .apply (unitName true) []] none

private theorem unit_sort (right : Bool) {sort : TypeExpr}
    (typed : HasType language FreeTypeContext.empty [] (.apply (unitName right) []) sort) :
    sort = .base (family right) := by
  obtain ⟨rule, member, label, _, result, _⟩ := hasType_apply_inversion typed
  have unitMember : unitRule right ∈ language.terms := by cases right <;> simp [language]
  have valid : language.validate = [] := by decide +kernel
  have same := List.inj_on_of_nodup_map (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil language valid)
    member unitMember label.symm
  subst rule
  exact result

private theorem mixedTarget_untyped :
    ¬ HasType language FreeTypeContext.empty [] mixedTarget (.base "Whole") := by
  intro typed
  rcases hasType_collection_inversion typed with ⟨_, impossible, _⟩ | ⟨_, _, _, _, _, _, elements⟩
  · cases impossible
  · have left := unit_sort false (elements.element_at (index := 0) rfl)
    have right := unit_sort true (elements.element_at (index := 1) rfl)
    exact (by decide : TypeExpr.base (family false) ≠ TypeExpr.base (family true)) (left.symm.trans right)

/-- A carrier clause can produce an ill-typed mixed bag from a formed right bag.
The selected empty item has both types, and the untouched sibling has type `Right`. -/
theorem erased_carrier_move (relEnv : RelationEnv) : ∃ program, clausesOf language [] = .ok program ∧
    OpenPatternWellSorted language FreeTypeContext.empty [] (.base "Whole") mixedSource ∧
    Derives (premiseRelations relEnv language) program moveRelation
      (placeRow [] (.base "Whole") mixedSource) (placeRow [] (.base "Whole") mixedTarget) ∧
    ¬ HasType language FreeTypeContext.empty [] mixedTarget (.base "Whole") := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf language [] = .ok program := ⟨_, rfl⟩
  have equations := (clausesOf_spec computed).2.1
  have notFree : language.isEquationFree = false := by decide
  have member : carrierClause .hashBag (.base (family false)) "Whole" ∈ program :=
    equations.congruence notFree _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨outer false, by simp [language], by
        change _ ∈ [carrierClause .hashBag (.base (family false)) "Whole"]
        exact List.mem_singleton_self _⟩))
  have lifted := derives_carrierClause (rest := none) member
    (elements_complete equations notFree (derives_unit relEnv computed false) [] [.apply (unitName true) []])
  have typed : HasType language FreeTypeContext.empty [] mixedSource (.base "Whole") :=
    .collectionConstructor (rule := outer true) (by simp [language]) (parameterName := "items") rfl
      (.cons (empty_typed true) (.cons (unit_typed true) (.nil _ _)))
  exact ⟨program, computed, ⟨typed, by decide, by decide, typed.isWellScopedAt⟩,
    (derives_move_iff equations).mpr ⟨_, rfl, .inr lifted⟩, mixedTarget_untyped⟩

def itemSite (right : Bool) (index : Nat) (elements : List Pattern) : SiteData :=
  (SiteData.here [] (.base (family right)) emptyItems).wrapCollection
    (.authoredCollection (if right then 3 else 2)) .hashBag elements index

/-- Declaration choices and positions are retained independently. -/
theorem declared_site_choices :
    let elements := [emptyItems, emptyItems]
    let sites := generate language FreeTypeContext.empty .all [] (.base "Whole") source
    itemSite false 0 elements ∈ sites ∧ itemSite true 0 elements ∈ sites ∧
      itemSite false 1 elements ∈ sites ∧ itemSite false 0 elements ≠ itemSite true 0 elements ∧
      itemSite false 0 elements ≠ itemSite false 1 elements := by
  decide +kernel

/-- The left carrier requires its sibling to be typed at `Left`. -/
theorem mixed_left_site_refused :
    itemSite false 0 [emptyItems, .apply (unitName true) []] ∉
      generate language FreeTypeContext.empty .all [] (.base "Whole") mixedSource := by
  decide +kernel

def leftSchema : Pattern := .collection .hashBag [.fvar "item"] none
def rightBag : Pattern := .collection .hashBag [.apply (unitName true) []] none

/-- The first whole-bag declaration expects a left item. The right item
schema and its input instead share the second whole-bag declaration. -/
theorem match_uses_right_declaration :
    (Mettapedia.OSLF.MeTTaIL.GeneralTypedSites.CollectionCarrier.declarations
      language.terms .hashBag (.base "Whole")).head? = some (.authoredCollection 2, .base "Left") ∧
    Mettapedia.GSLT.LanguageDef.EquationSortInference.collectionSort? language .hashBag (.base "Whole") = none ∧
    CollectionInputs.formedDeclarations language
      (fun _ => FreeTypeContext.ofList [("item", .base "Right")]) FreeTypeContext.empty
      [] [] .hashBag (.base "Whole") [.fvar "item"] none [.apply (unitName true) []] =
      [(.authoredCollection 3, .base "Right")] := by
  decide +kernel

/-- Empty item bags form through both carriers when the schema also admits
both readings. -/
theorem both_match_formations :
    CollectionInputs.formedDeclarations language (fun _ => FreeTypeContext.empty) FreeTypeContext.empty
      [] [] .hashBag (.base "Whole") [emptyItems, emptyItems] none [emptyItems, emptyItems] =
      [(.authoredCollection 2, .base "Left"), (.authoredCollection 3, .base "Right")] := by
  decide +kernel

/-- The left schema and the right input have no common carrier. -/
theorem cross_carrier_match_refused :
    CollectionInputs.formedDeclarations language
      (fun _ => FreeTypeContext.ofList [("item", .base "Left")]) FreeTypeContext.empty
      [] [] .hashBag (.base "Whole") [.fvar "item"] none [.apply (unitName true) []] = [] := by
  decide +kernel

/-- A set can retain the selected member for another argument. The same
decisions are refused at a bag of the same element type. -/
theorem retained_selection_at_its_carrier :
    let element := TypeExpr.base "Left"
    let metaContext := fun _ : List TypeExpr => FreeTypeContext.ofList [("item", element)]
    let schema := [.fvar "item", .fvar "item"]
    let decisions : List Mettapedia.OSLF.MeTTaIL.CollectionSelection.Decision := [⟨0, true⟩, ⟨0, false⟩]
    CollectionInputs.readAllocation? language metaContext FreeTypeContext.empty
      ⟨[], [], .collection .hashSet element⟩ .hashSet schema none [emptyItems]
      (.directCollection .hashSet) decisions = some (element, ⟨[emptyItems, emptyItems], [], decisions⟩) ∧
    CollectionInputs.readAllocation? language metaContext FreeTypeContext.empty
      ⟨[], [], .collection .hashBag element⟩ .hashBag schema none [emptyItems]
      (.directCollection .hashBag) decisions = none := by
  decide +kernel

/-- The two captures supplied by the retained match exceed the part of any
cut of the same singleton collection. -/
theorem repeated_capture_exceeds_cut_part :
    ¬ ∃ codes, Cut true codes 1 ∧ partOf codes [emptyItems] = [emptyItems, emptyItems] := by
  rintro ⟨codes, cut, selected⟩
  obtain ⟨code, rfl⟩ := List.length_eq_one_iff.mp cut.length
  cases code <;> simp [partOf] at selected

private def collectionCongruenceLanguage (kind : CollType) : LanguageDef.Source :=
  { language with rewrites := [{
      name := "CollectionMember"
      typeContext := [("before", .base "Left"), ("after", .base "Left"),
        ("rest", .collection kind (.base "Left"))]
      left := .collection kind [.fvar "before"] (some "rest")
      right := .collection kind [.fvar "after"] (some "rest")
      premises := [.congruence (.fvar "before") (.fvar "after")] }] }

/-- Source positions distinguish the two equal occurrences in the bag-cut
example, including when both cuts yield the same part and remainder. -/
theorem bag_cut_positions_distinguish_equal_occurrences :
    let a := Pattern.apply "A" []
    let b := Pattern.apply "B" []
    let outside := Pattern.apply "Outside" []
    let members := [a, a, b, outside]
    let first : List Take := [.consume, .stay, .consume, .stay]
    let second : List Take := [.stay, .consume, .consume, .stay]
    CollectionCuts.takes? members.length [(0, false), (2, false)] = some first ∧
      CollectionCuts.takes? members.length [(1, false), (2, false)] = some second ∧
      first ≠ second ∧ partOf first members = [a, b] ∧ partOf second members = [a, b] ∧
      restOf first members = [a, outside] ∧ restOf second members = [a, outside] ∧
      CollectionCuts.takes? members.length [(0, false), (0, true)] = none ∧
      CollectionCuts.takes? members.length [(2, false), (0, false)] = none := by
  decide +kernel

/-- A cut reads the unit of its own declared carrier, at the carrier's sort. -/
private theorem cut_units_follow_the_declaration :
    let declared := collectionCongruenceLanguage .hashBag
    let left := (FreeTypeContext.empty, TypeExpr.base "Left")
    let right := (FreeTypeContext.empty, TypeExpr.base "Right")
    CollectionCuts.unitAt? declared left .hashBag (.authoredCollection 0) = some (some (unitName false)) ∧
      CollectionCuts.unitAt? declared right .hashBag (.authoredCollection 1) = some (some (unitName true)) ∧
      CollectionCuts.unitAt? declared right .hashBag (.authoredCollection 0) = none := by
  decide +kernel

private def joinCut (kind : CollType) : RewriteRule where
  name := "Join"
  typeContext := []
  left := .collection kind [.apply "A" [], .apply "B" []] none
  right := .apply "Finish" []
  premises := []

private def cutLanguage (kind : CollType) : LanguageDef.Source :=
  let carrier := { items false with params := [.simple "items" (.collection kind (.base "Left"))] }
  { collectionCongruenceLanguage kind with
      terms := carrier :: (language.terms.drop 1 ++
        ["A", "B", "Outside", "Last", "Finish"].map (fun label => Controls.constant label "Left"))
      rewrites := joinCut kind :: (collectionCongruenceLanguage kind).rewrites }

private def leftIndex : Index := (FreeTypeContext.empty, .base "Left")

/-- Two carriers at one sort can give the empty part different units. -/
private theorem both_declared_cut_units_at_one_sort :
    let alternative := { items false with
      label := "OtherItems"
      algebra? := some { flatten := true, unit := some "OtherUnit" } }
    let base := cutLanguage .hashBag
    let declared := { base with terms := alternative :: Controls.constant "OtherUnit" "Left" :: base.terms }
    Mettapedia.OSLF.MeTTaIL.GeneralTypedSites.CollectionCarrier.declarations
      declared.terms .hashBag leftIndex.2 = [(.authoredCollection 0, leftIndex.2), (.authoredCollection 2, leftIndex.2)] ∧
    CollectionCuts.unitAt? declared leftIndex .hashBag (.authoredCollection 0) = some (some "OtherUnit") ∧
    CollectionCuts.unitAt? declared leftIndex .hashBag (.authoredCollection 2) = some (some (unitName false)) := by
  decide +kernel

private theorem join_fires (base : BasePremiseEvaluator) (kind : CollType) :
    RuleInstances.Root base (cutLanguage kind) leftIndex (joinCut kind).left (joinCut kind).right := by
  let rule := joinCut kind
  rw [RuleInstances.root_iff_sortedStep]
  cases kind <;>
    exact ⟨1, RuleInstances.sortedStepAt_of_checkedReduct (ruleIndex := 0) (matchIndex := 0)
      (rule := rule) (scope := BinderScope.empty) (initial := []) (final := [])
      (by decide +kernel) (by decide +kernel) (.nil _) (ruleTyping_of_check (by decide +kernel))
      (by decide +kernel) (by decide +kernel)⟩

/-- A sparse group witness contracts the two selected occurrences of the
authored bag rule and refills its declared carrier. -/
private theorem bag_cut_fires_at_the_checked_part (base : BasePremiseEvaluator) :
    let members := [Pattern.apply "A" [], .apply "A" [], .apply "B" [], .apply "Outside" []]
    SortedFramedAt (cutLanguage .hashBag) (RuleInstances.Root base (cutLanguage .hashBag)) leftIndex
      (.collection .hashBag members none) [.group [.consume, .stay, .consume, .stay]]
      [.authoredCollection 0]
      (.collection .hashBag [.apply "Finish" [], .apply "A" [], .apply "Outside" []] none) := by
  intro members
  have unit : CollectionCuts.unitAt? (cutLanguage .hashBag) leftIndex .hashBag (.authoredCollection 0) =
      some (some (unitName false)) := by decide +kernel
  have formed : CollectionVia (cutLanguage .hashBag) leftIndex .hashBag members none
      (.authoredCollection 0) leftIndex.2 :=
    collectionVia_of_checked (checkOpenPatternWellSorted_sound (by decide +kernel))
      rfl (by decide +kernel)
  refine (CollectionCuts.group_positions_iff (selected := [(0, false), (2, false)])
    formed unit (by decide) (by decide +kernel)).mpr ⟨⟨?_, by decide +kernel, by decide +kernel⟩,
      (joinCut .hashBag).right, join_fires base .hashBag, by decide +kernel⟩
  intro k member retained
  subst k
  simp at member

/-- A vector segment preserves both neighbors of the selected part. -/
private theorem vector_cut_refills_between_its_neighbors (base : BasePremiseEvaluator) :
    let members := [Pattern.apply "Outside" [], .apply "A" [], .apply "B" [], .apply "Last" []]
    SortedFramedAt (cutLanguage .vec) (RuleInstances.Root base (cutLanguage .vec)) leftIndex
      (.collection .vec members none) [.segment 1 2] [.authoredCollection 0]
      (.collection .vec [.apply "Outside" [], .apply "Finish" [], .apply "Last" []] none) := by
  intro members
  have unit : CollectionCuts.unitAt? (cutLanguage .vec) leftIndex .vec (.authoredCollection 0) =
      some (some (unitName false)) := by decide +kernel
  have formed : CollectionVia (cutLanguage .vec) leftIndex .vec members none
      (.authoredCollection 0) leftIndex.2 :=
    collectionVia_of_checked (checkOpenPatternWellSorted_sound (by decide +kernel))
      rfl (by decide +kernel)
  exact (CollectionCuts.segment_step_iff formed unit).mpr
    ⟨by decide +kernel, (joinCut .vec).right, join_fires base .vec, by decide +kernel⟩

/-- A licensed set occurrence admits the kept result with its original member.
The consuming result has a different address. -/
private theorem kept_result_preserves_the_original_member :
    let declared := collectionCongruenceLanguage .hashSet
    let element := TypeExpr.base "Left"
    let type := TypeExpr.collection .hashSet element
    let old := Pattern.apply (unitName false) []
    let source := Pattern.collection .hashSet [old] none
    let root := fun s : Mettapedia.GSLT.LanguageDef.FormationFibred.Authored.Index =>
      fun input output => s.2 = element ∧ input = old ∧ output = emptyItems
    let step := SortedFramedAt declared root (FreeTypeContext.empty, type)
      source [.keep 0] [.directCollection .hashSet]
    step (.collection .hashSet [emptyItems, old] none) ∧
      ¬ step (.collection .hashSet [emptyItems] none) := by
  intro declared element type old source root step
  let site := (SiteData.here [] element old).wrapCollection (.directCollection .hashSet) .hashSet [old] 0
  have generated : site ∈ generate declared FreeTypeContext.empty .all [] type source := by
    decide +kernel
  have licensed := generate_sound declared FreeTypeContext.empty .all [] type source site generated
  have formed : Mettapedia.GSLT.LanguageDef.FormationFibred.Authored.Formed declared
      (FreeTypeContext.empty, type) source := checkOpenPatternWellSorted_sound (by decide +kernel)
  have placement (result : Pattern) : step result ↔
      ∃ target, result = .collection .hashSet (target :: [old]) none ∧
        SortedFramedAt declared root (FreeTypeContext.empty, element) old [] [] target := by
    dsimp only [step, source]
    exact RuleInstances.sortedFramedAt_keep_iff_of_licensed (index := 0) (item := old) (result := result)
      (address := []) (frames := []) (root := root) licensed formed rfl (by decide +kernel) rfl rfl
  refine ⟨(placement _).mpr ⟨emptyItems, rfl, .root ⟨rfl, rfl, rfl⟩⟩, ?_⟩
  intro incorrect
  obtain ⟨_, impossible, _⟩ := (placement _).mp incorrect
  simp at impossible

#print axioms kept_result_preserves_the_original_member
#print axioms repeated_capture_exceeds_cut_part
#print axioms bag_cut_positions_distinguish_equal_occurrences
#print axioms cut_units_follow_the_declaration
#print axioms both_declared_cut_units_at_one_sort
#print axioms bag_cut_fires_at_the_checked_part
#print axioms vector_cut_refills_between_its_neighbors

/-- Two ambient contexts of depth one can give the same selected index
different sorts. The left declaration reads the value in its actual scope. -/
theorem allocation_uses_binder_sort :
    let element := TypeExpr.base "Left"
    let metaContext := fun _ : List TypeExpr => FreeTypeContext.ofList [("item", element)]
    let read := fun ambient =>
      CollectionInputs.readAllocation? language metaContext FreeTypeContext.empty ⟨ambient, [], .base "Whole"⟩
        .hashBag [.fvar "item"] none [.bvar 0] (.authoredCollection 2) [⟨0, false⟩]
    read [element] = some (element, ⟨[.bvar 0], [], [⟨0, false⟩]⟩) ∧
      read [.base "Right"] = none := by
  decide +kernel

/-- In the authored `Tau` rule, the bag inside `CSum` holds guards. Two
equal silent guards supply two decision traces. The same input is refused
at CCS's process parallel declaration. -/
theorem ccs_tau_collection_decisions :
    let tau := ccs.rewrites[1]'(by decide +kernel)
    let schema := [Pattern.apply "CTau" [.fvar "p"]]
    let guard := Pattern.apply "CTau" [.apply "CNil" []]
    let metaContext := fun _ : List TypeExpr => FreeTypeContext.ofList tau.typeContext
    let parallel := (ccs.terms.findIdx? (·.label == "CPar")).getD ccs.terms.length
    let read := CollectionInputs.readAllocation? ccs metaContext FreeTypeContext.empty
      ⟨[], [], .collection .hashBag (.base "Guard")⟩ .hashBag schema (some "m") [guard, guard]
      (.directCollection .hashBag)
    tau.left = .apply "CSum" [.collection .hashBag schema (some "m")] ∧
    read [⟨0, false⟩] = some (.base "Guard", ⟨[guard], [guard], [⟨0, false⟩]⟩) ∧
    read [⟨1, false⟩] = some (.base "Guard", ⟨[guard], [guard], [⟨1, false⟩]⟩) ∧
    Mettapedia.OSLF.MeTTaIL.GeneralTypedSites.CollectionCarrier.elementType?
      ccs.terms .hashBag (.base "Proc") (.authoredCollection parallel) = some (.base "Proc") ∧
    CollectionInputs.readAllocation? ccs metaContext FreeTypeContext.empty ⟨[], [], .base "Proc"⟩
      .hashBag schema (some "m") [guard, guard]
      (.authoredCollection parallel) [⟨0, false⟩] = none := by
  decide +kernel

def itemRule (right : Bool) : RewriteRule where
  name := "ReplaceItem" ++ family right
  typeContext := [("item", .base (family right))]
  left := leftSchema
  right := .collection .hashBag [.apply (unitName right) []] none
  premises := []

def itemLanguage : LanguageDef.Source :=
  { language with rewrites := [itemRule false, itemRule true] }

section ScopedMatch

open Mettapedia.OSLF.MeTTaIL.CanonicalBags (arrange)
open Mettapedia.OSLF.MeTTaIL.EquationalScopedReceipts (Event Matches)
open Mettapedia.OSLF.MeTTaIL.GeneralScopedMatchMachine (Request)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (Assignment literalBodyComparison)

/-- The structural match binds the right unit. The same interpretation at
the left collection declaration refuses that match. -/
theorem typed_scope_refuses_erased_match :
    let value := Pattern.apply (unitName true) []
    let spec : RuleBindingSpec := { dependencies := [("item", [])] }
    let request : Request := ⟨itemRule false, spec, 0, .left, [], 0, [], leftSchema, rightBag⟩
    let trace : List Event := [⟨[], .hashBag, [⟨0, false⟩]⟩]
    let final : Assignment := [("item", ⟨[], 0, value⟩)]
    let metaContext := fun _ : List TypeExpr => FreeTypeContext.ofList (itemRule false).typeContext
    let meaning := CollectionInputs.unorderedInterpretation literalBodyComparison itemLanguage
      metaContext FreeTypeContext.empty (.authoredCollection 2)
    meaning.Matches request trace final ∧
      ¬ meaning.MatchesAt request trace final (some ⟨[], [], .base "Whole"⟩) := by
  intro value spec request trace final metaContext meaning
  have arranged : arrange .hashBag [value] = [value] :=
    (Mettapedia.OSLF.MeTTaIL.PatternLexOrder.sortLex_perm [value]).eq_singleton
  constructor
  · change Matches literalBodyComparison (itemRule false) spec 0 .left [] 0 []
      (.collection .hashBag [.fvar "item"] none) (.collection .hashBag [value] none) trace final
    refine .unordered (allocation := ⟨[value], [], [⟨0, false⟩]⟩) (middle := final)
      (by decide) ?_ ?_ ?_
    · rw [arranged]
      dsimp [value]
      decide +kernel
    · exact .cons (.capture (by dsimp [value, spec, final]; decide +kernel)) .nil
    · exact ⟨(Mettapedia.OSLF.MeTTaIL.PatternLexOrder.sortLex_perm ([] : List Pattern)).eq_nil, rfl⟩
  · intro matched
    obtain ⟨_, _, kind, schema, rest, input, decisions, innerTrace, allocation, element, schemaEq, inputEq, _, read⟩ :=
      matched.2
    change Pattern.collection .hashBag [.fvar "item"] none = .collection kind schema rest at schemaEq
    obtain ⟨rfl, rfl, rfl⟩ := Pattern.collection.inj schemaEq
    change Pattern.collection .hashBag [value] none = .collection .hashBag input none at inputEq
    obtain ⟨_, rfl, _⟩ := Pattern.collection.inj inputEq
    have refused : CollectionInputs.formedAt? itemLanguage metaContext FreeTypeContext.empty [] []
        .hashBag (.base "Whole") [.fvar "item"] none (arrange .hashBag [value]) (.authoredCollection 2) =
          none := by
      rw [arranged]
      dsimp [metaContext, value]
      decide +kernel
    simp [CollectionInputs.readAllocation?, refused] at read

end ScopedMatch

/-- A compiled rule job finishes with the right declaration and rejects
the other declaration at the same result sort. -/
theorem checked_finish_retains_declaration :
    let result : Option (Bool × Option (Mettapedia.OSLF.MeTTaIL.GeneralTypedSites.TypingFrame × Pattern)) := do
      let snapshot : Mettapedia.OSLF.MeTTaIL.GeneralExecutionAdmission.Snapshot :=
        { language := itemLanguage, freeTypes := [], provider := { signatures := [], rows := [] } }
      let plan := Mettapedia.OSLF.MeTTaIL.GeneralExecutionAdmission.compile snapshot
        { sites := .rootOnly, ruleIndices := some [1], includeDerivedEquations := false }
      let job ← (Mettapedia.OSLF.MeTTaIL.GeneralRuleJobs.jobs plan [] (.base "Whole") rightBag).head?
      let trace : List Mettapedia.OSLF.MeTTaIL.EquationalScopedReceipts.Event :=
        [⟨[], .hashBag, [⟨0, false⟩]⟩]
      let captured : Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.Assignment :=
        [("item", ⟨[], 0, .apply (unitName true) []⟩)]
      let metaContext := fun _ : List TypeExpr => FreeTypeContext.ofList job.declaration.rule.typeContext
      let finish := fun frame => CollectionInputs.finishCollectionRule?
        Mettapedia.OSLF.MeTTaIL.GeneralPremise.DynamicProvider.empty
        plan [] (.base "Whole") job metaContext frame trace captured captured []
      pure ((finish (.authoredCollection 2)).isNone,
        (finish (.authoredCollection 3)).map fun (frame, receipt) => (frame, receipt.target))
    result = some (true, some (.authoredCollection 3, rightBag)) := by
  decide_cbv

/-- The two root rules both fire on a bag with an empty item, choosing
different declarations and producing different units. -/
theorem both_root_choices (base : BasePremiseEvaluator) :
    ∀ right, SortedStepAt base itemLanguage FreeTypeContext.empty 1 [] (.base "Whole")
      (.collection .hashBag [emptyItems] none) (itemRule right).right := by
  intro right
  refine RuleInstances.sortedStepAt_of_checkedReduct (ruleIndex := if right then 1 else 0)
    (matchIndex := 0) (scope := BinderScope.empty) (rule := itemRule right)
    (initial := [("item", emptyItems)]) (final := [("item", emptyItems)])
    ?_ ?_ ?_ (ruleTyping_of_check ?_) ?_ ?_
  · cases right <;> decide +kernel
  · cases right <;> decide +kernel
  · exact .nil _
  · cases right <;> decide +kernel
  · cases right <;> decide +kernel
  · cases right <;> decide +kernel

/-- A structural match against a right unit can finish only with the
right-sorted assignment. -/
theorem checked_reduct_uses_item_sort :
    let bindings := [("item", .apply (unitName true) [])]
    (matchPattern leftSchema rightBag)[0]? = some bindings ∧
      RuleInstances.checkedReduct? itemLanguage FreeTypeContext.empty [] BinderScope.empty
        (itemRule false) bindings = none ∧
      RuleInstances.checkedReduct? itemLanguage FreeTypeContext.empty [] BinderScope.empty
        (itemRule true) bindings = some (itemRule true).right := by
  decide +kernel

/-- The compiler's chosen process occurrence and the checked CCS frame read
the same declaration and hole sort for the `Tau` rule. -/
theorem ccs_tau_at_generated_site (base : BasePremiseEvaluator) :
    let elements := [tauSum, cnil]
    let site := (SiteData.here [] proc.2 tauSum).wrapCollection (.authoredCollection 1) .hashBag elements 0
    let source : Pattern := .collection .hashBag elements none
    site ∈ generate ccs proc.1 .all [] proc.2 source ∧
      viaChecked ccs proc.1 [] proc.2 source [.consume 0] = some site.typingFrames ∧
      typeAtVia ccs proc.2 source [.consume 0] site.typingFrames = some site.focusType ∧
      SortedFramedAt ccs (RuleInstances.Root base ccs) proc source [.consume 0] site.typingFrames
        (site.context.fill cnil) := by
  intro elements site source
  have generated : site ∈ generate ccs proc.1 .all [] proc.2 source := by decide +kernel
  have licensed := generate_sound ccs proc.1 .all [] proc.2 source site generated
  have read : typeAtVia ccs proc.2 source [.consume 0] site.typingFrames = some proc.2 := by
    decide +kernel
  have focus := RuleInstances.typeAtVia_focusType licensed rfl read
  have root : RuleInstances.Root base ccs proc site.focus cnil := by
    let bindings : Bindings := [("m", .collection .hashBag [] none), ("p", cnil)]
    rw [RuleInstances.root_iff_sortedStep]
    refine ⟨1, RuleInstances.sortedStepAt_of_checkedReduct (ruleIndex := 1) (matchIndex := 0)
      (rule := tauRule) (scope := BinderScope.empty) (initial := bindings) (final := bindings)
      (by decide +kernel) (by decide +kernel) ?_ (ruleTyping_of_check (by decide +kernel))
      (by decide +kernel) (by decide +kernel)⟩
    rw [tauRule_premises]
    exact .nil _
  have readFocus := read.trans (congrArg some focus)
  exact ⟨generated, by decide +kernel, readFocus, RuleInstances.sortedFramedAt_of_licensed
    licensed (bag_formed tauSum_formed) rfl readFocus (by intro i; simp) root⟩

/-- CCS's restriction port retains the ambient sort after opening the
bound name. The two paths read the same focus sort. -/
theorem ccs_restriction_port_scope :
    let ambient := [TypeExpr.base "Guard"]
    let domain := TypeExpr.base "Name"
    let body : Pattern := .lambda none tauSum
    let bodySite := (SiteData.here (domain :: ambient) proc.2 tauSum).wrapLambda none domain
    let site := bodySite.wrapApplication 3 "CNu" [body] 0
    let source : Pattern := .apply "CNu" [body]
    site ∈ generate ccs proc.1 .all ambient proc.2 source ∧
      RuleInstances.boundContext ambient site.typingFrames = site.focusBound ∧
      typeAtVia ccs proc.2 source [.port 0] site.typingFrames = some site.focusType := by
  intro ambient domain body bodySite site source
  have generated : site ∈ generate ccs proc.1 .all ambient proc.2 source := by decide +kernel
  have licensed := generate_sound ccs proc.1 .all ambient proc.2 source site generated
  have read : typeAtVia ccs proc.2 source [.port 0] site.typingFrames = some proc.2 := by decide +kernel
  exact ⟨generated, RuleInstances.boundContext_eq_focusBound licensed,
    read.trans (congrArg some (RuleInstances.typeAtVia_focusType licensed rfl read))⟩

/-- The wrapped CCS guard bag has a typed syntactic site. Its constructor
declares no congruence at that argument. -/
theorem ccs_guard_bag_has_no_argument_frame :
    let guards : Pattern := .collection .hashBag [tauNil] none
    let site := (SiteData.here [] (.collection .hashBag (.base "Guard")) guards).wrapApplication
      2 "CSum" [guards] 0
    site ∈ generate ccs proc.1 .all [] proc.2 tauSum ∧
      typeAtVia ccs proc.2 tauSum [.argument 0] site.typingFrames = none := by
  decide +kernel

/-- Matching erased collections can bind a value from the other carrier. -/
theorem erased_match_crosses_carrier :
    HasType language (FreeTypeContext.ofList [("item", .base "Left")]) [] leftSchema (.base "Whole") ∧
    HasType language FreeTypeContext.empty [] rightBag (.base "Whole") ∧
    MatchRel leftSchema rightBag [("item", .apply (unitName true) [])] ∧
    ¬ HasType language FreeTypeContext.empty [] (.apply (unitName true) []) (.base "Left") := by
  refine ⟨?_, ?_, matchPattern_iff_matchRel.mp (by decide +kernel), ?_⟩
  · exact .collectionConstructor (rule := outer false) (by simp [language]) (parameterName := "items") rfl
      (.cons (.fvar rfl) (.nil _ _))
  · exact .collectionConstructor (rule := outer true) (by simp [language]) (parameterName := "items") rfl
      (.cons (unit_typed true) (.nil _ _))
  · intro typed
    exact (by decide : TypeExpr.base "Left" ≠ TypeExpr.base "Right") (unit_sort true typed)

#print axioms choice_is_nondeterministic
#print axioms both_choices
#print axioms carrier_input_erasure
#print axioms erased_carrier_move
#print axioms declared_site_choices
#print axioms ccs_tau_at_generated_site
#print axioms ccs_restriction_port_scope
#print axioms ccs_guard_bag_has_no_argument_frame
#print axioms mixed_left_site_refused
#print axioms match_uses_right_declaration
#print axioms both_match_formations
#print axioms cross_carrier_match_refused
#print axioms retained_selection_at_its_carrier
#print axioms allocation_uses_binder_sort
#print axioms ccs_tau_collection_decisions
#print axioms typed_scope_refuses_erased_match
#print axioms checked_finish_retains_declaration
#print axioms both_root_choices
#print axioms checked_reduct_uses_item_sort
#print axioms erased_match_crosses_carrier

end Mettapedia.GSLT.Compilation.Uniform.CollectionChoiceControls
