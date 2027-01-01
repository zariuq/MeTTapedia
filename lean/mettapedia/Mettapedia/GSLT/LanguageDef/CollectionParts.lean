module

public import Mettapedia.GSLT.LanguageDef.LayeredAtSorts
public import Mettapedia.GSLT.LanguageDef.BagNormalFormTyping
public import Mettapedia.GSLT.LanguageDef.RestMatching

/-!
# Which parts of a collection a rewrite can meet

A constructor `{...}` for bags or sets that flatten makes no difference between `{P | Q | R}` and `{{P | Q} | R}`. If
its members are a context, `if S ~> T then {S | ...rest} ~> {T | ...rest}`, then `S` can be any part of the members, and
`n` members have `2ⁿ` parts. Does a rewrite have to be tried at each of them?

* **A rewrite that hands on the rest needs none** (`HandsOn.whole`). What
  `{l₁ | … | lₙ | ...rest} ~> {r₁ | … | rₘ | ...rest}` does to some of the members it also does to all of them, with the
  others in the rest. The rest may be named nowhere else, neither in the `lᵢ` and `rⱼ` nor in a condition. In a set a
  member that is taken may stay, because the rest can hold it as well.
* **A rewrite whose left side begins with another constructor** meets single members (`single_of_match`). If its left
  side is the unit, it meets the part without members.
* **A rewrite that lists its members**, each with a constructor of its own, and has no rest meets the parts with as many
  members (`exactly_of_match`).
* All parts are needed only for the rewrites that are left: those that drop the rest or use it otherwise, and those that
  list an unknown and have no rest, for an unknown stands for any number of members.

`reach` reads this from the two sides and the conditions of a rewrite, and `step_iff` puts it together: the steps of the
definition are the steps of single members, the rewrites of the whole collection, and the rewrites of the parts that
`reach` asks for.

This holds for every definition, whatever its other constructors, equations and rewrites are, for conditions of any
kind, also steps, below any binders (`bound`), and at any place in a term that steps go through (`StepIn.fill`). The
collection can have a unit or none, and it can be written bare or below the name of its constructor (`written`).

`CollectionMembers` counts the members of a given term, and `CollectionPartsControls` has examples.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CollectionParts

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (bindParameter)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ScopedPattern (isWellScopedListAt_eq_true_iff)
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.BagNormalForm (isObjectPatternList_iff hasCanonicalBinderMetadataList_iff
  elementsHaveType_iff)
open Mettapedia.GSLT.LanguageDef.LayeredDefinition (Alike Local conditionNames merge_alike merge_elsewhere
  matched_names)
open RestMatching

/-! ## Equality and steps below binders -/

/-- **Equal as terms of a type**, below binders of these types: by equations each of which is used at its own sort. -/
def EqualIn (base : BasePremiseEvaluator) (language : LanguageDef.Source) (bound : List TypeExpr) (type : TypeExpr) :
    Pattern → Pattern → Prop := Relation.EqvGen (SortedEquationContextStep base language bound type)

/-- **A step of the definition**, up to its equations. -/
def StepIn (base : BasePremiseEvaluator) (language : LanguageDef.Source) (bound : List TypeExpr) (type : TypeExpr)
    (first second : Pattern) : Prop :=
  ∃ source target, EqualIn base language bound type first source ∧ Step base language source target ∧
    EqualIn base language bound type target second

/-- A term of the type below these binders, without a free name and without an open rest. -/
abbrev Formed (language : LanguageDef.Source) (bound : List TypeExpr) (type : TypeExpr) (term : Pattern) : Prop :=
  OpenPatternWellSorted language FreeTypeContext.empty bound type term

/-! ## A constructor for collections -/

/-- **A collection as it is written**: bare, or below the name of its constructor. -/
def written (rule : GrammarRule) (kind : CollType) (members : List Pattern) (rest : Option String) : Pattern :=
  match rule.collectionRepresentation with
  | .bare => .collection kind members rest
  | .wrapped => .apply rule.label [.collection kind members rest]

theorem written_none (rule : GrammarRule) (kind : CollType) (members : List Pattern) :
    written rule kind members none = collectionValue rule kind members := by
  unfold written collectionValue
  cases rule.collectionRepresentation <;> rfl

/-- **A constructor for collections that flatten**, `{...}`: its members are terms of its own sort, `{{P | Q} | R}` is
`{P | Q | R}`, and it may have a unit. The second field says that no other constructor writes the same collections. -/
structure Carrier (language : LanguageDef.Source) (rule : GrammarRule) (kind : CollType) (unit : Option String) : Prop where
  law : AlgebraRule language rule kind ⟨true, unit⟩
  members : ∀ {bound : List TypeExpr} {terms : List Pattern} {rest : Option String},
    HasType language FreeTypeContext.empty bound (written rule kind terms rest) (.base rule.category) →
      ∀ term ∈ terms, HasType language FreeTypeContext.empty bound term (.base rule.category)

section Carriers

variable {language : LanguageDef.Source} {rule : GrammarRule} {kind : CollType} {unit : Option String}

/-- A bare collection: no other constructor of the sort takes a bare collection of this kind with members of another
type. -/
theorem carrier_of_bare (law : AlgebraRule language rule kind ⟨true, unit⟩)
    (bare : rule.collectionRepresentation = .bare)
    (only : ∀ other ∈ language.terms, other.category = rule.category → ∀ name elementType,
      other.bareParams = [.simple name (.collection kind elementType)] → elementType = .base rule.category) :
    Carrier language rule kind unit where
  law := law
  members typed := by
    simp only [written, bare] at typed
    rcases hasType_collection_inversion typed with ⟨_, same, _⟩ | ⟨other, name, _, listed, shape, same, elements⟩
    · cases same
    · injection same with same
      obtain rfl := only other listed same.symm name _ shape
      exact elementsHaveType_iff.mp elements

/-- A collection below the name of its constructor: no other constructor has this name. -/
theorem carrier_of_wrapped (law : AlgebraRule language rule kind ⟨true, unit⟩)
    (wrapped : rule.collectionRepresentation = .wrapped)
    (alone : ∀ other ∈ language.terms, other.label = rule.label → other = rule) :
    Carrier language rule kind unit where
  law := law
  members typed := by
    simp only [written, wrapped] at typed
    obtain ⟨other, listed, label, _, _, arguments⟩ := hasType_apply_inversion typed
    obtain rfl := alone other listed label.symm
    obtain ⟨name, shape⟩ := law.selfSorted
    rw [shape] at arguments
    cases arguments with
    | cons _ asked inner _ =>
      cases asked
      rcases hasType_collection_inversion inner with ⟨_, same, elements⟩ | ⟨_, _, _, _, _, same, _⟩
      · injection same with _ same
        subst same
        exact elementsHaveType_iff.mp elements
      · cases same

/-- **A collection is a term exactly when its members are**, and nothing is open in it. -/
theorem formed_iff (carrier : Carrier language rule kind unit) {bound : List TypeExpr} {terms : List Pattern}
    {rest : Option String} : Formed language bound (.base rule.category) (written rule kind terms rest) ↔
      rest = none ∧ ∀ term ∈ terms, Formed language bound (.base rule.category) term := by
  constructor
  · rintro ⟨typed, metadata, object, scopes⟩
    have each := carrier.members typed
    have facts : rest = none ∧ ∀ term ∈ terms, term.hasCanonicalBinderMetadata = true ∧ isObjectPattern term = true ∧
        ScopeSafeAt bound.length term := by
      unfold written at metadata object scopes
      cases mode : rule.collectionRepresentation <;>
        simp only [mode, Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
          hasCanonicalBinderMetadataList_iff, isObjectPattern, isObjectPatternList, Bool.and_true, Bool.and_eq_true,
          Option.isNone_iff_eq_none, isObjectPatternList_iff, ScopeSafeAt, Pattern.isWellScopedAt,
          Pattern.isWellScopedListAt, isWellScopedListAt_eq_true_iff] at metadata object scopes
      all_goals exact ⟨object.1, fun term inside => ⟨metadata term inside, object.2 term inside, scopes term inside⟩⟩
    exact ⟨facts.1, fun term inside => ⟨each term inside, facts.2 term inside⟩⟩
  · rintro ⟨rfl, each⟩
    have typed := carrier.law.value_hasType (bound := bound) (elementsHaveType_iff.mpr fun term inside =>
      (each term inside).1)
    rw [← written_none] at typed
    refine ⟨typed, ?_⟩
    unfold written
    cases mode : rule.collectionRepresentation <;>
      simp only [Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
        hasCanonicalBinderMetadataList_iff, isObjectPattern, isObjectPatternList, Bool.and_true, Bool.and_eq_true,
        Option.isNone_none, true_and, isObjectPatternList_iff, ScopeSafeAt, Pattern.isWellScopedAt,
        Pattern.isWellScopedListAt, isWellScopedListAt_eq_true_iff]
    all_goals exact ⟨fun term inside => (each term inside).2.1, fun term inside => (each term inside).2.2.1,
      fun term inside => (each term inside).2.2.2⟩

theorem formed_list (carrier : Carrier language rule kind unit) {bound : List TypeExpr} {terms : List Pattern} :
    Formed language bound (.base rule.category) (written rule kind terms none) ↔
      ∀ term ∈ terms, Formed language bound (.base rule.category) term := by
  rw [formed_iff carrier]
  exact ⟨fun both => both.2, fun each => ⟨rfl, each⟩⟩

end Carriers

/-! ## The laws of the collection -/

section Laws

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {rule : GrammarRule} {kind : CollType}
  {unit : Option String} {bound : List TypeExpr}

theorem EqualIn.formed {type : TypeExpr} {first second : Pattern}
    (equal : EqualIn base language bound type first second) :
    Formed language bound type first ↔ Formed language bound type second := sortedPath_carrier_iff equal

/-- Where the members of a collection stand. -/
theorem member_place (carrier : Carrier language rule kind unit) {before after : List Pattern} {term : Pattern}
    (typed : ∀ other ∈ before ++ term :: after,
      HasType language FreeTypeContext.empty bound other (.base rule.category)) :
    ∃ context : OneHoleContext, TypedAt language FreeTypeContext.empty term context bound (.base rule.category) bound
      (.base rule.category) ∧ ∀ other, context.fill other = written rule kind (before ++ other :: after) none := by
  have elements : ElementsHaveType language FreeTypeContext.empty bound
      (before ++ OneHoleContext.hole.fill term :: after) (.base rule.category) := elementsHaveType_iff.mpr typed
  have here := typed term (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨name, shape⟩ := carrier.law.selfSorted
  cases mode : rule.collectionRepresentation with
  | bare =>
    exact ⟨.collection kind before .hole after none, .collectionConstructor carrier.law.authored
      (by rw [GrammarRule.bareParams_of_bare _ mode, shape]) elements (.here here), fun other => by
        simp [written, mode, OneHoleContext.fill]⟩
  | wrapped =>
    refine ⟨.apply rule.label [] (.collection kind before .hole after none) [], .application carrier.law.authored
      (by simp [UsesBareCollection, GrammarRule.bareParams, mode]) ?_ (beforeParams := []) shape rfl rfl
      (.collection elements (.here here)), fun other => by simp [written, mode, OneHoleContext.fill]⟩
    rw [shape]
    exact .cons (expected := .collection kind (.base rule.category)) trivial rfl (.collection elements) .nil

/-- **An equal member makes an equal collection.** -/
theorem equal_member (carrier : Carrier language rule kind unit) {before after : List Pattern}
    (one : ∀ term ∈ before, Formed language bound (.base rule.category) term)
    (two : ∀ term ∈ after, Formed language bound (.base rule.category) term) {first second : Pattern}
    (equal : EqualIn base language bound (.base rule.category) first second) :
    EqualIn base language bound (.base rule.category) (written rule kind (before ++ first :: after) none)
      (written rule kind (before ++ second :: after) none) := by
  induction equal with
  | rel first second step =>
    obtain ⟨context, place, filled⟩ := member_place carrier (before := before) (after := after) (term := first) (by
      intro other inside
      rcases List.mem_append.mp inside with inside | inside
      · exact (one other inside).1
      · rcases List.mem_cons.mp inside with rfl | inside
        · exact step.source_typed
        · exact (two other inside).1)
    rw [← filled, ← filled]
    exact .rel _ _ (SortedEquationContextStep.fill place step)
  | refl _ => exact .refl _
  | symm _ _ _ earlier => exact .symm _ _ earlier
  | trans _ _ _ _ _ earlier later => exact .trans _ _ _ earlier later

theorem equal_first (carrier : Carrier language rule kind unit) {others : List Pattern}
    (formed : ∀ term ∈ others, Formed language bound (.base rule.category) term) {first second : Pattern}
    (equal : EqualIn base language bound (.base rule.category) first second) :
    EqualIn base language bound (.base rule.category) (written rule kind (first :: others) none)
      (written rule kind (second :: others) none) :=
  equal_member carrier (before := []) (fun _ inside => absurd inside List.not_mem_nil) formed equal

/-- A law of the collection, used at the top of a term. -/
theorem law_here {type : TypeExpr} {first second : Pattern}
    (typed : HasType language FreeTypeContext.empty bound first type)
    (derived : SortedDerivedInstance language bound type first second) :
    EqualIn base language bound type first second :=
  .rel _ _ (.inContext .hole (.here typed) derived.representationCompatible (.inr derived))

/-- The members of one collection as a member of a rule's constructor. -/
theorem collected (carrier : Carrier language rule kind unit) {terms : List Pattern}
    (formed : ∀ term ∈ terms, Formed language bound (.base rule.category) term) :
    CollectionTypedAt language rule kind terms := by
  obtain ⟨name, shape⟩ := carrier.law.selfSorted
  exact ⟨_, by rw [shape]; exact List.mem_singleton_self _, _, .here, _, _,
    .collection (elementsHaveType_iff.mpr fun term inside => (formed term inside).1)⟩

/-- A law of bags or of sets, whatever constructor they belong to, is a law of this constructor. -/
theorem equal_inner (carrier : Carrier language rule kind unit) {first second : List Pattern}
    (formed : ∀ term ∈ first, Formed language bound (.base rule.category) term)
    (derived : ∀ type, SortedDerivedInstance language bound type (.collection kind first none)
      (.collection kind second none)) :
    EqualIn base language bound (.base rule.category) (written rule kind first none)
      (written rule kind second none) := by
  obtain ⟨name, shape⟩ := carrier.law.selfSorted
  have elements : ElementsHaveType language FreeTypeContext.empty bound first (.base rule.category) :=
    elementsHaveType_iff.mpr fun term inside => (formed term inside).1
  have whole : HasType language FreeTypeContext.empty bound (.collection kind first none)
      (.collection kind (.base rule.category)) := .collection elements
  cases mode : rule.collectionRepresentation with
  | bare =>
    simp only [written, mode]
    exact law_here (carrier.law.collection_hasType mode elements) (derived _)
  | wrapped =>
    simp only [written, mode]
    refine .rel _ _ (.inContext (.apply rule.label [] .hole []) (.application carrier.law.authored
      (by simp [UsesBareCollection, GrammarRule.bareParams, mode]) ?_ (beforeParams := []) shape rfl rfl
      (.here whole)) (derived (.collection kind (.base rule.category))).representationCompatible (.inr (derived _)))
    rw [shape]
    exact .cons (expected := .collection kind (.base rule.category)) trivial rfl whole .nil

/-- **The order of the members of a bag or a set does not matter.** -/
theorem equal_perm (carrier : Carrier language rule kind unit) (unordered : kind ≠ .vec) {first second : List Pattern}
    (formed : ∀ term ∈ first, Formed language bound (.base rule.category) term) (same : first.Perm second) :
    EqualIn base language bound (.base rule.category) (written rule kind first none)
      (written rule kind second none) := by
  refine equal_inner carrier formed fun type => ?_
  have present := collected carrier formed
  cases kind with
  | vec => exact absurd rfl unordered
  | hashBag => exact .bagPerm carrier.law.authored present same
  | hashSet => exact .setPerm carrier.law.authored present same

/-- **A member of a set that is listed twice is one.** -/
theorem equal_twice (carrier : Carrier language rule .hashSet unit) {term : Pattern} {others : List Pattern}
    (formed : ∀ other ∈ term :: others, Formed language bound (.base rule.category) other) :
    EqualIn base language bound (.base rule.category) (written rule .hashSet (term :: term :: others) none)
      (written rule .hashSet (term :: others) none) := by
  have twice : ∀ other ∈ term :: term :: others, Formed language bound (.base rule.category) other :=
    fun other inside => formed other ((List.mem_cons.mp inside).elim (fun same => same ▸ List.mem_cons_self) id)
  exact equal_inner carrier twice fun type => .setDedup carrier.law.authored (collected carrier twice)

/-- **A collection that is a member is opened.** -/
theorem equal_flat (carrier : Carrier language rule kind unit) {before inner after : List Pattern}
    (formed : ∀ term ∈ before ++ inner ++ after, Formed language bound (.base rule.category) term) :
    EqualIn base language bound (.base rule.category)
      (written rule kind (before ++ written rule kind inner none :: after) none)
      (written rule kind (before ++ inner ++ after) none) := by
  have whole : Formed language bound (.base rule.category)
      (written rule kind (before ++ written rule kind inner none :: after) none) := by
    refine (formed_list carrier).mpr fun term inside => ?_
    rcases List.mem_append.mp inside with inside | inside
    · exact formed term (by simp [inside])
    · rcases List.mem_cons.mp inside with rfl | inside
      · exact (formed_list carrier).mpr fun other found => formed other (by simp [found])
      · exact formed term (by simp [inside])
  have derived := SortedDerivedInstance.flatten carrier.law rfl
    (elementsHaveType_iff.mpr fun term inside => (formed term inside).1)
  simp only [← written_none] at derived
  exact law_here whole.1 derived

/-- **A part of the members beside the others.** -/
theorem equal_part (carrier : Carrier language rule kind unit) {part others : List Pattern}
    (one : ∀ term ∈ part, Formed language bound (.base rule.category) term)
    (two : ∀ term ∈ others, Formed language bound (.base rule.category) term) :
    EqualIn base language bound (.base rule.category) (written rule kind (written rule kind part none :: others) none)
      (written rule kind (part ++ others) none) :=
  equal_flat carrier (before := []) fun term inside => by
    rcases List.mem_append.mp inside with inside | inside
    · exact one term inside
    · exact two term inside

/-- **A term is the collection of itself alone.** -/
theorem equal_alone (carrier : Carrier language rule kind unit) {term : Pattern}
    (formed : Formed language bound (.base rule.category) term) :
    EqualIn base language bound (.base rule.category) (written rule kind [term] none) term := by
  have derived := SortedDerivedInstance.singleton carrier.law rfl formed.1
  rw [← written_none] at derived
  exact law_here ((formed_list carrier).mpr fun other inside => by
    rw [List.mem_singleton.mp inside]; exact formed).1 derived

/-- **The unit is the empty collection.** -/
theorem equal_empty (carrier : Carrier language rule kind unit) {name : String} (named : unit = some name) :
    EqualIn base language bound (.base rule.category) (written rule kind [] none) (.apply name []) := by
  have derived := SortedDerivedInstance.emptyUnit (bound := bound) carrier.law named
  rw [← written_none] at derived
  exact law_here ((formed_list carrier).mpr fun _ inside => absurd inside List.not_mem_nil).1 derived

end Laws

/-! ## Conditions that do not name an unknown -/

section Conditions

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source}

/-- **A condition is answered alike** for bindings that differ only in names that it does not mention, also if it asks
for a step. -/
theorem premise_alike (answers : Local base) {away : String → Prop} {condition : Premise} :
    ∀ {fuel : ℕ} {bindings others result : Bindings}, (∀ name ∈ conditionNames condition, ¬ away name) →
      Alike away bindings others → PremiseAt base language fuel bindings condition result →
        ∃ other, PremiseAt base language fuel others condition other ∧ Alike away result other := by
  induction condition with
  | freshness fresh =>
    intro fuel bindings others result names alike holds
    cases holds with
    | freshness answered =>
      obtain ⟨other, there, alike⟩ := answers.alike (there := language) rfl names alike answered
      exact ⟨other, .freshness there, alike⟩
  | relationQuery relation arguments =>
    intro fuel bindings others result names alike holds
    cases holds with
    | relationQuery answered =>
      obtain ⟨other, there, alike⟩ := answers.alike (there := language) rfl names alike answered
      exact ⟨other, .relationQuery there, alike⟩
  | congruence source target =>
    intro fuel bindings others result names alike holds
    simp only [conditionNames, List.mem_append] at names
    cases holds with
    | congruence step matched merged =>
      rw [alike.apply fun name inside => names name (.inl inside)] at step
      obtain ⟨other, done, alike⟩ := merge_alike _ alike
        (fun entry inside => names _ (.inr (matched_names matched entry inside))) merged
      exact ⟨other, .congruence step matched done, alike⟩
  | scopedStep step =>
    intro fuel bindings others result names alike holds
    simp only [conditionNames, List.mem_append] at names
    cases holds with
    | scopedRoot closed step matched merged =>
      rw [alike.apply fun name inside => names name (.inl inside)] at step
      obtain ⟨other, done, alike⟩ := merge_alike _ alike
        (fun entry inside => names _ (.inr (matched_names matched entry inside))) merged
      exact ⟨other, .scopedRoot closed step matched done, alike⟩
  | forAll collection parameter body bodyAlike =>
    intro fuel bindings others result names alike holds
    simp only [conditionNames, List.mem_cons, forall_eq_or_imp] at names
    cases holds with
    | forAll found each =>
      have looked : others.lookup collection = bindings.lookup collection := by
        simp only [Bindings.lookup]
        rw [alike _ names.1]
      refine ⟨others, .forAll (looked ▸ found) ?_, alike⟩
      clear found
      rename_i elements
      induction elements with
      | nil => exact .nil
      | cons element elements more =>
        cases each with
        | cons first later =>
          obtain ⟨_, one, _⟩ := bodyAlike names.2.2 (alike.bindParameter parameter element) first
          exact .cons one (more later)

theorem premises_alike (answers : Local base) {away : String → Prop} {fuel : ℕ} : ∀ {conditions : List Premise}
    {bindings others result : Bindings}, (∀ condition ∈ conditions, ∀ name ∈ conditionNames condition, ¬ away name) →
      Alike away bindings others → PremisesAt base language fuel bindings conditions result →
        ∃ other, PremisesAt base language fuel others conditions other ∧ Alike away result other
  | [], _, others, _, _, alike, holds => by
      cases holds
      exact ⟨others, .nil _, alike⟩
  | condition :: conditions, _, _, _, names, alike, holds => by
      cases holds with
      | cons first later =>
        obtain ⟨middle, one, alike⟩ := premise_alike answers (names condition List.mem_cons_self) alike first
        obtain ⟨last, two, alike⟩ := premises_alike answers
          (fun other inside => names other (List.mem_cons_of_mem _ inside)) alike later
        exact ⟨last, .cons one two, alike⟩

/-- A condition does not bind a name that it does not mention. -/
theorem premise_elsewhere (answers : Local base) {fuel : ℕ} {condition : Premise} {bindings result : Bindings}
    {name : String} (absent : name ∉ conditionNames condition)
    (holds : PremiseAt base language fuel bindings condition result) :
    result.find? (·.1 == name) = bindings.find? (·.1 == name) := by
  cases holds with
  | freshness answered => exact answers.elsewhere rfl absent answered
  | relationQuery answered => exact answers.elsewhere rfl absent answered
  | forAll _ _ => rfl
  | congruence _ matched merged | scopedRoot _ _ matched merged =>
    refine merge_elsewhere _ (fun entry inside same => absent ?_) merged
    simp only [conditionNames, List.mem_append]
    exact .inr (same ▸ matched_names matched entry inside)

theorem premises_elsewhere (answers : Local base) {fuel : ℕ} {name : String} : ∀ {conditions : List Premise}
    {bindings result : Bindings}, (∀ condition ∈ conditions, name ∉ conditionNames condition) →
      PremisesAt base language fuel bindings conditions result →
        result.find? (·.1 == name) = bindings.find? (·.1 == name)
  | [], _, _, _, holds => by cases holds; rfl
  | condition :: conditions, _, _, absent, holds => by
      cases holds with
      | cons first later =>
        have last := premises_elsewhere answers (fun other inside => absent other (List.mem_cons_of_mem _ inside)) later
        exact last.trans (premise_elsewhere answers (absent condition List.mem_cons_self) first)

end Conditions

/-! ## A rewrite at the root of a term -/

/-- **A rewrite takes the whole term to another**: its left side matches, its conditions hold, and its right side is
built. The steps in its conditions use this much fuel. -/
def ContractsAt (base : BasePremiseEvaluator) (language : LanguageDef.Source) (fuel : ℕ) (rewrite : RewriteRule)
    (source target : Pattern) : Prop :=
  ∃ initial final, MatchRel rewrite.left source initial ∧
    PremisesAt base language fuel initial rewrite.premises final ∧ applyRuleBindings rewrite final = target

/-- **What a rewrite does to a term**, up to the equations. -/
def ContractsIn (base : BasePremiseEvaluator) (language : LanguageDef.Source) (bound : List TypeExpr) (type : TypeExpr)
    (rewrite : RewriteRule) (first second : Pattern) : Prop :=
  ∃ fuel source target, EqualIn base language bound type first source ∧
    ContractsAt base language fuel rewrite source target ∧ EqualIn base language bound type target second

section Contract

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {rule : GrammarRule} {kind : CollType}
  {unit : Option String} {bound : List TypeExpr} {rewrite : RewriteRule}

theorem stepAt_iff {fuel : ℕ} {source target : Pattern} : StepAt base language (fuel + 1) source target ↔
    ∃ rewrite ∈ language.rewrites, ContractsAt base language fuel rewrite source target := by
  constructor
  · intro step
    cases step with
    | rule listed matched premises result =>
      rw [matchPatternForRule_eq_syntactic] at matched
      rw [applyBindingsForRule_eq_syntactic] at result
      exact ⟨_, listed, _, _, matchPattern_iff_matchRel.mp matched, premises, result⟩
  · rintro ⟨rewrite, listed, initial, final, matched, premises, result⟩
    refine .rule listed (initialBindings := initial) (finalBindings := final) ?_ premises ?_
    · rw [matchPatternForRule_eq_syntactic]
      exact matchPattern_iff_matchRel.mpr matched
    · rw [applyBindingsForRule_eq_syntactic]
      exact result

theorem ContractsAt.step (listed : rewrite ∈ language.rewrites) {fuel : ℕ} {source target : Pattern}
    (contracts : ContractsAt base language fuel rewrite source target) : Step base language source target :=
  ⟨fuel + 1, stepAt_iff.mpr ⟨rewrite, listed, contracts⟩⟩

/-- A collection matches only collections of the same constructor. -/
theorem match_written (unordered : kind ≠ .vec) {takes : List Pattern} {rest : Option String} {source : Pattern}
    {bindings : Bindings} : MatchRel (written rule kind takes rest) source bindings ↔
      ∃ members tail, source = written rule kind members tail ∧ MatchBagRel takes rest kind members bindings := by
  unfold written
  cases rule.collectionRepresentation with
  | bare =>
    constructor
    · intro matched
      cases matched with
      | collection _ found => exact ⟨_, _, rfl, found⟩
      | vector _ | vectorRest _ _ => exact absurd rfl unordered
    · rintro ⟨members, tail, rfl, found⟩
      exact .collection unordered found
  | wrapped =>
    constructor
    · intro matched
      cases matched with
      | apply arguments _ =>
        cases arguments with
        | cons here later merged =>
          cases later
          rw [merge_nil, Option.some.injEq] at merged
          subst merged
          cases here with
          | collection _ found => exact ⟨_, _, rfl, found⟩
          | vector _ | vectorRest _ _ => exact absurd rfl unordered
    · rintro ⟨members, tail, rfl, found⟩
      exact .apply (.cons (.collection unordered found) .nil rfl) rfl

/-- What is built for a collection whose rest is known. -/
theorem build_written {sites : Pattern} {bindings : Bindings} {makes others : List Pattern} {rest : String}
    (found : bindings.find? (·.1 == rest) = some (rest, .collection kind others none)) :
    applyBindingsScoped sites bindings 0 (written rule kind makes (some rest)) =
      written rule kind (makes.map (applyBindingsScoped sites bindings 0) ++ others) none := by
  unfold written
  cases rule.collectionRepresentation <;>
    simp [applyBindingsScoped, applyBindingsScopedList_eq_map, restSplice_top found]

/-! ### A rest that is only handed on -/

/-- **The rewrite hands on the rest of a collection**: `{l₁ | … | lₙ | ...rest} ~> {r₁ | … | rₘ | ...rest}`, and the
rest is named nowhere else, neither in the forms nor in the conditions. -/
structure HandsOn (rule : GrammarRule) (kind : CollType) (rewrite : RewriteRule) (takes makes : List Pattern)
    (rest : String) : Prop where
  left : rewrite.left = written rule kind takes (some rest)
  right : rewrite.right = written rule kind makes (some rest)
  fresh : ∀ form ∈ takes ++ makes, rest ∉ form.freeFvarNames
  apart : ∀ condition ∈ rewrite.premises, rest ∉ conditionNames condition

theorem HandsOn.apart_names {takes makes : List Pattern} {rest : String}
    (hands : HandsOn rule kind rewrite takes makes rest) :
    ∀ condition ∈ rewrite.premises, ∀ name ∈ conditionNames condition, ¬ (fun name => name = rest) name := by
  rintro condition listed _ inside rfl
  exact hands.apart condition listed inside

/-- **What such a rewrite takes and makes**, without the others. -/
def Fits (base : BasePremiseEvaluator) (language : LanguageDef.Source) (fuel : ℕ) (rewrite : RewriteRule) (kind : CollType)
    (takes makes taken made : List Pattern) : Prop :=
  ∃ initial final, MatchBagRel takes none kind taken initial ∧
    PremisesAt base language fuel initial rewrite.premises final ∧
      made = makes.map (applyBindingsScoped rewrite.left final 0)

theorem alike_without (rest : String) (bindings : Bindings) :
    Alike (fun name => name = rest) bindings (without rest bindings) :=
  fun _ here => (find_without here bindings).symm

theorem build_alike {sites : Pattern} {rest : String} {first second : Bindings}
    (alike : Alike (fun name => name = rest) first second) {forms : List Pattern}
    (fresh : ∀ form ∈ forms, rest ∉ form.freeFvarNames) :
    forms.map (applyBindingsScoped sites first 0) = forms.map (applyBindingsScoped sites second 0) :=
  List.map_congr_left fun form inside => instance_same form 0 fun name found =>
    ⟨alike name fun same => fresh form inside (same ▸ found), rfl⟩

/-- **A step of such a rewrite, taken apart**: it takes some members, and the others stay. -/
theorem HandsOn.inverts (unordered : kind ≠ .vec) (answers : Local base) {takes makes : List Pattern} {rest : String}
    (hands : HandsOn rule kind rewrite takes makes rest) {fuel : ℕ} {source target : Pattern}
    (contracts : ContractsAt base language fuel rewrite source target) :
    ∃ members tail taken others made, source = written rule kind members tail ∧ (taken ++ others).Perm members ∧
      Fits base language fuel rewrite kind takes makes taken made ∧
        target = written rule kind (made ++ others) none := by
  obtain ⟨initial, final, matched, premises, rfl⟩ := contracts
  rw [hands.left, match_written unordered] at matched
  obtain ⟨members, tail, rfl, found⟩ := matched
  obtain ⟨taken, others, parts, part, known⟩ :=
    bag_split (fun form inside => hands.fresh form (List.mem_append_left _ inside)) found
  obtain ⟨other, holds, alike⟩ := premises_alike answers hands.apart_names (alike_without rest initial) premises
  have still : final.find? (·.1 == rest) = some (rest, .collection kind others none) :=
    (premises_elsewhere answers hands.apart premises).trans known
  refine ⟨members, tail, taken, others, _, rfl, parts, ⟨_, other, part, holds, rfl⟩, ?_⟩
  rw [applyRuleBindings, hands.right, build_written still,
    build_alike alike fun form inside => hands.fresh form (List.mem_append_right _ inside)]

/-- **It takes these members out of any collection**, whatever stands beside them. -/
theorem HandsOn.fires (unordered : kind ≠ .vec) (answers : Local base) {takes makes : List Pattern} {rest : String}
    (hands : HandsOn rule kind rewrite takes makes rest) {fuel : ℕ} {taken made others members : List Pattern}
    (fits : Fits base language fuel rewrite kind takes makes taken made) (parts : (taken ++ others).Perm members) :
    ∃ still : List Pattern, still.Perm others ∧ ContractsAt base language fuel rewrite
      (written rule kind members none) (written rule kind (made ++ still) none) := by
  obtain ⟨initial, final, matched, premises, rfl⟩ := fits
  obtain ⟨still, whole, order, found, plain, _, known⟩ :=
    bag_join (fun form inside => hands.fresh form (List.mem_append_left _ inside)) matched parts
  have alike : Alike (fun name => name = rest) initial whole := by
    rw [← plain]
    exact (alike_without rest whole).symm
  obtain ⟨other, holds, alike⟩ := premises_alike answers hands.apart_names alike premises
  have kept : other.find? (·.1 == rest) = some (rest, .collection kind still none) :=
    (premises_elsewhere answers hands.apart holds).trans known
  refine ⟨still, order, whole, other, ?_, holds, ?_⟩
  · rw [hands.left, match_written unordered]
    exact ⟨members, none, rfl, found⟩
  · rw [applyRuleBindings, hands.right, build_written kept,
      build_alike alike fun form inside => hands.fresh form (List.mem_append_right _ inside)]

/-- **What such a rewrite does to a part of the members it also does to all of them**, with the others in the rest. So
a step at a part is a step at the whole collection. -/
theorem HandsOn.whole (carrier : Carrier language rule kind unit) (unordered : kind ≠ .vec) (answers : Local base)
    {takes makes : List Pattern} {rest : String} (hands : HandsOn rule kind rewrite takes makes rest) {fuel : ℕ}
    {source target : Pattern} {others : List Pattern}
    (contracts : ContractsAt base language fuel rewrite source target)
    (one : Formed language bound (.base rule.category) source)
    (two : Formed language bound (.base rule.category) target)
    (rest : ∀ term ∈ others, Formed language bound (.base rule.category) term) :
    ContractsIn base language bound (.base rule.category) rewrite (written rule kind (source :: others) none)
      (written rule kind (target :: others) none) := by
  obtain ⟨members, tail, taken, left, made, rfl, parts, fits, rfl⟩ := hands.inverts unordered answers contracts
  obtain ⟨rfl, whole⟩ := (formed_iff carrier).mp one
  have made_formed := (formed_list carrier).mp two
  have parts : (taken ++ (left ++ others)).Perm (members ++ others) := by
    rw [← List.append_assoc]
    exact parts.append_right others
  obtain ⟨still, order, fires⟩ := hands.fires unordered answers fits parts
  have order : (made ++ still).Perm (made ++ left ++ others) := by
    rw [List.append_assoc]
    exact order.append_left made
  refine ⟨fuel, _, _, equal_part carrier whole rest, fires, ?_⟩
  refine .trans _ _ _ (equal_perm carrier unordered (fun term inside => ?_) order)
    (.symm _ _ (equal_part carrier made_formed rest))
  rcases List.mem_append.mp (order.mem_iff.mp inside) with inside | inside
  · exact made_formed term inside
  · exact rest term inside

/-! ### The congruence of the collection -/

/-- **The members of the collection are a context**: `if S ~> T then {S | ...rest} ~> {T | ...rest}`, under any three
names. -/
def Congruence (rule : GrammarRule) (kind : CollType) (rewrite : RewriteRule) : Prop :=
  ∃ source target rest, source ≠ target ∧ source ≠ rest ∧ target ≠ rest ∧
    rewrite.premises = [.congruence (.fvar source) (.fvar target)] ∧
    rewrite.left = written rule kind [.fvar source] (some rest) ∧
    rewrite.right = written rule kind [.fvar target] (some rest)

/-- It hands on the others too. -/
theorem Congruence.hands (congruence : Congruence rule kind rewrite) :
    ∃ source target rest, HandsOn rule kind rewrite [.fvar source] [.fvar target] rest ∧ source ≠ target ∧
      rewrite.premises = [.congruence (.fvar source) (.fvar target)] := by
  obtain ⟨source, target, rest, different, one, two, conditions, left, right⟩ := congruence
  refine ⟨source, target, rest, ⟨left, right, ?_, ?_⟩, different, conditions⟩
  · intro form inside
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · simpa [Pattern.freeFvarNames] using one.symm
    · simpa [Pattern.freeFvarNames] using two.symm
  · intro condition inside
    rw [conditions] at inside
    rw [List.mem_singleton.mp inside]
    simpa [conditionNames, Pattern.freeFvarNames] using ⟨one.symm, two.symm⟩

/-- **What the congruence takes and makes**: one member and what a step makes of it. -/
theorem congruence_fits {source target : String} (different : source ≠ target)
    (conditions : rewrite.premises = [.congruence (.fvar source) (.fvar target)]) {fuel : ℕ}
    {taken made : List Pattern} :
    Fits base language fuel rewrite kind [.fvar source] [.fvar target] taken made ↔
      ∃ member next, taken = [member] ∧ made = [next] ∧ StepAt base language fuel member next := by
  have apart : (source == target) = false := by simpa using different
  constructor
  · rintro ⟨initial, final, matched, premises, rfl⟩
    cases matched with
    | cons index bound here later merged =>
      generalize remain : taken.eraseIdx index = others at later
      cases later
      cases here
      rw [merge_nil, Option.some.injEq] at merged
      subst merged
      have only : taken = [taken[index]] := by
        have parts := List.getElem_cons_eraseIdx_perm bound
        rw [remain] at parts
        exact List.perm_singleton.mp parts.symm
      rw [conditions] at premises
      cases premises with
      | cons one last =>
        cases last
        cases one with
        | congruence step matched merged =>
          cases matchPattern_iff_matchRel.mp matched
          simp only [applyBindings, List.find?_cons, beq_self_eq_true] at step
          refine ⟨_, _, only, ?_, step⟩
          simp only [mergeBindings, List.foldlM_cons, List.foldlM_nil, List.find?_cons, apart, List.find?_nil,
            Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at merged
          subst merged
          simp [applyBindings]
  · rintro ⟨member, next, rfl, rfl, step⟩
    refine ⟨[(source, member)], [(target, next), (source, member)], .cons 0 (by simp) .fvar .nilNoRest rfl, ?_, ?_⟩
    · rw [conditions]
      refine .cons (.congruence (premiseBindings := [(target, next)]) ?_ (matchPattern_iff_matchRel.mpr .fvar) ?_)
        (.nil _)
      · simpa [applyBindings] using step
      · simp [mergeBindings, apart]
    · simp [applyBindings]

/-- **A step of one member is a step of the collection.** -/
theorem Congruence.fires (unordered : kind ≠ .vec) (answers : Local base) (listed : rewrite ∈ language.rewrites)
    (congruence : Congruence rule kind rewrite) {member next : Pattern} (step : Step base language member next)
    (others : List Pattern) : ∃ still : List Pattern, still.Perm others ∧ Step base language
      (written rule kind (member :: others) none) (written rule kind (next :: still) none) := by
  obtain ⟨fuel, step⟩ := step
  obtain ⟨source, target, rest, hands, different, conditions⟩ := congruence.hands
  obtain ⟨still, order, fires⟩ := hands.fires unordered answers (others := others)
    ((congruence_fits different conditions).mpr ⟨member, next, rfl, rfl, step⟩) (.refl _)
  exact ⟨still, order, fires.step listed⟩

/-- **A step by the congruence is a step of one member.** -/
theorem Congruence.inverts (unordered : kind ≠ .vec) (answers : Local base) (congruence : Congruence rule kind rewrite)
    {fuel : ℕ} {source target : Pattern} (contracts : ContractsAt base language fuel rewrite source target) :
    ∃ members tail member next others, source = written rule kind members tail ∧ (member :: others).Perm members ∧
      StepAt base language fuel member next ∧ target = written rule kind (next :: others) none := by
  obtain ⟨_, _, _, hands, different, conditions⟩ := congruence.hands
  obtain ⟨members, tail, taken, others, made, rfl, parts, fits, rfl⟩ := hands.inverts unordered answers contracts
  obtain ⟨member, next, rfl, rfl, step⟩ := (congruence_fits different conditions).mp fits
  exact ⟨members, tail, member, next, others, rfl, parts, step, rfl⟩

end Contract

/-! ## Which parts have to be asked for -/

/-- **One member**: a term that is neither a collection of this constructor nor its unit. -/
def Single (rule : GrammarRule) (kind : CollType) (unit : Option String) (term : Pattern) : Prop :=
  (∀ members rest, term ≠ written rule kind members rest) ∧ ∀ name, unit = some name → term ≠ .apply name []

/-- **The form begins with a constructor**, and this is neither the collection nor its unit. -/
def fixed (rule : GrammarRule) (kind : CollType) (unit : Option String) : Pattern → Bool
  | .apply label arguments => !(arguments.isEmpty && unit == some label) &&
      !(rule.collectionRepresentation == .wrapped && label == rule.label)
  | .collection other _ _ => !(rule.collectionRepresentation == .bare && other == kind)
  | .fvar _ | .subst _ _ => false
  | _ => true

/-- The members and the rest of a form that is written as a collection of this constructor. -/
def elements? (rule : GrammarRule) (kind : CollType) (form : Pattern) : Option (List Pattern × Option String) :=
  match rule.collectionRepresentation, form with
  | .bare, .collection other members rest => if other = kind then some (members, rest) else none
  | .wrapped, .apply label [.collection other members rest] =>
      if label = rule.label ∧ other = kind then some (members, rest) else none
  | _, _ => none

/-- **The parts of a collection at which a rewrite has to be tried**, besides the whole and the single members. -/
inductive Reach where
  /-- None. -/
  | none
  /-- Those with so many members. -/
  | exactly (count : ℕ)
  /-- All of them. -/
  | every
deriving DecidableEq, Repr

/-- The rewrite hands on the rest, and names it nowhere else. -/
def handsOn (rule : GrammarRule) (kind : CollType) (rewrite : RewriteRule) (takes : List Pattern) (rest : String) :
    Bool :=
  match elements? rule kind rewrite.right with
  | some (makes, some other) => other == rest && (takes ++ makes).all (fun form => !form.freeFvarNames.contains rest) &&
      rewrite.premises.all fun condition => !(conditionNames condition).contains rest
  | _ => false

/-- **The parts that a rewrite can meet**, read from its two sides:

* none, if its left side begins with another constructor, or if it is a collection whose rest is only handed on;
* those with as many members as it lists, if each of these begins with a constructor and there is no rest. A left side
  that is the unit lists none;
* all parts otherwise. -/
def reach (rule : GrammarRule) (kind : CollType) (unit : Option String) (rewrite : RewriteRule) : Reach :=
  if fixed rule kind unit rewrite.left then .none
  else if unit.any fun name => rewrite.left == .apply name [] then .exactly 0
  else match elements? rule kind rewrite.left with
    | some (takes, some rest) => if handsOn rule kind rewrite takes rest then .none else .every
    | some (takes, Option.none) => if takes.all (fixed rule kind unit) then .exactly takes.length else .every
    | Option.none => .every

/-- A part that has to be asked for. In a set a member may be listed more than once. -/
def Reach.asks (rule : GrammarRule) (kind : CollType) (unit : Option String) : Reach → List Pattern → Prop
  | .none, _ => False
  | .exactly count, part => part.length = count ∧ ∀ member ∈ part, Single rule kind unit member
  | .every, _ => True

section Parts

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {rule : GrammarRule} {kind : CollType}
  {unit : Option String} {bound : List TypeExpr} {rewrite : RewriteRule}

/-- What a form with a constructor of its own matches is one member. -/
theorem single_of_match {form term : Pattern} {bindings : Bindings} (good : fixed rule kind unit form = true)
    (matched : MatchRel form term bindings) : Single rule kind unit term := by
  unfold Single written
  cases matched with
  | fvar | subst _ _ _ => cases good
  | bvar | lambda _ | multiLambda _ => cases rule.collectionRepresentation <;> simp
  | @apply forms terms _ label arguments lengths =>
    simp only [fixed, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at good
    constructor
    · intro members rest
      cases mode : rule.collectionRepresentation with
      | bare => simp
      | wrapped =>
        intro same
        injection same with same _
        rcases good.2 with other | other
        · exact other mode
        · exact other same
    · rintro name rfl same
      injection same with same none
      subst none
      have empty : forms = [] := List.length_eq_zero_iff.mp lengths
      rcases good.1 with other | other
      · simp [empty] at other
      · exact other (by rw [same])
  | collection _ _ | vector _ | vectorRest _ _ =>
    simp only [fixed, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at good
    refine ⟨fun members rest => ?_, fun _ _ => by simp⟩
    cases mode : rule.collectionRepresentation with
    | wrapped => simp
    | bare =>
      intro same
      injection same with same _ _
      rcases good with other | other
      · exact other mode
      · exact other same

theorem elements_iff {form : Pattern} {members : List Pattern} {rest : Option String} :
    elements? rule kind form = some (members, rest) ↔ form = written rule kind members rest := by
  unfold elements? written
  cases rule.collectionRepresentation with
  | bare =>
    cases form with
    | collection other terms tail =>
      by_cases same : other = kind
      · simp [same]
      · simp [same]
    | _ => simp
  | wrapped =>
    constructor
    · intro read
      split at read
      · cases ‹CollectionRepresentation.wrapped = .bare›
      · rename_i label other terms tail _
        split at read
        · rename_i same
          obtain ⟨rfl, rfl⟩ := same
          simp only [Option.some.injEq, Prod.mk.injEq] at read
          obtain ⟨rfl, rfl⟩ := read
          rfl
        · cases read
      · cases read
    · rintro rfl
      simp

theorem hands_of_check {takes : List Pattern} {rest : String}
    (left : rewrite.left = written rule kind takes (some rest))
    (good : handsOn rule kind rewrite takes rest = true) : ∃ makes, HandsOn rule kind rewrite takes makes rest := by
  unfold handsOn at good
  split at good
  · rename_i makes other read
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at good
    obtain ⟨⟨rfl, fresh⟩, apart⟩ := good
    exact ⟨makes, left, elements_iff.mp read, fresh, apart⟩
  · cases good

/-- As many terms are taken as there are forms, and each of them matches one. -/
theorem taken_length {takes : List Pattern} : ∀ {taken : List Pattern} {bindings : Bindings},
    MatchBagRel takes none kind taken bindings → taken.length = takes.length := by
  induction takes with
  | nil => intro _ _ matched; cases matched; rfl
  | cons form takes earlier =>
    intro taken _ matched
    cases matched with
    | cons index bound _ later _ =>
      have fewer := earlier later
      rw [List.length_eraseIdx_of_lt bound] at fewer
      simp only [List.length_cons]
      omega

/-- **A rewrite that lists its members meets collections with as many**, and each of them is one member. A left side
that is the unit meets the unit, the collection without members. -/
theorem exactly_of_match (carrier : Carrier language rule kind unit) (unordered : kind ≠ .vec) {count : ℕ}
    (counted : reach rule kind unit rewrite = .exactly count) {source : Pattern} {bindings : Bindings}
    (matched : MatchRel rewrite.left source bindings) (formed : Formed language bound (.base rule.category) source) :
    ∃ part, part.length = count ∧ (∀ member ∈ part, Single rule kind unit member) ∧
      (∀ term ∈ part, Formed language bound (.base rule.category) term) ∧
        EqualIn base language bound (.base rule.category) (written rule kind part none) source := by
  unfold reach at counted
  split at counted
  · cases counted
  split at counted
  · rename_i _ same
    cases counted
    obtain ⟨name, named, same⟩ : ∃ name, unit = some name ∧ rewrite.left = .apply name [] := by
      cases unit with
      | none => simp at same
      | some name => exact ⟨name, rfl, by simpa using same⟩
    rw [same] at matched
    cases matched with
    | apply arguments _ =>
      cases arguments
      exact ⟨[], rfl, fun _ inside => absurd inside List.not_mem_nil,
        fun _ inside => absurd inside List.not_mem_nil, equal_empty carrier named⟩
  split at counted
  · split at counted <;> cases counted
  · rename_i takes read
    split at counted
    · rename_i good
      cases counted
      rw [elements_iff.mp read, match_written unordered] at matched
      obtain ⟨members, tail, rfl, found⟩ := matched
      obtain ⟨rfl, each⟩ := (formed_iff carrier).mp formed
      refine ⟨members, taken_length found, fun member inside => ?_, each, .refl _⟩
      obtain ⟨form, listed, _, here⟩ := matched_by found member inside
      exact single_of_match (List.all_eq_true.mp good form listed) here
    · cases counted
  · cases counted

/-- A rewrite that is tried at no part begins with a constructor, or hands on the rest. -/
theorem none_cases (nowhere : reach rule kind unit rewrite = .none) :
    fixed rule kind unit rewrite.left = true ∨ ∃ takes makes rest, HandsOn rule kind rewrite takes makes rest := by
  unfold reach at nowhere
  split at nowhere
  · rename_i good
    exact .inl good
  split at nowhere
  · cases nowhere
  split at nowhere
  · rename_i takes rest read
    split at nowhere
    · rename_i good
      obtain ⟨makes, hands⟩ := hands_of_check (elements_iff.mp read) good
      exact .inr ⟨takes, makes, rest, hands⟩
    · cases nowhere
  · split at nowhere <;> cases nowhere
  · cases nowhere

/-- **What a rewrite meets**: one member, or a collection whose rest it hands on, or a part that has to be asked for. -/
theorem meets (carrier : Carrier language rule kind unit) (unordered : kind ≠ .vec) {fuel : ℕ} {source target : Pattern}
    (contracts : ContractsAt base language fuel rewrite source target)
    (formed : Formed language bound (.base rule.category) source) :
    Single rule kind unit source ∨ (∃ takes makes rest, HandsOn rule kind rewrite takes makes rest) ∨
      ∃ part, (reach rule kind unit rewrite).asks rule kind unit part ∧
        (∀ term ∈ part, Formed language bound (.base rule.category) term) ∧
          EqualIn base language bound (.base rule.category) (written rule kind part none) source := by
  obtain ⟨initial, _, matched, _, _⟩ := contracts
  cases reached : reach rule kind unit rewrite with
  | none => exact (none_cases reached).imp (fun good => single_of_match good matched) .inl
  | exactly count =>
    obtain ⟨part, length, single, each, same⟩ :=
      exactly_of_match (base := base) carrier unordered reached matched formed
    exact .inr (.inr ⟨part, ⟨length, single⟩, each, same⟩)
  | every =>
    exact .inr (.inr ⟨[source], trivial, fun term inside => by rw [List.mem_singleton.mp inside]; exact formed,
      equal_alone carrier formed⟩)

/-! ## The steps of the definition -/

/-- **A step at one member, or at a part of the members**, beside the others:

* a member goes to another term by any step of the definition;
* or a rewrite, other than the congruence of the collection, takes some of the members together, and these are all of
  them, or a part that is asked for. -/
def AtParts (base : BasePremiseEvaluator) (language : LanguageDef.Source) (rule : GrammarRule) (kind : CollType)
    (unit : Option String) (bound : List TypeExpr) (asked : RewriteRule → List Pattern → Prop)
    (first second : Pattern) : Prop :=
  (∃ member next others, Single rule kind unit member ∧
    EqualIn base language bound (.base rule.category) first (written rule kind (member :: others) none) ∧
      StepIn base language bound (.base rule.category) member next ∧
        EqualIn base language bound (.base rule.category) (written rule kind (next :: others) none) second) ∨
  ∃ rewrite ∈ language.rewrites, ¬ Congruence rule kind rewrite ∧ ∃ part others next,
    (others = [] ∨ asked rewrite part) ∧
    EqualIn base language bound (.base rule.category) first (written rule kind (part ++ others) none) ∧
      ContractsIn base language bound (.base rule.category) rewrite (written rule kind part none) next ∧
        EqualIn base language bound (.base rule.category) (written rule kind (next :: others) none) second

variable {asked : RewriteRule → List Pattern → Prop}

theorem AtParts.congr {first second third fourth : Pattern}
    (one : EqualIn base language bound (.base rule.category) first second)
    (found : AtParts base language rule kind unit bound asked second third)
    (two : EqualIn base language bound (.base rule.category) third fourth) :
    AtParts base language rule kind unit bound asked first fourth := by
  rcases found with ⟨member, next, others, single, start, step, done⟩ |
    ⟨rewrite, listed, apart, part, others, next, which, start, step, done⟩
  · exact .inl ⟨member, next, others, single, .trans _ _ _ one start, step, .trans _ _ _ done two⟩
  · exact .inr ⟨rewrite, listed, apart, part, others, next, which, .trans _ _ _ one start, step, .trans _ _ _ done two⟩

/-- A step at a part of the collection `first` is a step at a part of `{first | others}`. -/
theorem AtParts.beside (carrier : Carrier language rule kind unit) (unordered : kind ≠ .vec) (answers : Local base)
    {first second : Pattern} {others : List Pattern}
    (found : AtParts base language rule kind unit bound
      (fun rewrite part => (reach rule kind unit rewrite).asks rule kind unit part) first second)
    (one : Formed language bound (.base rule.category) first)
    (two : Formed language bound (.base rule.category) second)
    (formed : ∀ term ∈ others, Formed language bound (.base rule.category) term) :
    AtParts base language rule kind unit bound
      (fun rewrite part => (reach rule kind unit rewrite).asks rule kind unit part)
      (written rule kind (first :: others) none) (written rule kind (second :: others) none) := by
  -- Whatever stands beside a part of the first stands beside the others too.
  have wider : ∀ {whole : Pattern} {inner : List Pattern}, Formed language bound (.base rule.category) whole →
      EqualIn base language bound (.base rule.category) whole (written rule kind inner none) →
        EqualIn base language bound (.base rule.category) (written rule kind (whole :: others) none)
          (written rule kind (inner ++ others) none) := fun known equal =>
    .trans _ _ _ (equal_first carrier formed equal)
      (equal_part carrier ((formed_list carrier).mp (equal.formed.mp known)) formed)
  rcases found with ⟨member, next, beside, single, start, step, done⟩ |
    ⟨rewrite, listed, apart, part, beside, next, which, start, step, done⟩
  · exact .inl ⟨member, next, beside ++ others, single, wider one start, step,
      .symm _ _ (wider two (.symm _ _ done))⟩
  · rcases which with rfl | which
    · -- The rewrite takes the whole of the first.
      rw [List.append_nil] at start
      obtain ⟨fuel, source, target, here, contracts, there⟩ := step
      have next_formed : Formed language bound (.base rule.category) next :=
        (formed_list carrier).mp (done.formed.mpr two) next List.mem_cons_self
      have start : EqualIn base language bound (.base rule.category) first source := .trans _ _ _ start here
      have done : EqualIn base language bound (.base rule.category) target second :=
        .trans _ _ _ there (.trans _ _ _ (.symm _ _ (equal_alone carrier next_formed)) done)
      have source_formed := start.formed.mp one
      have target_formed := done.formed.mpr two
      have left := equal_first carrier formed start
      have right := equal_first carrier formed done
      rcases meets carrier unordered contracts source_formed with single | ⟨takes, makes, rest, hands⟩ |
        ⟨asked, good, each, same⟩
      · exact .inl ⟨source, target, others, single, left,
          ⟨source, target, .refl _, contracts.step listed, .refl _⟩, right⟩
      · have whole := hands.whole carrier unordered answers contracts source_formed target_formed formed
        have all : Formed language bound (.base rule.category) (written rule kind (target :: others) none) :=
          (formed_list carrier).mpr fun term inside => by
            rcases List.mem_cons.mp inside with rfl | inside
            · exact target_formed
            · exact formed term inside
        exact .inr ⟨rewrite, listed, apart, source :: others, [], _, .inl rfl, by rwa [List.append_nil], whole,
          .trans _ _ _ (equal_alone carrier all) right⟩
      · refine .inr ⟨rewrite, listed, apart, asked, others, target, .inr good, ?_,
          ⟨fuel, source, target, same, contracts, .refl _⟩, right⟩
        exact .trans _ _ _ left (wider source_formed (.symm _ _ same))
    · refine .inr ⟨rewrite, listed, apart, part, beside ++ others, next, .inr which, ?_, step,
        .symm _ _ (wider two (.symm _ _ done))⟩
      rw [← List.append_assoc]
      exact wider one start

/-- **Every step is one at a single member, at the whole collection, or at a part that is asked for.** -/
theorem atParts_of_step (carrier : Carrier language rule kind unit) (unordered : kind ≠ .vec) (answers : Local base) :
    ∀ (fuel : ℕ) {source target : Pattern}, StepAt base language fuel source target →
      Formed language bound (.base rule.category) source → Formed language bound (.base rule.category) target →
        AtParts base language rule kind unit bound
          (fun rewrite part => (reach rule kind unit rewrite).asks rule kind unit part) source target
  | 0, _, _, step, _, _ => by cases step
  | fuel + 1, source, target, step, one, two => by
      obtain ⟨rewrite, listed, contracts⟩ := stepAt_iff.mp step
      by_cases congruence : Congruence rule kind rewrite
      · obtain ⟨members, tail, member, next, others, rfl, parts, inner, rfl⟩ :=
          congruence.inverts unordered answers contracts
        obtain ⟨rfl, each⟩ := (formed_iff carrier).mp one
        have made := (formed_list carrier).mp two
        have formed : ∀ term ∈ member :: others, Formed language bound (.base rule.category) term :=
          fun term inside => each term (parts.mem_iff.mp inside)
        have found := atParts_of_step carrier unordered answers fuel inner (formed member List.mem_cons_self)
          (made next List.mem_cons_self)
        exact .congr (.symm _ _ (equal_perm carrier unordered formed parts))
          (found.beside carrier unordered answers (formed member List.mem_cons_self) (made next List.mem_cons_self)
            fun term inside => formed term (List.mem_cons_of_mem _ inside)) (.refl _)
      · exact .inr ⟨rewrite, listed, congruence, [source], [], target, .inl rfl, .symm _ _ (equal_alone carrier one),
          ⟨fuel, source, target, equal_alone carrier one, contracts, .refl _⟩, equal_alone carrier two⟩

/-- **A step of a part is a step of the collection**, if its members are a context. -/
theorem step_beside (carrier : Carrier language rule kind unit) (unordered : kind ≠ .vec) (answers : Local base)
    (context : ∃ rewrite ∈ language.rewrites, Congruence rule kind rewrite) {first second member next : Pattern}
    {others : List Pattern} (one : Formed language bound (.base rule.category) first)
    (two : Formed language bound (.base rule.category) second)
    (start : EqualIn base language bound (.base rule.category) first (written rule kind (member :: others) none))
    (step : StepIn base language bound (.base rule.category) member next)
    (done : EqualIn base language bound (.base rule.category) (written rule kind (next :: others) none) second) :
    StepIn base language bound (.base rule.category) first second := by
  obtain ⟨congruent, present, congruence⟩ := context
  obtain ⟨source, target, here, step, there⟩ := step
  have later := fun term inside => (formed_list carrier).mp (start.formed.mp one) term (List.mem_cons_of_mem _ inside)
  obtain ⟨still, order, fires⟩ := congruence.fires unordered answers present step others
  have done := Relation.EqvGen.trans _ _ _ (equal_first carrier later there) done
  refine ⟨_, _, .trans _ _ _ start (equal_first carrier later here), fires, .trans _ _ _
    (equal_perm carrier unordered (fun term inside => ?_) (order.cons target)) done⟩
  exact (formed_list carrier).mp (EqualIn.formed done |>.mpr two) term ((order.cons target).mem_iff.mp inside)

theorem ContractsIn.step {first second : Pattern} (listed : rewrite ∈ language.rewrites)
    (contracts : ContractsIn base language bound (.base rule.category) rewrite first second) :
    StepIn base language bound (.base rule.category) first second := by
  obtain ⟨fuel, source, target, here, contracts, there⟩ := contracts
  exact ⟨source, target, here, contracts.step listed, there⟩

/-- **A rewrite of a part is a step of the collection**, if its members are a context. -/
theorem contracts_beside (carrier : Carrier language rule kind unit) (unordered : kind ≠ .vec) (answers : Local base)
    (context : ∃ rewrite ∈ language.rewrites, Congruence rule kind rewrite) {first second next : Pattern}
    {part others : List Pattern} (listed : rewrite ∈ language.rewrites)
    (one : Formed language bound (.base rule.category) first)
    (two : Formed language bound (.base rule.category) second)
    (start : EqualIn base language bound (.base rule.category) first (written rule kind (part ++ others) none))
    (contracts : ContractsIn base language bound (.base rule.category) rewrite (written rule kind part none) next)
    (done : EqualIn base language bound (.base rule.category) (written rule kind (next :: others) none) second) :
    StepIn base language bound (.base rule.category) first second := by
  have formed := (formed_list carrier).mp (start.formed.mp one)
  exact step_beside carrier unordered answers context one two (.trans _ _ _ start (.symm _ _ (equal_part carrier
    (fun term inside => formed term (List.mem_append_left _ inside))
    (fun term inside => formed term (List.mem_append_right _ inside))))) (contracts.step listed) done

/-- **A step at any part is a step of the definition**, if the members of the collection are a context. -/
theorem step_of_atParts (carrier : Carrier language rule kind unit) (unordered : kind ≠ .vec) (answers : Local base)
    (context : ∃ rewrite ∈ language.rewrites, Congruence rule kind rewrite) {first second : Pattern}
    (found : AtParts base language rule kind unit bound asked first second)
    (one : Formed language bound (.base rule.category) first)
    (two : Formed language bound (.base rule.category) second) :
    StepIn base language bound (.base rule.category) first second := by
  rcases found with ⟨member, next, others, _, start, step, done⟩ |
    ⟨rewrite, listed, _, part, others, next, _, start, contracts, done⟩
  · exact step_beside carrier unordered answers context one two start step done
  · exact contracts_beside carrier unordered answers context listed one two start contracts done

/-- **Where the steps of a definition can happen in a collection.** The members of `{...}` are a context, so every part
of the members is a place for a step. But a step of the definition, up to its equations, is

* a step of a single member beside the others,
* a rewrite of the whole collection,
* or a rewrite of a part that `reach` asks for: a part with so many members if the rewrite lists that many, each with a
  constructor of its own, and any part only if the rewrite drops the rest, uses it otherwise, or lists an unknown
  without a rest.

A rewrite that begins with another constructor, or that hands on the rest, is not tried at any other part. -/
theorem step_iff (carrier : Carrier language rule kind unit) (unordered : kind ≠ .vec) (answers : Local base)
    (context : ∃ rewrite ∈ language.rewrites, Congruence rule kind rewrite) {first second : Pattern}
    (one : Formed language bound (.base rule.category) first)
    (two : Formed language bound (.base rule.category) second) :
    StepIn base language bound (.base rule.category) first second ↔
      AtParts base language rule kind unit bound
        (fun rewrite part => (reach rule kind unit rewrite).asks rule kind unit part) first second := by
  refine ⟨?_, fun found => step_of_atParts carrier unordered answers context found one two⟩
  rintro ⟨source, target, start, ⟨fuel, step⟩, done⟩
  exact .congr start (atParts_of_step carrier unordered answers fuel step (start.formed.mp one)
    (done.formed.mpr two)) done

/-- **The parts that are not asked for add nothing.** -/
theorem every_part_iff (carrier : Carrier language rule kind unit) (unordered : kind ≠ .vec) (answers : Local base)
    (context : ∃ rewrite ∈ language.rewrites, Congruence rule kind rewrite) {first second : Pattern}
    (one : Formed language bound (.base rule.category) first)
    (two : Formed language bound (.base rule.category) second) :
    AtParts base language rule kind unit bound (fun _ _ => True) first second ↔
      AtParts base language rule kind unit bound
        (fun rewrite part => (reach rule kind unit rewrite).asks rule kind unit part) first second :=
  ⟨fun found => (step_iff carrier unordered answers context one two).mp
      (step_of_atParts carrier unordered answers context found one two),
    fun found => by
      rcases found with one | ⟨rewrite, listed, apart, part, others, next, _, rest⟩
      · exact .inl one
      · exact .inr ⟨rewrite, listed, apart, part, others, next, .inr trivial, rest⟩⟩

end Parts

/-! ## At any place in a term -/

section Places

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {bound outer : List TypeExpr} {type : TypeExpr}
  {sort : String} {context : OneHoleContext}

/-- What is equal at a place of a sort is equal in the whole term. -/
theorem EqualIn.fill {first second : Pattern}
    (place : TypedAt language FreeTypeContext.empty first context outer type bound (.base sort))
    (equal : EqualIn base language bound (.base sort) first second) :
    EqualIn base language outer type (context.fill first) (context.fill second) := by
  have any : ∀ other, HasType language FreeTypeContext.empty bound other (.base sort) →
      TypedAt language FreeTypeContext.empty other context outer type bound (.base sort) := by
    intro other typed
    have here := place.focus_typed
    refine place.replaceAt (representationCompatible_of_not_binder other ?_ ?_) typed
    · rintro binder body rfl
      cases here
    · rintro arity binders body rfl
      cases here
  clear place
  induction equal with
  | rel _ _ step => exact .rel _ _ (SortedEquationContextStep.fill (any _ step.source_typed) step)
  | refl _ => exact .refl _
  | symm _ _ _ earlier => exact .symm _ _ earlier
  | trans _ _ _ _ _ earlier later => exact .trans _ _ _ earlier later

/-- **A step at a place is a step of the whole term**, if steps go through what stands around it. So where the steps of
a collection happen (`step_iff`) is the same wherever the collection stands. -/
theorem StepIn.fill {first second : Pattern}
    (place : TypedAt language FreeTypeContext.empty first context outer type bound (.base sort))
    (through : ∀ {source target}, Step base language source target →
      Step base language (context.fill source) (context.fill target))
    (step : StepIn base language bound (.base sort) first second)
    (formed : Formed language bound (.base sort) second) :
    StepIn base language outer type (context.fill first) (context.fill second) := by
  obtain ⟨source, target, start, step, done⟩ := step
  refine ⟨_, _, start.fill place, through step, ?_⟩
  refine .symm _ _ (EqualIn.fill (first := second)
    (place.replaceAt (representationCompatible_of_not_binder second ?_ ?_) formed.1) (.symm _ _ done))
  all_goals
    have here := place.focus_typed
    intros
    rintro rfl
    cases here

end Places

/-! ## For any equations -/

section AnyEquations

variable {relations : RelationEnv} {language : LanguageDef.Source} {equations : List Equation} {bound : List TypeExpr}
  {type : TypeExpr}

/-- The definition with these equations instead of its own. -/
abbrev withEquations (language : LanguageDef.Source) (equations : List Equation) : LanguageDef.Source :=
  { language with equations := equations }

/-- The same rewrites take the same steps. -/
theorem stepAt_same {here there : LanguageDef.Source} (rewrites : here.rewrites = there.rewrites) : ∀ (fuel : ℕ)
    {source target : Pattern}, StepAt (engineBasePremises relations) here fuel source target →
      StepAt (engineBasePremises relations) there fuel source target := by
  intro fuel
  induction fuel with
  | zero => intro _ _ step; cases step
  | succ fuel earlier =>
    intro source target step
    obtain ⟨rewrite, listed, initial, final, matched, premises, result⟩ := stepAt_iff.mp step
    refine stepAt_iff.mpr ⟨rewrite, rewrites ▸ listed, initial, final, matched, premises.imp ?_ ?_ earlier, result⟩
    · intro _ _ _ inside
      rwa [engineBasePremises_language_independent relations there here]
    · intro _ _ _ _ inside
      rwa [engineBasePremises_language_independent relations there here]

theorem premisesAt_same {here there : LanguageDef.Source} (rewrites : here.rewrites = there.rewrites) {fuel : ℕ}
    {conditions : List Premise} {initial final : Bindings}
    (holds : PremisesAt (engineBasePremises relations) here fuel initial conditions final) :
    PremisesAt (engineBasePremises relations) there fuel initial conditions final := by
  refine holds.imp ?_ ?_ (stepAt_same rewrites fuel)
  · intro _ _ _ inside
    rwa [engineBasePremises_language_independent relations there here]
  · intro _ _ _ _ inside
    rwa [engineBasePremises_language_independent relations there here]

/-- **An instance of an equation needs only this equation**, the constructors, and the rewrites for its conditions. -/
theorem instance_wider {here there : LanguageDef.Source} (terms : here.terms ⊆ there.terms)
    (rewrites : here.rewrites = there.rewrites) (equations : here.equations ⊆ there.equations)
    {bound : List TypeExpr} {type : TypeExpr} {first second : Pattern}
    (used : SortedEquationInstance (engineBasePremises relations) here bound type first second) :
    SortedEquationInstance (engineBasePremises relations) there bound type first second := by
  obtain ⟨fuel, used⟩ := used
  refine ⟨fuel, ?_⟩
  cases used with
  | oriented listed raw source matched premises typed sorted spliced applied =>
    refine .oriented (equations listed) raw (openSorted_of_terms_subset terms source) matched
      (premisesAt_same rewrites premises) (ruleTyping_of_terms_subset terms typed)
      (fun name type inside => openSorted_of_terms_subset terms (sorted name type inside)) spliced ?_
    rw [← applied, applyBindingsForRule_eq_syntactic, applyBindingsForRule_eq_syntactic]
  | declared listed raw premises declared source matched typed sorted spliced reduct =>
    exact .declared (equations listed) raw premises declared (openSorted_of_terms_subset terms source) matched
      ⟨scoped_of_terms_subset terms typed.left, LayeredDefinition.declared_of_terms_subset terms typed.right,
        typed.canonical, typed.bound, typed.binding, typed.occurrences⟩
      (fun name type inside => openSorted_of_terms_subset terms (sorted name type inside)) spliced reduct

/-- What is equal by some of the equations is equal. -/
theorem EqualIn.wider {here there : LanguageDef.Source} (terms : here.terms ⊆ there.terms)
    (rewrites : here.rewrites = there.rewrites) (equations : here.equations ⊆ there.equations)
    {first second : Pattern} (equal : EqualIn (engineBasePremises relations) here bound type first second) :
    EqualIn (engineBasePremises relations) there bound type first second :=
  Relation.EqvGen.mono (fun _ _ step => by
    cases step with
    | inContext context selected compatible law =>
      exact .inContext context (LayeredDefinition.typedAt_mono terms selected) compatible
        (law.imp (instance_wider terms rewrites equations) (LayeredDefinition.law_mono terms))) _ _ equal

/-- **The rewrites of a definition take the same steps whatever its equations are.** The equations are used before and
after a step. -/
theorem step_withEquations {source target : Pattern} :
    Step (engineBasePremises relations) (withEquations language equations) source target ↔
      Step (engineBasePremises relations) language source target :=
  ⟨fun ⟨fuel, step⟩ => ⟨fuel, stepAt_same (here := withEquations language equations) (there := language) rfl fuel step⟩,
    fun ⟨fuel, step⟩ => ⟨fuel, stepAt_same (here := language) (there := withEquations language equations) rfl fuel
      step⟩⟩

/-- **A definition with many equations.** Its steps are those of the same rewrites with only some of its equations, for
instance the laws of its collections alone, and all its equations before and after. So `step_iff` for the definition
with these equations says where every step happens. -/
theorem stepIn_iff_withEquations (some : equations ⊆ language.equations) {first second : Pattern} :
    StepIn (engineBasePremises relations) language bound type first second ↔
      ∃ before after, EqualIn (engineBasePremises relations) language bound type first before ∧
        StepIn (engineBasePremises relations) (withEquations language equations) bound type before after ∧
          EqualIn (engineBasePremises relations) language bound type after second := by
  have wider : ∀ {one two : Pattern},
      EqualIn (engineBasePremises relations) (withEquations language equations) bound type one two →
        EqualIn (engineBasePremises relations) language bound type one two :=
    EqualIn.wider (here := withEquations language equations) (there := language) (fun _ listed => listed) rfl some
  constructor
  · rintro ⟨source, target, start, step, done⟩
    exact ⟨source, target, start, ⟨source, target, .refl _, step_withEquations.mpr step, .refl _⟩, done⟩
  · rintro ⟨before, after, start, ⟨source, target, one, step, two⟩, done⟩
    exact ⟨source, target, .trans _ _ _ start (wider one), step_withEquations.mp step, .trans _ _ _ (wider two) done⟩

end AnyEquations

end Mettapedia.GSLT.LanguageDef.CollectionParts
