module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CanonicalCaptureSteps
public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseSchemaInstantiationObjects
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.PresentedColumns

/-!
# Set rules modulo the set laws at every boundary

Under the either reading a language's semantics holds modulo its laws everywhere. A rule may fire at any presentation
of a state, and inside a step every internal boundary reads terms modulo the set laws: a premise steps any
presentation of its child, its target is matched at any presentation of the step's result, and a relation's answers
are matched at any presentations of their values (`RuleReading.modulo`: the equational internal boundary policy with
the equivalence of terms with one canonical form, `canonSetoid`).

A hereditary set language has canonical forms for this reading, with presentations listed under bounds by depth
(`moduloForms`), whatever its rules' premises are: step premises from any schema, relation queries over metavariables
in a relation environment that answers alike requests alike, freshness conditions, and universally quantified
premises.

- **Object terms** (`captures_object`, `applyBindingsScoped_object`): the captures of an object term are object terms,
  and a schema whose collection rests are rests of the rule's left side instantiates to an object term.
- **Every step modulo the set laws is listed** (`modulo_listed`), by induction on the size of its witness. The match
  moves to a listed presentation with canonical captures (`capture_transfer_object`), and each premise moves with it
  (`premise_listed`):
  - a step premise's child keeps its class, so its step is matched first, at a listed presentation of the child (the
    induction), and its target's match moves to a listed presentation of the result;
  - a relation is answered alike at the canonical request and matched at canonical answers;
  - a freshness condition reads the same names;
  - a quantified premise holds at each canonical member as it holds at a member of the same class.
- **Coherence** (`modulo_coherent`, `moduloForms`): the front door's canonical forms for the reading.
- **Listing by table** (`tabledFormsAt`): where a premise's child has the class of its term (`{x, x}` of `{x}`),
  derivations nest without bound and no fuel lists them all. A table of the region reached from the asked term lists
  them; it is certified once (`PresentedCalls.certified`: every entry checks, and a round adds nothing), and its forms keep the
  rule labels (`tabled_coherent`).

A quantified premise whose body steps has one witness per element, and the copies of a member may step differently:
labels that look under a rule's premises can tell the copies apart, rule labels cannot. The forms keep every label when
no quantified premise's body steps (`deep`), and the rule labels otherwise.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.SetReadings

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel MatchArgsRel MatchBagRel matchPattern_iff_matchRel)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon Same arrange arrange_mem canon_idempotent canon_collection canon_apply)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv premiseStepWithEnv builtinRelationTuples matchRelationArgs
  matchRelationArgument)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open PresentedColumns
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.WellSorted (isObjectPattern isObjectPatternList)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (isObjectPatternList_iff)

variable {language : LanguageDef.Source} {sort : String}

/-! ## Object terms -/

theorem object_collection_iff {kind : CollType} {elements : List Pattern} {rest : Option String} :
    IsObject (.collection kind elements rest) ↔ rest = none ∧ ∀ element ∈ elements, IsObject element := by
  simp only [IsObject, isObjectPattern, Bool.and_eq_true, isObjectPatternList_iff, Option.isNone_iff_eq_none]

theorem object_apply_iff {label : String} {arguments : List Pattern} :
    IsObject (.apply label arguments) ↔ ∀ argument ∈ arguments, IsObject argument := by
  simp only [IsObject, isObjectPattern, isObjectPatternList_iff]

theorem object_canon_iff {term : Pattern} : IsObject (canon term) ↔ IsObject term := by
  simp only [IsObject, BagForms.canon_object]

theorem object_of_same {first second : Pattern} (same : canon first = canon second) (object : IsObject first) :
    IsObject second :=
  object_canon_iff.mp (same ▸ object_canon_iff.mpr object)

mutual
/-- **The captures of an object term are object terms.** -/
theorem captures_object : ∀ {pattern term : Pattern} {bindings : Bindings}, MatchRel pattern term bindings →
    IsObject term → ∀ entry ∈ bindings, IsObject entry.2
  | _, _, _, .fvar, object, entry, member => by
    rw [List.mem_singleton.mp member]
    exact object
  | _, _, _, .bvar, _, _, member => absurd member List.not_mem_nil
  | _, _, _, .apply arguments _, object, entry, member =>
    captures_object_args arguments (object_apply_iff.mp object) entry member
  | _, _, _, .lambda body, object, entry, member =>
    captures_object body (by simpa [IsObject, isObjectPattern] using object) entry member
  | _, _, _, .multiLambda body, object, entry, member =>
    captures_object body (by simpa [IsObject, isObjectPattern] using object) entry member
  | _, _, _, .collection _ bag, object, entry, member =>
    captures_object_bag bag (object_collection_iff.mp object).2 entry member
  | _, _, _, .vector arguments, object, entry, member =>
    captures_object_args arguments (object_collection_iff.mp object).2 entry member
  | _, _, _, .vectorRest arguments merged, object, entry, member => by
    have members := (object_collection_iff.mp object).2
    rcases mem_of_mergeBindings _ _ merged entry member with inPrefix | inRest
    · exact captures_object_args arguments (fun element inside => members element (List.mem_of_mem_take inside)) entry
        inPrefix
    · rw [List.mem_singleton.mp inRest]
      exact object_collection_iff.mpr ⟨rfl, fun element inside => members element (List.mem_of_mem_drop inside)⟩
  | _, _, _, .subst _ _ _, object, _, _ => by simp [IsObject, isObjectPattern] at object

theorem captures_object_args : ∀ {patterns terms : List Pattern} {bindings : Bindings},
    MatchArgsRel patterns terms bindings → (∀ term ∈ terms, IsObject term) → ∀ entry ∈ bindings, IsObject entry.2
  | _, _, _, .nil, _, _, member => absurd member List.not_mem_nil
  | _, _, _, .cons head tail merged, objects, entry, member => by
    rcases mem_of_mergeBindings _ _ merged entry member with inHead | inTail
    · exact captures_object head (objects _ List.mem_cons_self) entry inHead
    · exact captures_object_args tail (fun term inside => objects term (List.mem_cons_of_mem _ inside)) entry inTail

theorem captures_object_bag : ∀ {patterns : List Pattern} {rest : Option String} {kind : CollType}
    {terms : List Pattern} {bindings : Bindings}, MatchBagRel patterns rest kind terms bindings →
    (∀ term ∈ terms, IsObject term) → ∀ entry ∈ bindings, IsObject entry.2
  | _, _, _, _, _, .nilNoRest, _, _, member => absurd member List.not_mem_nil
  | _, _, _, _, _, .nilRest, objects, entry, member => by
    rw [List.mem_singleton.mp member]
    exact object_collection_iff.mpr ⟨rfl, objects⟩
  | _, _, _, _, _, .cons _ bound head tail merged, objects, entry, member => by
    rcases mem_of_mergeBindings _ _ merged entry member with inHead | inTail
    · exact captures_object head (objects _ (List.getElem_mem bound)) entry inHead
    · exact captures_object_bag tail (fun term inside => objects term (List.mem_of_mem_eraseIdx inside)) entry inTail
end

mutual
/-- **A schema whose instances are object terms**, given the rests that hold closed sets: each collection with a rest
is a set whose rest is one of them. -/
def objectSchema (rests : List String) : Pattern → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .apply _ arguments => objectSchemaList rests arguments
  | .lambda _ body => objectSchema rests body
  | .multiLambda _ _ body => objectSchema rests body
  | .subst body replacement => objectSchema rests body && objectSchema rests replacement
  | .collection kind elements rest =>
    (match rest with
      | none => true
      | some name => kind == .hashSet && decide (name ∈ rests)) && objectSchemaList rests elements

def objectSchemaList (rests : List String) : List Pattern → Bool
  | [] => true
  | pattern :: patterns => objectSchema rests pattern && objectSchemaList rests patterns
end

theorem objectSchemaList_iff {rests : List String} : ∀ {patterns : List Pattern},
    objectSchemaList rests patterns = true ↔ ∀ pattern ∈ patterns, objectSchema rests pattern = true
  | [] => by simp [objectSchemaList]
  | _ :: _ => by simp [objectSchemaList, objectSchemaList_iff]

/-- **Captures a derivation keeps**: object values, with the given rests holding closed sets. -/
def Kept (rests : List String) (bindings : Bindings) : Prop :=
  (∀ entry ∈ bindings, IsObject entry.2) ∧
    ∀ name ∈ rests, ∃ elements, bindings.find? (·.1 == name) = some (name, .collection .hashSet elements none)

/-- **A schema of kept captures instantiates to an object term.** -/
theorem applyBindingsScoped_object {lhs : Pattern} {bindings : Bindings} {rests : List String}
    (kept : Kept rests bindings) :
    ∀ (pattern : Pattern) (depth : ℕ), objectSchema rests pattern = true →
      IsObject (applyBindingsScoped lhs bindings depth pattern) := by
  intro pattern
  induction pattern using Pattern.inductionOn with
  | hbvar index => intro depth _; rfl
  | hfvar name =>
    intro depth _
    simp only [applyBindingsScoped]
    split
    · rename_i entry found
      have object := kept.1 _ (List.mem_of_find?_eq_some found)
      split
      · simp only [IsObject, Mettapedia.GSLT.LanguageDef.WellSorted.isObjectPattern_liftBVars]
        exact object
      · exact object
    · rfl
  | happly label arguments recurse =>
    intro depth schema
    simp only [objectSchema, objectSchemaList_iff] at schema
    simp only [applyBindingsScoped, applyBindingsScopedList_eq_map]
    refine object_apply_iff.mpr fun argument member => ?_
    obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
    exact recurse original inside depth (schema original inside)
  | hlambda binder body recurse =>
    intro depth schema
    simp only [objectSchema] at schema
    simpa [applyBindingsScoped, IsObject, isObjectPattern] using recurse (depth + 1) schema
  | hmultiLambda arity binders body recurse =>
    intro depth schema
    simp only [objectSchema] at schema
    simpa [applyBindingsScoped, IsObject, isObjectPattern] using recurse (depth + arity) schema
  | hsubst body replacement recurseBody recurseReplacement =>
    intro depth schema
    simp only [objectSchema, Bool.and_eq_true] at schema
    simp only [applyBindingsScoped]
    exact Mettapedia.OSLF.MeTTaIL.GeneralPremise.instantiateBVarAt_objects 0 (recurseBody (depth + 1) schema.1)
      (recurseReplacement depth schema.2)
  | hcollection kind elements rest recurse =>
    intro depth schema
    simp only [objectSchema, Bool.and_eq_true, objectSchemaList_iff] at schema
    obtain ⟨restSchema, elementsSchema⟩ := schema
    simp only [applyBindingsScoped, applyBindingsScopedList_eq_map]
    have elementsObject : ∀ element ∈ elements.map (applyBindingsScoped lhs bindings depth), IsObject element := by
      intro element member
      obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
      exact recurse original inside depth (elementsSchema original inside)
    cases rest with
    | none =>
      simp only [restSplice, List.append_nil]
      exact object_collection_iff.mpr ⟨rfl, elementsObject⟩
    | some name =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at restSchema
      obtain ⟨rfl, inRests⟩ := restSchema
      obtain ⟨restElements, found⟩ := kept.2 name inRests
      have restObject := kept.1 _ (List.mem_of_find?_eq_some found)
      have restMembers := (object_collection_iff.mp restObject).2
      rw [BagForms.restSplice_collection lhs depth .hashSet .hashSet found]
      simp only [beq_self_eq_true, ite_true]
      refine object_collection_iff.mpr ⟨rfl, fun element member => ?_⟩
      rcases List.mem_append.mp member with inElements | inRest
      · exact elementsObject element inElements
      · split at inRest
        · obtain ⟨original, inside, rfl⟩ := List.mem_map.mp inRest
          simp only [IsObject, Mettapedia.GSLT.LanguageDef.WellSorted.isObjectPattern_liftBVars]
          exact restMembers original inside
        · exact restMembers element inRest

/-- A value moved between depths stays an object term. -/
theorem object_moveBVars {capture use : ℕ} {value moved : Pattern} (object : IsObject value)
    (found : moveBVars capture use value = some moved) : IsObject moved := by
  unfold moveBVars at found
  split at found
  · cases found
    simpa only [IsObject, Mettapedia.GSLT.LanguageDef.WellSorted.isObjectPattern_liftBVars] using object
  · rw [← Mettapedia.OSLF.MeTTaIL.Substitution.lowerBVars?_eq_some_iff.mp found] at object
    simpa only [IsObject, Mettapedia.GSLT.LanguageDef.WellSorted.isObjectPattern_liftBVars] using object

/-- What a list instantiates to by the capture convention: instances of its patterns. -/
theorem mem_of_applyBindingsMovedList? {lhs : Pattern} {bindings : Bindings} {depth : ℕ} :
    ∀ {patterns images : List Pattern}, applyBindingsMovedList? lhs bindings depth patterns = some images →
      ∀ image ∈ images, ∃ pattern ∈ patterns, applyBindingsMoved? lhs bindings depth pattern = some image
  | [], images, found, image, member => by
      simp only [applyBindingsMovedList?, Option.some.injEq] at found
      subst found
      cases member
  | pattern :: patterns, images, found, image, member => by
      simp only [applyBindingsMovedList?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
      obtain ⟨head, headFound, tail, tailFound, rfl⟩ := found
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨pattern, List.mem_cons_self, headFound⟩
      · obtain ⟨other, inside, otherFound⟩ := mem_of_applyBindingsMovedList? tailFound image later
        exact ⟨other, List.mem_cons_of_mem _ inside, otherFound⟩

/-- **A schema of kept captures instantiates, by the capture convention, to an object term.** -/
theorem applyBindingsMoved?_object {lhs : Pattern} {bindings : Bindings} {rests : List String}
    (kept : Kept rests bindings) :
    ∀ (pattern : Pattern) (depth : ℕ) {instance_ : Pattern}, objectSchema rests pattern = true →
      applyBindingsMoved? lhs bindings depth pattern = some instance_ → IsObject instance_ := by
  intro pattern
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
    intro depth instance_ _ found
    simp only [applyBindingsMoved?, Option.some.injEq] at found
    subst found
    rfl
  | hfvar name =>
    intro depth instance_ _ found
    simp only [applyBindingsMoved?] at found
    split at found
    · rename_i entryName value entryFound
      have object := kept.1 _ (List.mem_of_find?_eq_some entryFound)
      split at found
      · exact object_moveBVars object found
      · cases found
        exact object
    · cases found
      rfl
  | happly label arguments recurse =>
    intro depth instance_ schema found
    simp only [objectSchema, objectSchemaList_iff] at schema
    simp only [applyBindingsMoved?, Option.map_eq_some_iff] at found
    obtain ⟨images, imagesFound, rfl⟩ := found
    refine object_apply_iff.mpr fun image member => ?_
    obtain ⟨argument, inside, argumentFound⟩ := mem_of_applyBindingsMovedList? imagesFound image member
    exact recurse argument inside depth (schema argument inside) argumentFound
  | hlambda binder body recurse =>
    intro depth instance_ schema found
    simp only [objectSchema] at schema
    simp only [applyBindingsMoved?, Option.map_eq_some_iff] at found
    obtain ⟨image, imageFound, rfl⟩ := found
    simpa [IsObject, isObjectPattern] using recurse (depth + 1) schema imageFound
  | hmultiLambda arity binders body recurse =>
    intro depth instance_ schema found
    simp only [objectSchema] at schema
    simp only [applyBindingsMoved?, Option.map_eq_some_iff] at found
    obtain ⟨image, imageFound, rfl⟩ := found
    simpa [IsObject, isObjectPattern] using recurse (depth + arity) schema imageFound
  | hsubst body replacement recurseBody recurseReplacement =>
    intro depth instance_ schema found
    simp only [objectSchema, Bool.and_eq_true] at schema
    simp only [applyBindingsMoved?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
    obtain ⟨replacementImage, replacementFound, bodyImage, bodyFound, rfl⟩ := found
    exact Mettapedia.OSLF.MeTTaIL.GeneralPremise.instantiateBVarAt_objects 0
      (recurseBody (depth + 1) schema.1 bodyFound) (recurseReplacement depth schema.2 replacementFound)
  | hcollection kind elements rest recurse =>
    intro depth instance_ schema found
    simp only [objectSchema, Bool.and_eq_true, objectSchemaList_iff] at schema
    obtain ⟨restSchema, elementsSchema⟩ := schema
    simp only [applyBindingsMoved?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
    obtain ⟨images, imagesFound, spliced, splicedFound, rfl⟩ := found
    have imagesObject : ∀ image ∈ images, IsObject image := by
      intro image member
      obtain ⟨element, inside, elementFound⟩ := mem_of_applyBindingsMovedList? imagesFound image member
      exact recurse element inside depth (elementsSchema element inside) elementFound
    cases rest with
    | none =>
      simp only [restSpliceMoved?, Option.some.injEq] at splicedFound
      subst splicedFound
      simp only [List.append_nil]
      exact object_collection_iff.mpr ⟨rfl, imagesObject⟩
    | some name =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at restSchema
      obtain ⟨rfl, inRests⟩ := restSchema
      obtain ⟨restElements, restFound⟩ := kept.2 name inRests
      have restObject := kept.1 _ (List.mem_of_find?_eq_some restFound)
      have restMembers := (object_collection_iff.mp restObject).2
      simp only [restSpliceMoved?, restFound, beq_self_eq_true, ↓reduceIte] at splicedFound
      split at splicedFound
      · rename_i capture _
        simp only [Option.map_eq_some_iff] at splicedFound
        obtain ⟨moved, movedFound, rfl⟩ := splicedFound
        have movedRelated := Mettapedia.Data.List.option_mapM_forall₂ _ _ _ movedFound
        refine object_collection_iff.mpr ⟨rfl, fun element member => ?_⟩
        rcases List.mem_append.mp member with inImages | inMoved
        · exact imagesObject element inImages
        · obtain ⟨original, inside, originalMoved⟩ := (BagForms.mem_of_forall₂_some movedRelated element).mp inMoved
          exact object_moveBVars (restMembers original inside) originalMoved
      · simp only [Option.some.injEq] at splicedFound
        subst splicedFound
        refine object_collection_iff.mpr ⟨rfl, fun element member => ?_⟩
        rcases List.mem_append.mp member with inImages | inRest
        · exact imagesObject element inImages
        · exact restMembers element inRest

/-! ## Captures stay put -/

theorem find?_mergeBindings_of_find? : ∀ (second : Bindings) {first result : Bindings} {name : String}
    {entry : String × Pattern}, mergeBindings first second = some result →
    first.find? (·.1 == name) = some entry → result.find? (·.1 == name) = some entry
  | [], first, result, name, entry, merged, found => by
    simp only [mergeBindings, List.foldlM_nil, Option.pure_def, Option.some.injEq] at merged
    subst merged
    exact found
  | (headName, headValue) :: tail, first, result, name, entry, merged, found => by
    rw [mergeBindings_cons] at merged
    cases hit : first.find? (fun item : String × Pattern => item.1 == headName) with
    | none =>
      rw [hit] at merged
      have other : headName ≠ name := by
        intro same
        subst same
        rw [found] at hit
        cases hit
      have miss : (headName == name) = false := beq_eq_false_iff_ne.mpr other
      exact find?_mergeBindings_of_find? tail merged (by rw [List.find?_cons]; simp only [miss]; exact found)
    | some existing =>
      obtain ⟨existingName, existingValue⟩ := existing
      rw [hit] at merged
      by_cases same : existingValue = headValue
      · subst same
        simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some] at merged
        exact find?_mergeBindings_of_find? tail merged found
      · simp [beq_iff_eq, same] at merged

theorem mem_of_mem_mergeBindings_left : ∀ (second : Bindings) {first result : Bindings} {entry : String × Pattern},
    mergeBindings first second = some result → entry ∈ first → entry ∈ result
  | [], first, result, entry, merged, member => by
    simp only [mergeBindings, List.foldlM_nil, Option.pure_def, Option.some.injEq] at merged
    subst merged
    exact member
  | (headName, headValue) :: tail, first, result, entry, merged, member => by
    rw [mergeBindings_cons] at merged
    cases hit : first.find? (fun item : String × Pattern => item.1 == headName) with
    | none =>
      rw [hit] at merged
      exact mem_of_mem_mergeBindings_left tail merged (List.mem_cons_of_mem _ member)
    | some existing =>
      obtain ⟨existingName, existingValue⟩ := existing
      rw [hit] at merged
      by_cases same : existingValue = headValue
      · subst same
        simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some] at merged
        exact mem_of_mem_mergeBindings_left tail merged member
      · simp [beq_iff_eq, same] at merged

theorem find?_filter_of_imp {α : Type} {p q : α → Bool} : ∀ {list : List α},
    (∀ item ∈ list, p item = true → q item = true) → (list.filter q).find? p = list.find? p
  | [], _ => rfl
  | item :: items, imp => by
    have rest := find?_filter_of_imp (p := p) (q := q) fun other member => imp other (List.mem_cons_of_mem _ member)
    by_cases hit : p item = true
    · have kept := imp item List.mem_cons_self hit
      simp [kept, hit]
    · by_cases kept : q item = true
      · simp [kept, hit, rest]
      · simp [kept, hit, rest]

theorem find?_bindParameter_of_ne {bindings : Bindings} {parameter name : String} {element : Pattern}
    (other : parameter ≠ name) :
    (bindParameter bindings parameter element).find? (·.1 == name) = bindings.find? (·.1 == name) := by
  have miss : (parameter == name) = false := beq_eq_false_iff_ne.mpr other
  simp only [bindParameter, List.find?_cons, miss]
  refine find?_filter_of_imp fun item _ hit => ?_
  have sameName : item.1 = name := by simpa using hit
  simpa [sameName] using fun same : name = parameter => other same.symm

theorem kept_merge {rests : List String} {bindings matched result : Bindings} (kept : Kept rests bindings)
    (objects : ∀ entry ∈ matched, IsObject entry.2) (merged : mergeBindings bindings matched = some result) :
    Kept rests result := by
  refine ⟨fun entry member => ?_, fun name inRests => ?_⟩
  · rcases mem_of_mergeBindings _ _ merged entry member with inFirst | inSecond
    · exact kept.1 entry inFirst
    · exact objects entry inSecond
  · obtain ⟨elements, found⟩ := kept.2 name inRests
    exact ⟨elements, find?_mergeBindings_of_find? _ merged found⟩

theorem kept_bindParameter {rests : List String} {bindings : Bindings} {parameter : String} {element : Pattern}
    (kept : Kept rests bindings) (object : IsObject element) (fresh : parameter ∉ rests) :
    Kept rests (bindParameter bindings parameter element) := by
  refine ⟨fun entry member => ?_, fun name inRests => ?_⟩
  · simp only [bindParameter, List.mem_cons, List.mem_filter] at member
    rcases member with rfl | ⟨inside, -⟩
    · exact object
    · exact kept.1 entry inside
  · obtain ⟨elements, found⟩ := kept.2 name inRests
    refine ⟨elements, ?_⟩
    rw [find?_bindParameter_of_ne (fun same => fresh (by rw [same]; exact inRests))]
    exact found

theorem kept_canon {rests : List String} {bindings : Bindings} (kept : Kept rests bindings) :
    Kept rests (BagForms.canonBindings bindings) := by
  refine ⟨fun entry member => ?_, fun name inRests => ?_⟩
  · simp only [BagForms.canonBindings, List.mem_map] at member
    obtain ⟨original, inside, rfl⟩ := member
    exact object_canon_iff.mpr (kept.1 original inside)
  · obtain ⟨elements, found⟩ := kept.2 name inRests
    refine ⟨arrange .hashSet (elements.map canon), ?_⟩
    rw [BagForms.find?_canonBindings, found]
    simp [canon_collection]

/-! ## The left side binds its rests -/

/-- Closed hereditary patterns have no rests. -/
theorem restNames_hereditary {pattern : Pattern} (holds : Hereditary language sort pattern) : restNames pattern = [] := by
  induction holds with
  | atom _ => rfl
  | @members values _ inside =>
    show restNames (.collection .hashSet values none) = []
    simp only [restNames, Option.toList_none, List.nil_append]
    induction values with
    | nil => rfl
    | cons head tail ih =>
      simp only [restNamesList, inside head List.mem_cons_self, List.nil_append]
      exact ih (fun value member => (by assumption : ∀ value ∈ head :: tail, Hereditary language sort value) value
        (List.mem_cons_of_mem _ member)) fun value member => inside value (List.mem_cons_of_mem _ member)

theorem mem_of_mem_mergeBindings_right : ∀ (second : Bindings) {first result : Bindings} {entry : String × Pattern},
    mergeBindings first second = some result → entry ∈ second → entry ∈ result
  | [], _, _, _, _, member => absurd member List.not_mem_nil
  | head :: tail, first, result, entry, merged, member => by
    rw [mergeBindings_cons] at merged
    cases hit : first.find? (fun item => item.1 == head.1) with
    | none =>
      rw [hit] at merged
      simp only [Option.bind_some] at merged
      rcases List.mem_cons.mp member with rfl | inTail
      · exact mem_of_mem_mergeBindings_left tail merged List.mem_cons_self
      · exact mem_of_mem_mergeBindings_right tail merged inTail
    | some existing =>
      obtain ⟨existingName, existingValue⟩ := existing
      rw [hit] at merged
      simp only at merged
      split at merged
      · rename_i agree
        simp only [Option.bind_some] at merged
        rcases List.mem_cons.mp member with rfl | inTail
        · have sameName : existingName = entry.1 := by simpa using List.find?_some hit
          have sameValue : existingValue = entry.2 := by simpa using agree
          have inFirst : (existingName, existingValue) ∈ first := List.mem_of_find?_eq_some hit
          rw [sameName, sameValue] at inFirst
          exact mem_of_mem_mergeBindings_left tail merged inFirst
        · exact mem_of_mem_mergeBindings_right tail merged inTail
      · cases merged

theorem mem_restNamesList {name : String} : ∀ {patterns : List Pattern}, name ∈ restNamesList patterns →
    ∃ pattern ∈ patterns, name ∈ restNames pattern
  | [], member => by simp [restNamesList] at member
  | head :: tail, member => by
    simp only [restNamesList, List.mem_append] at member
    rcases member with inHead | inTail
    · exact ⟨head, List.mem_cons_self, inHead⟩
    · obtain ⟨pattern, inside, hit⟩ := mem_restNamesList inTail
      exact ⟨pattern, List.mem_cons_of_mem _ inside, hit⟩

theorem bag_rest_bound : ∀ {patterns : List Pattern} {rest : String} {kind : CollType} {terms : List Pattern}
    {bindings : Bindings}, MatchBagRel patterns (some rest) kind terms bindings →
    ∃ elements, (rest, .collection kind elements none) ∈ bindings
  | _, _, _, _, _, .nilRest => ⟨_, List.mem_singleton_self _⟩
  | _, _, _, _, _, .cons _ _ _ tail merged => by
    obtain ⟨elements, inside⟩ := bag_rest_bound tail
    exact ⟨elements, mem_of_mem_mergeBindings_right _ merged inside⟩

theorem bag_element_captures : ∀ {patterns : List Pattern} {rest : Option String} {kind : CollType}
    {terms : List Pattern} {bindings : Bindings}, MatchBagRel patterns rest kind terms bindings →
    ∀ pattern ∈ patterns, ∃ term captured, MatchRel pattern term captured ∧ ∀ entry ∈ captured, entry ∈ bindings
  | _, _, _, _, _, .nilNoRest, _, member => absurd member List.not_mem_nil
  | _, _, _, _, _, .nilRest, _, member => absurd member List.not_mem_nil
  | _, _, _, _, _, .cons _ _ head tail merged, pattern, member => by
    rcases List.mem_cons.mp member with rfl | inTail
    · exact ⟨_, _, head, fun entry inside => mem_of_mem_mergeBindings_left _ merged inside⟩
    · obtain ⟨term, captured, matched, inside⟩ := bag_element_captures tail pattern inTail
      exact ⟨term, captured, matched, fun entry hit => mem_of_mem_mergeBindings_right _ merged (inside entry hit)⟩

/-- **A nested element pattern's match binds each of its rests to a closed set.** -/
theorem rests_bound {bounds : List ℕ} {pattern : Pattern} (element : NestedElement language sort bounds pattern) :
    ∀ {term : Pattern} {bindings : Bindings}, MatchRel pattern term bindings →
      ∀ name ∈ restNames pattern, ∃ elements, (name, .collection .hashSet elements none) ∈ bindings := by
  induction element with
  | var _ _ =>
    intro term bindings _ name member
    simp [restNames] at member
  | closed _ holds _ =>
    intro term bindings _ name member
    rw [restNames_hereditary holds] at member
    cases member
  | @set bound bounds elements inner short each recurse =>
    intro term bindings matched name member
    cases matched with
    | collection _ bag =>
      simp only [restNames, List.mem_append] at member
      rcases member with inInner | inElements
      · cases inner with
        | none => cases inInner
        | some rest =>
          simp only [Option.toList_some, List.mem_singleton] at inInner
          subst inInner
          exact bag_rest_bound bag
      · obtain ⟨pattern, inside, hit⟩ := mem_restNamesList inElements
        obtain ⟨term', captured, matched', sub⟩ := bag_element_captures bag pattern inside
        obtain ⟨found, entry⟩ := recurse pattern inside matched' name hit
        exact ⟨found, sub _ entry⟩

theorem find?_of_mem_nodup {bindings : Bindings} {name : String} {value : Pattern}
    (distinct : (bindings.map Prod.fst).Nodup) (member : (name, value) ∈ bindings) :
    bindings.find? (·.1 == name) = some (name, value) := by
  obtain ⟨found, hit⟩ : ∃ found, bindings.find? (·.1 == name) = some found :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, member, by simp⟩)
  have sameName : found.1 = name := by simpa using List.find?_some hit
  rw [hit]
  congr 1
  exact List.inj_on_of_nodup_map distinct (List.mem_of_find?_eq_some hit) member sameName

/-! ## Admission -/

/-- Whether a premise steps, alone or inside a quantified premise. -/
def stepsInside : Premise → Bool
  | .congruence _ _ => true
  | .scopedStep _ => true
  | .forAll _ _ body => stepsInside body
  | _ => false

/-- **A premise admitted modulo the set laws**, given the rests of the rule's left side and whether every label is
kept: a freshness condition on a subject without explicit substitutions; a relation query over metavariables; a step
premise whose source instantiates to an object term and whose target is a nested element pattern with distinct
names; a quantified premise whose parameter is not a rest, whose body is admitted, and whose body does not step when
every label is kept. -/
def ModuloPremise (language : LanguageDef.Source) (sort : String) (bounds : List ℕ) (rests : List String) (deep : Bool) :
    Premise → Prop
  | .freshness condition => substFree condition.term = true
  | .relationQuery _ arguments => arguments.all BagForms.isMetavariable = true
  | .congruence source target =>
    objectSchema rests source = true ∧ NestedElement language sort bounds target ∧ (patternNames target).Nodup
  | .scopedStep premise =>
    objectSchema rests premise.source = true ∧ NestedElement language sort bounds premise.target ∧
      (patternNames premise.target).Nodup
  | .forAll _ parameter body =>
    parameter ∉ rests ∧ ModuloPremise language sort bounds rests deep body ∧ (deep = true → stepsInside body = false)

/-- **A rule admitted modulo the set laws**: its left side is a nested element pattern under the bounds, with distinct
names; its right side instantiates to an object term; its premises are admitted. -/
structure ModuloRule (language : LanguageDef.Source) (sort : String) (bounds : List ℕ) (deep : Bool) (rule : RewriteRule) :
    Prop where
  left : NestedElement language sort bounds rule.left
  distinct : (patternNames rule.left).Nodup
  right : objectSchema (restNames rule.left) rule.right = true
  premises : ∀ premise ∈ rule.premises, ModuloPremise language sort bounds (restNames rule.left) deep premise

/-- **A relation environment that answers alike requests alike**: asked about object terms, every answer holds object
terms, and a request alike to it has an answer alike. -/
def AnswersAlike (relEnv : RelationEnv) (language : LanguageDef.Source) : Prop :=
  ∀ (relation : String) (request request' : List Pattern), (∀ value ∈ request, IsObject value) →
    List.Forall₂ Same request request' →
    ∀ tuple ∈ builtinRelationTuples language relation request ++ relEnv.tuples relation request,
      (∀ value ∈ tuple, IsObject value) ∧
        ∃ tuple' ∈ builtinRelationTuples language relation request' ++ relEnv.tuples relation request',
          List.Forall₂ Same tuple tuple'

/-- **The builtin relations answer alike requests alike.** -/
theorem answersAlike_empty : AnswersAlike RelationEnv.empty language := by
  intro relation request request' objects same tuple member
  simp only [RelationEnv.empty, List.append_nil] at member ⊢
  unfold builtinRelationTuples at member ⊢
  split at member
  · rename_i left right
    cases same with
    | cons sameLeft rest =>
      cases rest with
      | cons sameRight tail =>
        cases tail
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · refine ⟨fun value inside => ?_, _, List.mem_cons_self, .cons sameLeft (.cons sameLeft .nil)⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
          rcases inside with rfl | rfl <;> exact objects _ List.mem_cons_self
        · refine ⟨fun value inside => ?_, _, List.mem_cons_of_mem _ List.mem_cons_self,
            .cons sameRight (.cons sameRight .nil)⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
          rcases inside with rfl | rfl <;> exact objects _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · cases member

/-- A call has its own source and response sites. Quantified premises
use the member's local environment and keep their new bindings there. -/
def validAt : Frame → List String → Premise → Bool
  | f, _, .freshness c => freshnessSpines f c
  | f, _, .relationQuery n ps => QueryColumns.check f n ps
  | f, keys, .forAll c x p => validAt (Inputs.schematic.localSites f c x p) (x :: keys) p
  | f, keys, p => stepPorts f keys p

def flow : Frame → List String → List Premise → Bool
  | _, _, [] => true
  | f, keys, p :: ps =>
    validAt f keys p && flow (Inputs.schematic.next f) (keys ++ introduced p) ps

def checkedSites (r : RewriteRule) : Bool :=
  decide r.left.freeFvarNames.Nodup &&
    coincidentDepths (captureSites r) (Inputs.schematic.sites r) &&
    flow (Inputs.schematic.start r) r.left.freeFvarNames r.premises

/-- **A hereditary set language read modulo the set laws**, under bounds by depth, keeping every label when `deep`, both
sides of each rule read by the capture convention. -/
structure ModuloSetLanguage (relEnv : RelationEnv) (language : LanguageDef.Source) (carrier : GrammarRule) (bounds : List ℕ)
    (deep : Bool) : Prop where
  hereditary : HereditaryLanguage language carrier
  rules : ∀ rule ∈ language.rewrites, ModuloRule language carrier.category bounds deep rule
  answers : AnswersAlike relEnv language
  service : Serves relEnv
  sites : language.rewrites.all checkedSites
  byCapture : ∀ rule ∈ language.rewrites, readsByCapture rule = true
  leftByCapture : ∀ rule ∈ language.rewrites, leftByCapture rule = true

/-! ## Labels -/

/-- Two witnesses every label reads alike. -/
abbrev AgreeAll (first second : Witness) : Prop := ∀ label : StepLabel, label.admits first = label.admits second

theorem any_eq_of_forall₂ (label : StepLabel) : ∀ {first second : List Witness},
    List.Forall₂ AgreeAll first second → first.any label.admits = second.any label.admits
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons head tail => by
    simp only [List.any_cons, head label, any_eq_of_forall₂ label tail]

theorem admits_rule_agree (deep : Bool) {index : ℕ} {first second : Bindings} {premises premises' : List Witness}
    (steps : deep = true → List.Forall₂ AgreeAll (premiseStepsList premises) (premiseStepsList premises')) :
    ∀ label : StepLabel, keptLabel deep label = true →
      label.admits (.rule index first premises) = label.admits (.rule index second premises')
  | .any, _ => rfl
  | .rule _, _ => rfl
  | .under _ inner, kept => by
    simp only [keptLabel] at kept
    simp only [StepLabel.admits, any_eq_of_forall₂ inner (steps kept)]
  | .context _ _ _, _ => rfl

/-! ## Listed presentations -/

/-- **The listed presentations of a term's class**, under bounds by depth. -/
abbrev listed (bounds : List ℕ) : Pattern → List Pattern :=
  listedPresent BagForms.sortBags (capturePresentations bounds)

/-- **The reading of a language's rules modulo the set laws**, its steps listed under bounds by depth. -/
abbrev moduloReading (bounds : List ℕ) : LanguageReading := lawsReading (capturePresentations bounds)

/-- The set laws: terms with one canonical form. -/
abbrev setLaws : Setoid Pattern := canonSetoid BagForms.sortBags

theorem sortBags_mem_listed (bounds : List ℕ) (term : Pattern) : BagForms.sortBags term ∈ listed bounds term := by
  simp only [listed, listedPresent, List.mem_filter, sortBags_idem, beq_self_eq_true, and_true]
  exact self_mem_capturePresentations _ _

theorem mem_listed {bounds : List ℕ} {term shown : Pattern}
    (inside : shown ∈ capturePresentations bounds (BagForms.sortBags term)) : shown ∈ listed bounds term := by
  simp only [listed, listedPresent, List.mem_filter, beq_iff_eq]
  exact ⟨inside, capturePresentations_class (sortBags_idem term) inside⟩

/-- **A match of a nested element pattern at an object term moves to a listed presentation with canonical
captures.** -/
theorem capture_transfer_object {bounds : List ℕ} {pattern : Pattern} (element : NestedElement language sort bounds pattern)
    {term : Pattern} {bindings : Bindings} (object : IsObject term) (matched : MatchRel pattern term bindings)
    (distinct : (patternNames pattern).Nodup) :
    ∃ partner ∈ capturePresentations bounds (BagForms.sortBags term),
      MatchRel pattern partner (BagForms.canonBindings bindings) := by
  obtain ⟨partner, listedPartner, bindings', matched', same, kept⟩ :=
    capture_transfer_with (fun _ _ => True) (fun _ _ _ => trivial) (fun _ value => value) (fun _ _ canonical => canonical)
      (fun _ _ => self_mem_capturePresentations _ _) element object trivial matched distinct (fun _ _ _ => rfl)
  have canonical : CanonicalValues bindings' := fun entry member => (kept entry member).symm
  rw [← eq_canonBindings_of_same same canonical]
  exact ⟨partner, listedPartner, matched'⟩

/-! ## Premises that do not step -/

mutual
/-- **A premise that does not step contributes no step**, under any policy. -/
theorem premiseSteps_of_stepsInside {relEnv : RelationEnv} {policy : InternalBoundaryPolicy} :
    ∀ (premise : Premise) {sites : Frame} {bindings result : Bindings} {witness : Witness},
      stepsInside premise = false → PremiseValid relEnv language sites bindings premise witness result policy →
        premiseSteps witness = []
  | .freshness _, _, _, _, _, _, valid => by cases valid <;> first | rfl | (simp [stepEndpoints] at *)
  | .relationQuery _ _, _, _, _, _, _, valid => by cases valid <;> first | rfl | (simp [stepEndpoints] at *)
  | .congruence _ _, _, _, _, _, quiet, _ => by simp [stepsInside] at quiet
  | .scopedStep _, _, _, _, _, quiet, _ => by simp [stepsInside] at quiet
  | .forAll _ _ body, _, _, _, _, quiet, valid => by
    simp only [stepsInside] at quiet
    cases valid with
    | forAll _ bodies => exact forAllSteps_of_stepsInside body quiet bodies
    | equationalForAll _ bodies => exact forAllSteps_of_stepsInside body quiet bodies
    | presentedForAll _ bodies => exact forAllSteps_of_stepsInside body quiet bodies
    | step endpoints _ _ _ => simp [stepEndpoints] at endpoints
    | equationalStep endpoints _ _ _ _ _ => simp [stepEndpoints] at endpoints
    | presentedStep endpoints _ _ _ _ _ => simp [stepEndpoints] at endpoints
    | base base _ => simp [isBase] at base

theorem forAllSteps_of_stepsInside {relEnv : RelationEnv} {policy : InternalBoundaryPolicy} (body : Premise)
    (quiet : stepsInside body = false) :
    ∀ {sites : Frame} {bindings : Bindings} {parameter : String} {elements : List Pattern} {bodies : List Witness},
      ForAllValid relEnv language sites bindings parameter body elements bodies policy →
        premiseSteps (.forAll bodies) = []
  | _, _, _, [], [], _ => rfl
  | _, _, _, [], _ :: _, valid => by cases valid
  | _, _, _, _ :: _, [], valid => by cases valid
  | _, _, _, _ :: _, witness :: witnesses, valid => by
    have split : ∀ {first : Witness} {rest : List Witness},
        premiseSteps (.forAll (first :: rest)) = premiseSteps first ++ premiseSteps (.forAll rest) := by
      intro first rest
      simp only [premiseSteps, premiseStepsList]
    cases valid with
    | cons head tail =>
      rw [split, premiseSteps_of_stepsInside body quiet head, forAllSteps_of_stepsInside body quiet tail]
      rfl
    | equationalCons head tail =>
      rw [split, premiseSteps_of_stepsInside body quiet head, forAllSteps_of_stepsInside body quiet tail]
      rfl
    | presentedCons head tail =>
      rw [split, premiseSteps_of_stepsInside body quiet head, forAllSteps_of_stepsInside body quiet tail]
      rfl
end

/-! ## Quantified premises -/

theorem forAll_members {relEnv : RelationEnv} {theory : Setoid Pattern} {sites : Frame} {bindings : Bindings}
    {parameter : String} {body : Premise} :
    ∀ {elements : List Pattern} {bodies : List Witness},
      ForAllValid relEnv language sites bindings parameter body elements bodies (.equational theory) →
      ∀ element ∈ elements, ∃ witness ∈ bodies, ∃ result,
        PremiseValid relEnv language sites (bindParameter bindings parameter element) body witness result
          (.equational theory)
  | [], _, _, _, member => absurd member List.not_mem_nil
  | _ :: _, [], valid, _, _ => by cases valid
  | element :: elements, witness :: witnesses, valid, other, member => by
    cases valid with
    | equationalCons head tail =>
      rcases List.mem_cons.mp member with rfl | inTail
      · exact ⟨witness, List.mem_cons_self, _, head⟩
      · obtain ⟨found, inside, result, valid⟩ := forAll_members tail other inTail
        exact ⟨found, List.mem_cons_of_mem _ inside, result, valid⟩

theorem presentedForAllValid_of_each {relEnv : RelationEnv} {present : Pattern → List Pattern} {sites : Frame}
    {bindings : Bindings} {parameter : String} {body : Premise} :
    ∀ (elements : List Pattern), (∀ element ∈ elements, ∃ witness result,
      PremiseValid relEnv language sites (bindParameter bindings parameter element) body witness result
        (.presented present)) →
    ∃ bodies, ForAllValid relEnv language sites bindings parameter body elements bodies (.presented present)
  | [], _ => ⟨[], .presentedNil⟩
  | element :: elements, each => by
    obtain ⟨witness, result, valid⟩ := each element List.mem_cons_self
    obtain ⟨bodies, rest⟩ :=
      presentedForAllValid_of_each elements fun other member => each other (List.mem_cons_of_mem _ member)
    exact ⟨witness :: bodies, .presentedCons valid rest⟩

/-! ## Every step modulo the set laws is listed -/

theorem object_of_sortBags {first second : Pattern} (same : BagForms.sortBags first = BagForms.sortBags second)
    (object : IsObject first) : IsObject second := by
  rw [BagForms.sortBags_eq_canon] at same
  exact object_of_same same object

theorem forall₂_same_canon : ∀ values : List Pattern, List.Forall₂ Same values (values.map canon)
  | [] => .nil
  | value :: values => .cons (canon_idempotent value).symm (forall₂_same_canon values)

theorem sections_canon (bounds : List ℕ) : ∀ {tuple presented tuple' : List Pattern},
    List.Forall₂ setLaws.r tuple presented → List.Forall₂ Same tuple tuple' →
      presented.map canon ∈ List.sections (tuple'.map (listed bounds))
  | [], [], [], .nil, .nil => by simp [List.sections]
  | _ :: _, value :: _, other :: _, .cons related relatedRest, .cons same sameRest => by
    rw [List.map_cons, List.map_cons]
    refine List.mem_sections.mpr (.cons ?_ (List.mem_sections.mp (sections_canon bounds relatedRest sameRest)))
    have class' : canon value = BagForms.sortBags other := by
      have related' : BagForms.sortBags _ = BagForms.sortBags value := related
      rw [BagForms.sortBags_eq_canon] at related' ⊢
      exact related'.symm.trans same
    rw [class']
    exact sortBags_mem_listed bounds other

theorem mem_of_lookup {bindings : Bindings} {name : String} {value : Pattern}
    (found : Bindings.lookup bindings name = some value) : ∃ entry ∈ bindings, entry.2 = value := by
  simp only [Bindings.lookup, Option.map_eq_some_iff] at found
  obtain ⟨entry, hit, rfl⟩ := found
  exact ⟨entry, List.mem_of_find?_eq_some hit, rfl⟩

/-- The claim of `modulo_listed` for steps whose witnesses are smaller than `size`. -/
def ListedBelow (relEnv : RelationEnv) (language : LanguageDef.Source) (bounds : List ℕ) (deep : Bool) (size : ℕ) : Prop :=
  ∀ (witness : Witness), sizeOf witness < size → ∀ {redex contractum : Pattern},
    StepValid relEnv language redex witness contractum (.equational setLaws) → IsObject redex →
      IsObject contractum ∧ ∃ shown ∈ capturePresentations bounds (BagForms.sortBags redex), ∃ witness' contractum',
        StepValid relEnv language shown witness' contractum' (.presented (listed bounds)) ∧
          (∀ label : StepLabel, keptLabel deep label = true → label.admits witness = label.admits witness') ∧
            BagForms.sortBags contractum' = BagForms.sortBags contractum

variable {relEnv : RelationEnv} {carrier : GrammarRule} {bounds : List ℕ} {deep : Bool}

theorem agreeAll_of_kept {witness witness' : Witness} (isDeep : deep = true)
    (agree : ∀ label : StepLabel, keptLabel deep label = true → label.admits witness = label.admits witness') :
    AgreeAll witness witness' :=
  fun label => agree label (by cases label <;> simp [keptLabel, isDeep])

/-- **A step premise moves to canonical captures**: its child keeps its class, so the child's step is matched at a
listed presentation of it, and the target's match moves to a listed presentation of the result. -/
theorem stepPremise_listed {size : ℕ} (below : ListedBelow relEnv language bounds deep size) {rests : List String} {premise : Premise}
    {source target : Pattern} (endpoints : stepEndpoints premise = some (source, target))
    (schema : objectSchema rests source = true) (targetElement : NestedElement language carrier.category bounds target)
    (targetDistinct : (patternNames target).Nodup) {sites : Frame} {bindings result : Bindings} {witness : Witness}
    (valid : PremiseValid relEnv language sites bindings premise witness result (.equational setLaws))
    {keys : List String} (known : Named bindings keys) (ready : stepPorts sites keys premise)
    (small : sizeOf witness < size) (kept : Kept rests bindings) :
    Kept rests result ∧ Named result (keys ++ introduced premise) ∧ ∃ witness', PremiseValid relEnv language sites (BagForms.canonBindings bindings) premise
      witness' (BagForms.canonBindings result) (.presented (listed bounds)) ∧
      (deep = true → List.Forall₂ AgreeAll (premiseSteps witness) (premiseSteps witness')) := by
  cases valid with
  | @equationalStep _ _ _ matched _ _ source' target' instantiated redex contractum candidate step endpoints' moved
      before stepped after presentedMatch merged =>
    rw [endpoints] at endpoints'
    simp only [Option.some.injEq, Prod.mk.injEq] at endpoints'
    obtain ⟨rfl, rfl⟩ := endpoints'
    obtain ⟨sent, reply, done⟩ := PresentedColumns.call endpoints ready known result
    rw [sent] at moved
    have childObject : IsObject instantiated :=
      applyBindingsMoved?_object (lhs := sites.sites) kept source (Inputs.schematic.level sites premise) schema moved
    obtain ⟨canonInstance, canonMoved, sameInstance⟩ :=
      BagForms.applyBindingsMoved?_same sites.sites (BagForms.bindingsSame_canon bindings).symm (Inputs.schematic.level sites premise)
        source moved
    have sameChild : BagForms.sortBags canonInstance = BagForms.sortBags instantiated := by
      rw [BagForms.sortBags_eq_canon]
      exact sameInstance.symm
    have redexClass : BagForms.sortBags instantiated = BagForms.sortBags redex := before
    have redexObject : IsObject redex := object_of_sortBags redexClass childObject
    have stepSmall : sizeOf step < size := by
      simp only [Witness.premiseStep.sizeOf_spec] at small
      omega
    obtain ⟨contractumObject, shown, shownListed, step', contractum', stepped', agree, sameContractum⟩ :=
      below step stepSmall stepped redexObject
    have shownMember : shown ∈ listed bounds canonInstance := by
      apply mem_listed
      rw [sameChild, redexClass]
      exact shownListed
    obtain ⟨presented, candidatePresented, presentedMatched⟩ := presentedMatch
    have afterClass : BagForms.sortBags contractum = BagForms.sortBags candidate := after
    have presentedClass : BagForms.sortBags candidate = BagForms.sortBags presented := candidatePresented
    have presentedObject : IsObject presented := object_of_sortBags (afterClass.trans presentedClass) contractumObject
    rw [reply] at presentedMatched
    rw [done _ _ presentedMatched] at merged
    have assigned := resultNames endpoints ready known presentedMatched merged
    have matchedRel := matchPattern_iff_matchRel.mp presentedMatched
    obtain ⟨partner, partnerListed, partnerMatched⟩ :=
      capture_transfer_object targetElement presentedObject matchedRel targetDistinct
    have partnerMember : partner ∈ listed bounds contractum' := by
      apply mem_listed
      rw [sameContractum, afterClass, presentedClass]
      exact partnerListed
    obtain ⟨again, reply', done'⟩ :=
      PresentedColumns.call endpoints ready known.canon (BagForms.canonBindings result)
    have found := matchPattern_iff_matchRel.mpr partnerMatched
    refine ⟨kept_merge kept (captures_object matchedRel presentedObject) merged, assigned,
      .premiseStep step' partner (BagForms.canonBindings matched) (BagForms.canonBindings result),
      .presentedStep endpoints (again.trans canonMoved) shownMember stepped' partnerMember
        (by rw [reply']; exact found) ((done' _ _ found).trans (BagForms.mergeBindings_canon matched merged)), fun isDeep => ?_⟩
    exact .cons (agreeAll_of_kept isDeep agree) .nil
  | equationalFreshness _ => simp [stepEndpoints] at endpoints
  | equationalQuery _ => simp [stepEndpoints] at endpoints
  | equationalForAll _ _ => simp [stepEndpoints] at endpoints

/-- **A premise moves to canonical captures**, its steps matched at listed presentations. -/
theorem premise_listed (lang : ModuloSetLanguage relEnv language carrier bounds deep) {size : ℕ}
    (below : ListedBelow relEnv language bounds deep size) {rests : List String} :
    ∀ (premise : Premise) {sites : Frame} {bindings result : Bindings} {witness : Witness},
      ∀ {keys : List String}, Named bindings keys → validAt sites keys premise →
      PremiseValid relEnv language sites bindings premise witness result (.equational setLaws) →
      sizeOf witness < size → ModuloPremise language carrier.category bounds rests deep premise → Kept rests bindings →
      Kept rests result ∧ Named result (keys ++ introduced premise) ∧ ∃ witness', PremiseValid relEnv language sites (BagForms.canonBindings bindings) premise
        witness' (BagForms.canonBindings result) (.presented (listed bounds)) ∧
        (deep = true → List.Forall₂ AgreeAll (premiseSteps witness) (premiseSteps witness'))
  | .freshness condition, sites, bindings, result, witness, _, known, ready, valid, _, _, kept => by
    cases valid with
    | equationalFreshness member =>
      rw [Inputs.scope,Guard.read_fresh] at member
      obtain ⟨rfl, canonical⟩ := fresh_at_canon ready member
      exact ⟨kept, by simpa [introduced] using known, .base _,
        .presentedFreshness (by rw [Inputs.scope,Guard.read_fresh]; exact canonical), fun _ => .nil⟩
    | equationalStep endpoints _ _ _ _ _ => simp [stepEndpoints] at endpoints
  | .relationQuery relation arguments, sites, bindings, result, witness, _, known, ready, valid, _, admitted, kept => by
    cases valid with
    | equationalQuery query =>
      obtain ⟨tuple, provided, presented, related, extension, matched, merged⟩ := query
      change QueryColumns.check sites relation arguments = true at ready
      have view : List.Forall₂ Same tuple presented := by
        refine List.Forall₂.imp (fun a b h => ?_) related
        change BagForms.sortBags a = BagForms.sortBags b at h
        rw [BagForms.sortBags_eq_canon] at h
        exact h
      obtain ⟨accept, values, names⟩ :=
        answer_at ready lang.service provided view matched merged known
      rw [Inputs.scope,ask_at ready] at provided
      have requestCanon : arguments.map (applyBindings (BagForms.canonBindings bindings)) =
          (arguments.map (applyBindings bindings)).map canon := by
        rw [List.map_map]
        apply List.map_congr_left
        intro argument member
        exact BagForms.applyBindings_metavariable_canon bindings (List.all_eq_true.mp admitted argument member)
      have requestObjects : ∀ value ∈ arguments.map (applyBindings bindings), IsObject value := by
        intro value member
        obtain ⟨argument, inside, rfl⟩ := List.mem_map.mp member
        have isVariable := List.all_eq_true.mp admitted argument inside
        cases argument with
        | fvar name =>
          rw [BagForms.applyBindings_var]
          cases found : Bindings.lookup bindings name with
          | none => rfl
          | some value =>
            obtain ⟨entry, entryMember, rfl⟩ := mem_of_lookup found
            exact kept.1 entry entryMember
        | _ => simp [BagForms.isMetavariable] at isVariable
      obtain ⟨tupleObjects, tuple', provided', sameTuple⟩ :=
        lang.answers relation _ _ requestObjects (forall₂_same_canon _) tuple provided
      rw [← requestCanon] at provided'
      have presentedObjects : ∀ value ∈ presented, IsObject value := by
        intro value member
        obtain ⟨original, originalMember, related'⟩ := exists_left_of_forall₂ related value member
        exact object_of_sortBags related' (tupleObjects original originalMember)
      refine ⟨kept_merge kept (fun entry member => presentedObjects _ (values entry member)) merged, names,
        .base _, .presentedQuery ?_, fun _ => .nil⟩
      simp only [presentedQueryStep, Inputs.scope, ask_at ready, List.mem_flatMap, List.mem_filterMap]
      exact ⟨tuple', provided', presented.map canon, sections_canon bounds related sameTuple, _,
        accept, BagForms.mergeBindings_canon extension merged⟩
    | equationalStep endpoints _ _ _ _ _ => simp [stepEndpoints] at endpoints
  | .congruence source target, _, _, _, _, _, known, ready, valid, small, admitted, kept =>
    stepPremise_listed below rfl admitted.1 admitted.2.1 admitted.2.2 valid known ready small kept
  | .scopedStep premise, _, _, _, _, _, known, ready, valid, small, admitted, kept =>
    stepPremise_listed below rfl admitted.1 admitted.2.1 admitted.2.2 valid known ready small kept
  | .forAll collection parameter body, sites, bindings, result, witness, _, known, ready, valid, small, admitted, kept => by
    obtain ⟨fresh, bodyAdmitted, quiet⟩ := admitted
    cases valid with
    | @equationalForAll _ _ _ _ _ _ kind elements bodies found bodiesValid =>
      obtain ⟨entry, entryMember, entryValue⟩ := mem_of_lookup found
      have valueObject : IsObject (.collection kind elements none) := entryValue ▸ kept.1 entry entryMember
      have elementsObject := (object_collection_iff.mp valueObject).2
      have each : ∀ element ∈ arrange kind (elements.map canon), ∃ witness result,
          PremiseValid relEnv language (Inputs.schematic.localSites sites collection parameter body)
            (bindParameter (BagForms.canonBindings bindings) parameter element) body
            witness result (.presented (listed bounds)) := by
        intro element member
        obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp ((arrange_mem element).mp member)
        obtain ⟨bodyWitness, bodyMember, bodyResult, bodyValid⟩ := forAll_members bodiesValid original originalMember
        have bodySmall : sizeOf bodyWitness < size := by
          have := List.sizeOf_lt_of_mem bodyMember
          simp only [Witness.forAll.sizeOf_spec] at small
          omega
        obtain ⟨-, -, bodyWitness', bodyValid', -⟩ := premise_listed lang below body
          (known.member parameter original) ready bodyValid bodySmall bodyAdmitted
          (kept_bindParameter kept (elementsObject original originalMember) fresh)
        rw [canonBindings_bindParameter] at bodyValid'
        exact ⟨bodyWitness', _, bodyValid'⟩
      obtain ⟨bodies', bodiesValid'⟩ := presentedForAllValid_of_each _ each
      have found' : Bindings.lookup (BagForms.canonBindings bindings) collection =
          some (.collection kind (arrange kind (elements.map canon)) none) := by
        rw [BagForms.lookup_canonBindings, found]
        simp [canon_collection]
      refine ⟨kept, by simpa [introduced] using known, .forAll bodies', .presentedForAll found' bodiesValid', fun isDeep => ?_⟩
      rw [forAllSteps_of_stepsInside body (quiet isDeep) bodiesValid,
        forAllSteps_of_stepsInside body (quiet isDeep) bodiesValid']
      exact .nil
    | equationalStep endpoints _ _ _ _ _ => simp [stepEndpoints] at endpoints

/-- **A rule's premises move to canonical captures.** -/
theorem premises_listed (lang : ModuloSetLanguage relEnv language carrier bounds deep) {size : ℕ}
    (below : ListedBelow relEnv language bounds deep size) {rests : List String} :
    ∀ {premises : List Premise} {bindings final : Bindings} {witnesses : List Witness} {sites : Frame}
      {keys : List String}, Named bindings keys → flow sites keys premises →
      PremisesValid relEnv language sites bindings premises witnesses final (.equational setLaws) →
      (∀ witness ∈ witnesses, sizeOf witness < size) →
      (∀ premise ∈ premises, ModuloPremise language carrier.category bounds rests deep premise) → Kept rests bindings →
      Kept rests final ∧ ∃ witnesses', PremisesValid relEnv language sites (BagForms.canonBindings bindings) premises
        witnesses' (BagForms.canonBindings final) (.presented (listed bounds)) ∧
        (deep = true → List.Forall₂ AgreeAll (premiseStepsList witnesses) (premiseStepsList witnesses'))
  | [], _, _, _, _, _, _, _, valid, _, _, kept => by
    cases valid
    exact ⟨kept, [], .presentedNil _, fun _ => .nil⟩
  | premise :: premises, _, _, _, _, _, known, ready, valid, small, admitted, kept => by
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ready
    cases valid with
    | equationalCons head tail =>
      obtain ⟨middleKept, middleNamed, witness', head', headAgree⟩ :=
        premise_listed lang below premise known first head (small _ List.mem_cons_self) (admitted premise List.mem_cons_self) kept
      obtain ⟨finalKept, rest', tail', tailAgree⟩ :=
        premises_listed lang below middleNamed rest tail (fun other member => small other (List.mem_cons_of_mem _ member))
          (fun other member => admitted other (List.mem_cons_of_mem _ member)) middleKept
      exact ⟨finalKept, witness' :: rest', .presentedCons head' tail', fun isDeep =>
        List.rel_append (headAgree isDeep) (tailAgree isDeep)⟩

/-- **Every step modulo the set laws from an object term is listed** at a listed presentation of its canonical form,
with the kept labels and up to canonical form, and leads to an object term. -/
theorem modulo_listed (lang : ModuloSetLanguage relEnv language carrier bounds deep) :
    ∀ size, ListedBelow relEnv language bounds deep size
  | 0 => fun _ small => absurd small (Nat.not_lt_zero _)
  | size + 1 => by
    intro witness small redex contractum valid object
    cases valid with
    | @equationalRule _ _ _ index rule initial final witnesses found matched premises reduced =>
      have below := modulo_listed lang size
      have admittedRule := lang.rules rule (List.mem_of_getElem? found)
      have reads := lang.byCapture rule (List.mem_of_getElem? found)
      have plain := lang.leftByCapture rule (List.mem_of_getElem? found)
      have shape := List.all_eq_true.mp lang.sites _ (List.mem_of_getElem? found)
      simp only [checkedSites,Bool.and_eq_true,decide_eq_true_eq] at shape
      obtain ⟨⟨linear,same⟩,ready⟩ := shape
      have sites := sameDepths same
      have coverage := CapturedResult.complete reads sites reduced
      have result := CapturedResult.result reads sites reduced
      subst result
      rw [MatchedOccurrences.identical (.inr plain) (.inr linear),matchRule_eq_matchPattern plain] at matched
      have known := Named.of_match linear matched
      have matchedRel := matchPattern_iff_matchRel.mp matched
      have keptInitial : Kept (restNames rule.left) initial := by
        refine ⟨captures_object matchedRel object, fun name inRests => ?_⟩
        obtain ⟨elements, member⟩ := rests_bound admittedRule.left matchedRel name inRests
        exact ⟨elements, find?_of_mem_nodup
          (nested_captures_distinct admittedRule.left matchedRel admittedRule.distinct) member⟩
      have premisesSmall : ∀ other ∈ witnesses, sizeOf other < size := by
        intro other member
        have := List.sizeOf_lt_of_mem member
        simp only [Witness.rule.sizeOf_spec] at small
        omega
      obtain ⟨finalKept, witnesses', premises', agree⟩ :=
        premises_listed lang below known ready premises premisesSmall admittedRule.premises keptInitial
      obtain ⟨partner, partnerListed, partnerMatched⟩ :=
        capture_transfer_object admittedRule.left object matchedRel admittedRule.distinct
      have matchedFinal : BagForms.canonBindings initial ∈ matchRule rule partner := by
        rw [matchRule_eq_matchPattern plain]
        exact matchPattern_iff_matchRel.mpr partnerMatched
      refine ⟨applyBindingsScoped_object finalKept rule.right 0 admittedRule.right, partner, partnerListed, _, _,
        .presentedRule found ((Fixed.included plain _).subset matchedFinal) premises'
          (CapturedResult.emit reads sites ((BagForms.bindingsSame_canon final).symm.complete coverage)),
        admits_rule_agree deep agree, ?_⟩
      rw [BagForms.sortBags_eq_canon]
      exact BagForms.applyBindingsScoped_same _ (BagForms.bindingsSame_canon final) 0 rule.right

/-! ## Canonical forms -/

/-- The canonical forms of a hereditary set language read only its equations, so they serve the reading modulo the
set laws. -/
theorem moduloCanonicalDetermined (lang : HereditaryLanguage language carrier) (bounds : List ℕ) :
    CanonicalDetermined relEnv language BagForms.sortBags (hereditary language carrier.category) (moduloReading bounds) :=
  have forms := hereditary_canonicalDetermined (relEnv := relEnv) lang
  { object := forms.object, determined := forms.determined, equivalent := forms.equivalent, same := forms.same,
    closed := forms.closed }

theorem moduloCanonical (lang : HereditaryLanguage language carrier) (bounds : List ℕ) :
    Canonical relEnv language BagForms.sortBags (hereditary language carrier.category) (moduloReading bounds) :=
  (moduloCanonicalDetermined lang bounds).canonical

/-- **Coherence modulo the set laws**: a step from any presentation of a canonical hereditary set, with every internal
boundary read modulo the set laws, is matched, with the kept labels and up to canonical form, by a step listed at a
listed presentation. -/
theorem modulo_coherent (lang : ModuloSetLanguage relEnv language carrier bounds deep) (fuel : ℕ) :
    CoherentOn relEnv language fuel BagForms.sortBags (hereditary language carrier.category) (capturePresentations bounds)
      (keptLabel deep) (moduloReading bounds) := by
  intro state redex witness contractum _ admitted canonState complete before redexState valid
  have canonical := moduloCanonical (relEnv := relEnv) lang.hereditary bounds
  have redexCanon : BagForms.sortBags redex = state := ((canonical.same admitted before).symm).trans canonState
  obtain ⟨-, shown, listedShown, witness', contractum', fired, agree, same⟩ :=
    modulo_listed lang _ witness (Nat.lt_succ_self _) valid redexState.2
  rw [redexCanon] at listedShown
  exact ⟨(witness', contractum'), mem_listedAt.mpr ⟨shown, listedShown,
    PresentedCalls.explore_complete _ _ _ _ (enoughAt_iff.mp complete _ listedShown) fired⟩, agree, same⟩

/-- **The forms read the either structure**: the listed presentations do not change what a step is. -/
theorem moduloReading_structure (bounds : List ℕ) :
    referenceStructure relEnv language (moduloReading bounds) = eitherStructure relEnv language :=
  lawsReading_structure relEnv language _

/-- **Canonical forms for a hereditary set language read modulo the set laws**, for the front door. -/
def moduloForms (lang : ModuloSetLanguage relEnv language carrier bounds deep) (fuel : ℕ) :
    CanonicalForms relEnv language fuel where
  reading := moduloReading bounds
  canon := BagForms.sortBags
  domain := hereditary language carrier.category
  canonical := moduloCanonical lang.hereditary bounds
  presentations := capturePresentations bounds
  labels := keptLabel deep
  coherent := modulo_coherent lang fuel

/-- **The forms read the either structure.** -/
theorem moduloForms_structure (lang : ModuloSetLanguage relEnv language carrier bounds deep) (fuel : ℕ) :
    referenceStructure relEnv language (formsReading (some (moduloForms lang fuel))) = eitherStructure relEnv language :=
  moduloReading_structure bounds

/-! ## Listing by table -/

/-- **The reading modulo the set laws listed by a table** given as evidence, under bounds by depth. -/
abbrev tabledReading (bounds : List ℕ) (todo : List Pattern) (table : List Entry) (complete : Bool) :
    LanguageReading :=
  { rules := .moduloTabled BagForms.sortBags (capturePresentations bounds) todo table complete }

theorem tabledReading_structure (bounds : List ℕ) (todo : List Pattern) (table : List Entry) (complete : Bool) :
    referenceStructure relEnv language (tabledReading bounds todo table complete) = eitherStructure relEnv language :=
  referenceStructure_congr rfl fun _ _ _ => Iff.rfl

/-- **Coherence modulo the set laws, listed by a table**: a step from any presentation of a canonical hereditary set is
matched, with the rule labels and up to canonical form, by a step the table lists at a listed presentation, wherever the
table is certified and visits the presentation. -/
theorem tabled_coherent (lang : ModuloSetLanguage relEnv language carrier bounds deep) (fuel : ℕ) (todo : List Pattern)
    (table : List Entry) {complete : Bool}
    (certified : complete = true → PresentedCalls.certified (listed bounds) [] relEnv language todo table = true) :
    CoherentOn relEnv language fuel BagForms.sortBags (hereditary language carrier.category) (capturePresentations bounds)
      (keptLabel false) (tabledReading bounds todo table complete) := by
  intro state redex witness contractum _ admitted canonState complete' before redexState valid
  have canonical := moduloCanonical (relEnv := relEnv) lang.hereditary bounds
  have redexCanon : BagForms.sortBags redex = state := ((canonical.same admitted before).symm).trans canonState
  obtain ⟨-, shown, listedShown, witness', contractum', fired, agree, same⟩ :=
    modulo_listed lang _ witness (Nat.lt_succ_self _) valid redexState.2
  rw [redexCanon] at listedShown
  have enough := enoughAt_iff.mp complete' _ listedShown
  simp only [ruleEnough, Bool.and_eq_true, decide_eq_true_eq] at enough
  obtain ⟨⟨isComplete, visited⟩, checked⟩ := enough
  obtain ⟨other,inside,sameRule⟩ :=
    PresentedCalls.covers (Bool.and_eq_true_iff.mp (certified isComplete)).2 visited fired
  refine ⟨(other, contractum'), mem_listedAt.mpr ⟨shown, listedShown, ?_⟩, fun label kept => ?_, same⟩
  · exact List.mem_filter.mpr ⟨inside,List.all_eq_true.mp checked _ inside⟩
  · have shallow : keptLabel deep label = true := by cases label <;> simp_all [keptLabel]
    exact (agree label shallow).trans (admits_of_ruleIndex sameRule.symm label kept)

/-- **Canonical forms modulo the set laws, listed by a table** given as evidence, keeping the rule labels. The table is
certified once. -/
def tabledFormsWith (lang : ModuloSetLanguage relEnv language carrier bounds deep) (fuel : ℕ) (todo : List Pattern)
    (table : List Entry) (complete : Bool)
    (certified : complete = true → PresentedCalls.certified (listed bounds) [] relEnv language todo table = true) :
    CanonicalForms relEnv language fuel where
  reading := tabledReading bounds todo table complete
  canon := BagForms.sortBags
  domain := hereditary language carrier.category
  canonical := (show CanonicalDetermined relEnv language BagForms.sortBags (hereditary language carrier.category)
    (tabledReading bounds todo table complete) from
      have forms := moduloCanonicalDetermined (relEnv := relEnv) lang.hereditary bounds
      { object := forms.object, determined := forms.determined, equivalent := forms.equivalent, same := forms.same,
        closed := forms.closed }).canonical
  presentations := capturePresentations bounds
  labels := keptLabel false
  coherent := tabled_coherent lang fuel todo table certified

/-- Tabled forms from a table, certified once. -/
def tabledForms (lang : ModuloSetLanguage relEnv language carrier bounds deep) (fuel : ℕ) (todo : List Pattern)
    (table : List Entry) : CanonicalForms relEnv language fuel :=
  tabledFormsWith lang fuel todo table (PresentedCalls.certified (listed bounds) [] relEnv language todo table) id

/-- Tabled forms from a tabulated region. -/
def tabledFormsOf (lang : ModuloSetLanguage relEnv language carrier bounds deep) (fuel : ℕ)
    (region : List Pattern × List Entry) : CanonicalForms relEnv language fuel :=
  tabledForms lang fuel region.1 region.2

/-- **The tabled forms for a question about a term**: the region reached from the presentations of its canonical form,
tabulated within `rounds`, certified once. -/
def tabledFormsAt (lang : ModuloSetLanguage relEnv language carrier bounds deep) (fuel : ℕ) (term : Pattern)
    (rounds : ℕ) : CanonicalForms relEnv language fuel :=
  tabledFormsOf lang fuel (PresentedCalls.grow (PresentedCalls.code relEnv language) (listed bounds) [] rounds
    (capturePresentations bounds (BagForms.sortBags term)) [])

/-- **The tabled forms read the either structure.** -/
theorem tabledFormsAt_structure (lang : ModuloSetLanguage relEnv language carrier bounds deep) (fuel : ℕ)
    (term : Pattern) (rounds : ℕ) :
    referenceStructure relEnv language (formsReading (some (tabledFormsAt lang fuel term rounds))) =
      eitherStructure relEnv language :=
  tabledReading_structure _ _ _ _

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.SetReadings


