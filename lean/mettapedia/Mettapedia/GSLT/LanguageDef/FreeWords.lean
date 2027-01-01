module

public import Mettapedia.GSLT.LanguageDef.FreeWords.Replacement
public import Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderScopedInstance

/-!
# Free words

A word that no equation mentions is **free**: `f(a) = f(b)` only if `a = b`, and `f(a) = g(b)` never. Here this is shown
for the equations of a language definition, which are read without sorts, so that an equation such as `@*x = x` applies
also to a term that begins with a free word.

* **Equal terms have the same free words outermost** (`marks_equal`), each applied to as many parts, if each equation
  has the same names on both sides (`Keeps`). For the laws of collections it is needed that only words are applied to
  words (`Apart`).
* **Equal terms that begin with free words are equal part by part** (`parts_equal`, `free_word`). That the parts are
  equal follows by putting them in the place of the words (`Replacement.equal_act`). For this alone the names on the two
  sides may differ.

The equations may have a name for one side, rests of collections, names under binders, and names that move across
binders; they have no conditions and no substitution. `free` computes whether words are free in a language.

An equation that loses a name can make all words equal: from `x = a` follows `f(..) = a = g(..)`
(`LayeredDefinition.Controls.equal_purses`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.FreeWords

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVarsList_eq_map noExplicitSubst allNoExplicitSubst)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute substituteList_eq_map lift)
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (avoids avoidsList avoidsList_iff)

/-! ## The outermost free words of a term -/

mutual
  /-- The outermost words of a term, each with the number of its parts. -/
  def marks (new : List String) : Pattern → List (String × ℕ)
    | .bvar _ | .fvar _ => []
    | .apply label parts => if label ∈ new then [(label, parts.length)] else marksList new parts
    | .lambda _ body | .multiLambda _ _ body => marks new body
    | .subst body value => marks new body ++ marks new value
    | .collection _ elements _ => marksList new elements

  def marksList (new : List String) : List Pattern → List (String × ℕ)
    | [] => []
    | pattern :: patterns => marks new pattern ++ marksList new patterns
end

variable {new : List String}

@[simp] theorem marksList_eq_flatMap : ∀ patterns, marksList new patterns = patterns.flatMap (marks new)
  | [] => rfl
  | pattern :: patterns => by simp only [marksList, List.flatMap_cons, marksList_eq_flatMap patterns]

theorem marks_word {label : String} (inside : label ∈ new) (parts : List Pattern) :
    marks new (.apply label parts) = [(label, parts.length)] := by simp [marks, inside]

theorem marks_other {label : String} (outside : label ∉ new) (parts : List Pattern) :
    marks new (.apply label parts) = parts.flatMap (marks new) := by simp [marks, outside]

/-- A term avoids the words exactly when none stands outermost in it. -/
theorem avoids_iff_marks {pattern : Pattern} : avoids new pattern = true ↔ marks new pattern = [] := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => simp [avoids, marks]
  | hfvar _ => simp [avoids, marks]
  | happly label parts each =>
    by_cases inside : label ∈ new
    · simp [avoids, marks, inside]
    · simp only [avoids, inside, not_false_eq_true, decide_true, Bool.true_and, avoidsList_iff, marks_other inside,
        List.flatMap_eq_nil_iff]
      exact forall₂_congr each
  | hlambda _ _ inner => simpa [avoids, marks] using inner
  | hmultiLambda _ _ _ inner => simpa [avoids, marks] using inner
  | hsubst _ _ first second => simp [avoids, marks, first, second]
  | hcollection _ elements _ each =>
    simp only [avoids, avoidsList_iff, marks, marksList_eq_flatMap, List.flatMap_eq_nil_iff]
    exact forall₂_congr each

private theorem flatMap_marks_map {change : Pattern → Pattern} {patterns : List Pattern}
    (each : ∀ pattern ∈ patterns, marks new (change pattern) = marks new pattern) :
    (patterns.map change).flatMap (marks new) = patterns.flatMap (marks new) := by
  rw [List.flatMap_map]
  exact List.flatMap_congr each

theorem marks_lift (pattern : Pattern) : ∀ cutoff shift : ℕ,
    marks new (liftBVars cutoff shift pattern) = marks new pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _ _; simp only [liftBVars]; split <;> rfl
  | hfvar _ => intro _ _; rfl
  | happly label parts each =>
    intro cutoff shift
    simp only [liftBVars, liftBVarsList_eq_map]
    by_cases inside : label ∈ new
    · simp [marks_word inside]
    · rw [marks_other inside, marks_other inside]
      exact flatMap_marks_map fun part listed => each part listed cutoff shift
  | hlambda _ _ inner => intro cutoff shift; simp only [liftBVars, marks, inner]
  | hmultiLambda _ _ _ inner => intro cutoff shift; simp only [liftBVars, marks, inner]
  | hsubst _ _ first second => intro cutoff shift; simp only [liftBVars, marks, first, second]
  | hcollection _ elements _ each =>
    intro cutoff shift
    simp only [liftBVars, marks, liftBVarsList_eq_map, marksList_eq_flatMap]
    exact flatMap_marks_map fun part listed => each part listed cutoff shift

theorem marks_substitute (pattern : Pattern) : ∀ assignment : ℕ → Pattern,
    (∀ index, marks new (assignment index) = []) →
    marks new (substitute assignment pattern) = marks new pattern := by
  have lifts : ∀ (arity : ℕ) (assignment : ℕ → Pattern), (∀ index, marks new (assignment index) = []) →
      ∀ index, marks new (lift arity assignment index) = [] := by
    intro arity assignment quiet index
    simp only [lift]
    split
    · rfl
    · rw [marks_lift, quiet]
  induction pattern using Pattern.inductionOn with
  | hbvar index => intro assignment quiet; exact quiet index
  | hfvar _ => intro _ _; rfl
  | happly label parts each =>
    intro assignment quiet
    simp only [substitute, substituteList_eq_map]
    by_cases inside : label ∈ new
    · simp [marks_word inside]
    · rw [marks_other inside, marks_other inside]
      exact flatMap_marks_map fun part listed => each part listed assignment quiet
  | hlambda _ _ inner => intro assignment quiet; simp only [substitute, marks, inner _ (lifts 1 assignment quiet)]
  | hmultiLambda arity _ _ inner =>
    intro assignment quiet
    simp only [substitute, marks, inner _ (lifts arity assignment quiet)]
  | hsubst _ _ first second =>
    intro assignment quiet
    simp only [substitute, marks, first _ (lifts 1 assignment quiet), second _ quiet]
  | hcollection _ elements _ each =>
    intro assignment quiet
    simp only [substitute, marks, substituteList_eq_map, marksList_eq_flatMap]
    exact flatMap_marks_map fun part listed => each part listed assignment quiet

/-! ### Matching, and what is made, without declared bindings -/

/-- A name is bound to a term in which the word stands outermost. -/
def Bears (new : List String) (bindings : Bindings) (word : String × ℕ) : Prop :=
  ∃ name value, bindings.find? (·.1 == name) = some (name, value) ∧ word ∈ marks new value

theorem bears_nil {word : String × ℕ} : ¬ Bears new [] word := by
  rintro ⟨_, _, found, _⟩
  simp at found

theorem bears_single {name : String} {value : Pattern} {word : String × ℕ} :
    Bears new [(name, value)] word ↔ word ∈ marks new value := by
  constructor
  · rintro ⟨other, there, found, inside⟩
    simp only [List.find?_cons, List.find?_nil] at found
    split at found
    · cases found
      exact inside
    · cases found
  · exact fun inside => ⟨name, value, by simp, inside⟩

theorem find_named {bindings : Bindings} {name : String} (inside : name ∈ bindings.map Prod.fst) :
    ∃ value, bindings.find? (·.1 == name) = some (name, value) := by
  obtain ⟨value, looked⟩ := (lookup_some_iff_mem_names bindings name).mpr inside
  simp only [Bindings.lookup, Option.map_eq_some_iff] at looked
  obtain ⟨entry, found, same⟩ := looked
  have key : entry.1 = name := beq_iff_eq.mp (List.find?_some found :)
  exact ⟨value, by rw [found, ← key, ← same]⟩

theorem named_of_find {bindings : Bindings} {name : String} {entry : String × Pattern}
    (found : bindings.find? (·.1 == name) = some entry) : name ∈ bindings.map Prod.fst := by
  have key : entry.1 = name := beq_iff_eq.mp (List.find?_some found :)
  exact key ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some found)

theorem bears_merge {first second merged : Bindings} (union : mergeBindings first second = some merged)
    {word : String × ℕ} : Bears new merged word ↔ Bears new first word ∨ Bears new second word := by
  constructor
  · rintro ⟨name, value, found, inside⟩
    rcases (mergeBindings_name_union union name).mp (named_of_find found) with there | there
    · obtain ⟨other, here⟩ := find_named there
      have same := mergeBindings_subsumed_left union here
      rw [found] at same
      cases same
      exact .inl ⟨name, value, here, inside⟩
    · obtain ⟨other, here⟩ := find_named there
      have same := mergeBindings_subsumed_right union here
      rw [found] at same
      cases same
      exact .inr ⟨name, value, here, inside⟩
  · rintro (⟨name, value, found, inside⟩ | ⟨name, value, found, inside⟩)
    · exact ⟨name, value, mergeBindings_subsumed_left union found, inside⟩
    · exact ⟨name, value, mergeBindings_subsumed_right union found, inside⟩

mutual
  /-- **What a side has matched has the free words where its names are**, and nowhere else. -/
  theorem marks_matched : ∀ {pattern term : Pattern} {bindings : Bindings}, MatchRel pattern term bindings →
      avoids new pattern = true → noExplicitSubst pattern = true →
        ∀ {word : String × ℕ}, word ∈ marks new term ↔ Bears new bindings word
    | _, _, _, .fvar, _, _, _ => bears_single.symm
    | _, _, _, .bvar, _, _, _ => by simp [marks, bears_nil]
    | _, _, _, .apply arguments _, quiet, plain, word => by
        simp only [avoids, Bool.and_eq_true, decide_eq_true_eq] at quiet
        rw [marks_other quiet.1]
        exact marksArgs_matched arguments quiet.2 (by simpa [noExplicitSubst] using plain)
    | _, _, _, .lambda body, quiet, plain, _ =>
        marks_matched body (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain)
    | _, _, _, .multiLambda body, quiet, plain, _ =>
        marks_matched body (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain)
    | _, _, _, .collection _ elements, quiet, plain, _ => by
        simp only [marks, marksList_eq_flatMap]
        exact marksBag_matched elements (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain)
    | _, _, _, .vector elements, quiet, plain, _ => by
        simp only [marks, marksList_eq_flatMap]
        exact marksArgs_matched elements (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain)
    | _, _, _, @MatchRel.vectorRest patterns first rest result terms other elements merged, quiet, plain, _ => by
        rw [bears_merge merged, bears_single, ← marksArgs_matched elements (by simpa [avoids] using quiet)
          (by simpa [noExplicitSubst] using plain)]
        simp only [marks, marksList_eq_flatMap]
        rw [← List.mem_append, ← List.flatMap_append, List.take_append_drop]
    | _, _, _, .subst _ _ _, _, plain, _ => by simp [noExplicitSubst] at plain

  theorem marksArgs_matched : ∀ {patterns terms : List Pattern} {bindings : Bindings},
      MatchArgsRel patterns terms bindings → avoidsList new patterns = true → allNoExplicitSubst patterns = true →
        ∀ {word : String × ℕ}, word ∈ terms.flatMap (marks new) ↔ Bears new bindings word
    | _, _, _, .nil, _, _, _ => by simp [bears_nil]
    | _, _, _, .cons head tail merged, quiet, plain, _ => by
        simp only [avoidsList, Bool.and_eq_true] at quiet
        simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
        rw [List.flatMap_cons, List.mem_append, bears_merge merged, marks_matched head quiet.1 plain.1,
          marksArgs_matched tail quiet.2 plain.2]

  theorem marksBag_matched : ∀ {patterns : List Pattern} {rest : Option String} {kind : CollType} {terms : List Pattern}
      {bindings : Bindings}, MatchBagRel patterns rest kind terms bindings → avoidsList new patterns = true →
        allNoExplicitSubst patterns = true →
          ∀ {word : String × ℕ}, word ∈ terms.flatMap (marks new) ↔ Bears new bindings word
    | _, _, _, _, _, .nilNoRest, _, _, _ => by simp [bears_nil]
    | _, _, _, _, _, .nilRest, _, _, _ => by simp [bears_single, marks]
    | _, _, _, terms, _, .cons index bound head tail merged, quiet, plain, _ => by
        simp only [avoidsList, Bool.and_eq_true] at quiet
        simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
        rw [bears_merge merged, ← marks_matched head quiet.1 plain.1, ← marksBag_matched tail quiet.2 plain.2,
          ← List.mem_append, ← List.flatMap_cons]
        exact ((List.getElem_cons_eraseIdx_perm bound).symm.flatMap_right (marks new)).mem_iff
end

/-- **What a side becomes has the free words where its names are**, and nowhere else. -/
theorem marks_applied {bindings : Bindings} (pattern : Pattern) : avoids new pattern = true →
    noExplicitSubst pattern = true → (∀ rest ∈ rests pattern, Listed bindings rest) → ∀ {word : String × ℕ},
      word ∈ marks new (applyBindings bindings pattern) ↔ ∃ name ∈ pattern.freeFvarNames, ∃ value,
        bindings.find? (·.1 == name) = some (name, value) ∧ word ∈ marks new value := by
  have parts : ∀ {patterns : List Pattern}, (∀ pattern ∈ patterns, avoids new pattern = true →
      noExplicitSubst pattern = true → (∀ rest ∈ rests pattern, Listed bindings rest) → ∀ {word : String × ℕ},
        word ∈ marks new (applyBindings bindings pattern) ↔ ∃ name ∈ pattern.freeFvarNames, ∃ value,
          bindings.find? (·.1 == name) = some (name, value) ∧ word ∈ marks new value) →
      avoidsList new patterns = true → allNoExplicitSubst patterns = true →
        (∀ rest ∈ restsList patterns, Listed bindings rest) → ∀ {word : String × ℕ},
          word ∈ (patterns.map (applyBindings bindings)).flatMap (marks new) ↔
            ∃ name ∈ patterns.flatMap Pattern.freeFvarNames, ∃ value,
              bindings.find? (·.1 == name) = some (name, value) ∧ word ∈ marks new value := by
    intro patterns each quiet plain listing word
    have one := fun pattern listed => each pattern listed (avoidsList_iff.mp quiet pattern listed)
      (plain_list plain pattern listed) (fun rest inside => listing rest (mem_restsList.mpr ⟨pattern, listed, inside⟩))
      (word := word)
    simp only [List.flatMap_map, List.mem_flatMap]
    constructor
    · rintro ⟨pattern, listed, inside⟩
      obtain ⟨name, named, more⟩ := (one pattern listed).mp inside
      exact ⟨name, ⟨pattern, listed, named⟩, more⟩
    · rintro ⟨name, ⟨pattern, listed, named⟩, more⟩
      exact ⟨pattern, listed, (one pattern listed).mpr ⟨name, named, more⟩⟩
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _ _ _ _; simp [applyBindings, marks, Pattern.freeFvarNames]
  | hfvar name =>
    intro _ _ _ word
    simp only [applyBindings, Pattern.freeFvarNames, List.mem_singleton, exists_eq_left]
    cases found : bindings.find? (fun entry => entry.1 == name) with
    | none => simp [marks]
    | some entry =>
      obtain ⟨other, value⟩ := entry
      have key : other = name := beq_iff_eq.mp (List.find?_some found :)
      subst key
      simp
  | happly label patterns each =>
    intro quiet plain listing word
    simp only [avoids, Bool.and_eq_true, decide_eq_true_eq] at quiet
    simp only [applyBindings, marks_other quiet.1, Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap]
    exact parts each quiet.2 (by simpa [noExplicitSubst] using plain) (by simpa [rests] using listing)
  | hlambda _ _ inner =>
    intro quiet plain listing word
    simp only [applyBindings, marks, Pattern.freeFvarNames]
    exact inner (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain)
        (by simpa [rests] using listing)
  | hmultiLambda _ _ _ inner =>
    intro quiet plain listing word
    simp only [applyBindings, marks, Pattern.freeFvarNames]
    exact inner (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain)
        (by simpa [rests] using listing)
  | hsubst _ _ _ _ => intro _ plain; simp [noExplicitSubst] at plain
  | hcollection kind elements rest each =>
    intro quiet plain listing word
    have shown := parts each (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain)
      (fun other inside => listing other (by simp only [rests, List.mem_append]; exact .inl inside)) (word := word)
    cases rest with
    | none =>
      simp only [applyBindings, marks, marksList_eq_flatMap, Pattern.freeFvarNames,
          Pattern.freeFvarNamesList_eq_flatMap,
        Option.toList_none, List.append_nil]
      exact shown
    | some name =>
      obtain ⟨items, found⟩ := listing (name, kind) (by simp [rests])
      simp only [applyBindings, found, beq_self_eq_true, ite_true, marks, marksList_eq_flatMap, Pattern.freeFvarNames,
        Pattern.freeFvarNamesList_eq_flatMap, Option.toList_some, List.flatMap_append, List.mem_append,
        List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      rw [shown]
      refine or_congr Iff.rfl ⟨fun inside => ⟨.collection kind items none, rfl, by simpa [marks] using inside⟩, ?_⟩
      rintro ⟨value, there, inside⟩
      cases there
      simpa [marks] using inside

/-- Lifting what is put below binders does not change this. -/
theorem marks_appliedScoped (matched : Pattern) (bindings : Bindings) (pattern : Pattern) :
    noExplicitSubst pattern = true → ∀ depth : ℕ,
      marks new (applyBindingsScoped matched bindings depth pattern) = marks new (applyBindings bindings pattern) := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _ _; simp [applyBindingsScoped, applyBindings]
  | hfvar name =>
    intro _ depth
    simp only [applyBindingsScoped, applyBindings]
    split
    · split
      · rw [marks_lift]
      · rfl
    · rfl
  | happly label patterns each =>
    intro plain depth
    simp only [noExplicitSubst] at plain
    simp only [applyBindingsScoped_apply, applyBindings]
    by_cases inside : label ∈ new
    · simp [marks_word inside]
    · rw [marks_other inside, marks_other inside, List.flatMap_map, List.flatMap_map]
      exact List.flatMap_congr fun part listed => each part listed (plain_list plain part listed) depth
  | hlambda _ _ inner =>
    intro plain depth
    simp only [applyBindingsScoped, applyBindings, marks]
    exact inner (by simpa [noExplicitSubst] using plain) _
  | hmultiLambda _ _ _ inner =>
    intro plain depth
    simp only [applyBindingsScoped, applyBindings, marks]
    exact inner (by simpa [noExplicitSubst] using plain) _
  | hsubst _ _ _ _ => intro plain; simp [noExplicitSubst] at plain
  | hcollection kind elements rest each =>
    intro plain depth
    simp only [noExplicitSubst] at plain
    have row : (elements.map (applyBindingsScoped matched bindings depth)).flatMap (marks new) =
        (elements.map (applyBindings bindings)).flatMap (marks new) := by
      rw [List.flatMap_map, List.flatMap_map]
      exact List.flatMap_congr fun part listed => each part listed (plain_list plain part listed) depth
    cases rest with
    | none => simp [applyBindingsScoped, applyBindings, marks, restSplice, row]
    | some name =>
      simp only [applyBindingsScoped, applyBindings, marks, marksList_eq_flatMap, applyBindingsScopedList_eq_map,
        List.flatMap_append, row, restSplice]
      congr 1
      split
      · split
        · split
          · exact flatMap_marks_map fun part _ => marks_lift part _ _
          · rfl
        · rfl
      · rfl

/-! ### Matching, and what is made, with declared bindings -/

theorem marks_instantiated {value : ContextualValue} {ambient depth : ℕ} {arguments : List Pattern} {result : Pattern}
    (quiet : ∀ argument ∈ arguments, avoids new argument = true)
    (made : instantiateValue? value ambient depth arguments = some result) :
    marks new result = marks new value.body := by
  unfold instantiateValue? at made
  split at made <;> try cases made
  split at made <;> try cases made
  split at made <;> try cases made
  split at made <;> try cases made
  simp only at made
  split at made <;> cases made
  refine marks_substitute _ _ fun index => ?_
  simp only [occurrenceAssignment]
  split
  · by_cases inside : index < arguments.length
    · rw [List.getD_eq_getElem _ _ inside]
      exact avoids_iff_marks.mp (quiet _ (List.getElem_mem inside))
    · rw [List.getD_eq_default _ _ (by omega)]
      rfl
  · rfl

theorem marks_recovered {dependencies : List TypeExpr} {ambient depth : ℕ} {arguments : List Pattern} {target : Pattern}
    {value : ContextualValue} (recovered : recoverValue? dependencies ambient depth arguments target = some value) :
    marks new value.body = marks new target := by
  unfold recoverValue? at recovered
  split at recovered
  · cases recovered
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at recovered
  obtain ⟨indices, _, recovered⟩ := recovered
  split at recovered
  · cases recovered
  split at recovered <;> cases recovered
  refine marks_substitute _ _ fun index => ?_
  simp only [recoveryAssignment]
  split
  · split <;> rfl
  · rfl

/-- A name is bound to a value in which the word stands outermost. -/
def Holds (new : List String) (assignment : Assignment) (word : String × ℕ) : Prop :=
  ∃ name value, lookup assignment name = some value ∧ word ∈ marks new value.body

/-- What a match adds to an assignment: values for these names, with these words outermost. -/
structure Adds (new : List String) (before after : Assignment) (names : List String) (words : List (String × ℕ)) :
    Prop where
  words : ∀ word, Holds new after word ↔ Holds new before word ∨ word ∈ words
  names : ∀ name, (lookup after name).isSome ↔ (lookup before name).isSome ∨ name ∈ names

theorem Adds.refl (assignment : Assignment) : Adds new assignment assignment [] [] := ⟨by simp, by simp⟩

theorem Adds.trans {first second third : Assignment} {names others : List String} {words more : List (String × ℕ)}
    (one : Adds new first second names words) (two : Adds new second third others more) :
    Adds new first third (names ++ others) (words ++ more) :=
  ⟨fun word => by rw [two.words, one.words, List.mem_append, or_assoc],
    fun name => by rw [two.names, one.names, List.mem_append, or_assoc]⟩

theorem Adds.congr {before after : Assignment} {names others : List String} {words more : List (String × ℕ)}
    (added : Adds new before after names words) (sameNames : ∀ name, name ∈ names ↔ name ∈ others)
    (sameWords : ∀ word, word ∈ words ↔ word ∈ more) : Adds new before after others more :=
  ⟨fun word => by rw [added.words, sameWords], fun name => by rw [added.names, sameNames]⟩

variable {rule : RewriteRule} {spec : RuleBindingSpec}

theorem capture_adds {ambient depth : ℕ} {site : RulePatternSite} {path : List ℕ} {assignment result : Assignment}
    {name : String} {term : Pattern}
    (captured : capture? rule spec ambient depth site path assignment name term = some result) :
    Adds new assignment result [name] (marks new term) := by
  unfold capture? at captured
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at captured
  obtain ⟨_, _, _, _, value, recovered, assigned⟩ := captured
  rw [← marks_recovered (new := new) recovered]
  unfold assign at assigned
  cases stored : lookup assignment name with
  | none =>
    simp only [stored, Option.some.injEq] at assigned
    subst assigned
    have looked : ∀ other, lookup ((name, value) :: assignment) other =
        if other = name then some value else lookup assignment other := by
      intro other
      by_cases same : other = name
      · subst same
        simp [lookup]
      · simp [lookup, same, Ne.symm same]
    refine ⟨fun word => ⟨?_, ?_⟩, fun other => ?_⟩
    · rintro ⟨other, there, found, inside⟩
      rw [looked] at found
      split at found
      · cases found
        exact .inr inside
      · exact .inl ⟨other, there, found, inside⟩
    · rintro (⟨other, there, found, inside⟩ | inside)
      · refine ⟨other, there, ?_, inside⟩
        rw [looked, ite_eq_right (by rintro rfl; rw [stored] at found; cases found)]
        exact found
      · exact ⟨name, value, by rw [looked]; simp, inside⟩
    · rw [looked]
      by_cases same : other = name <;> simp [same]
  | some prior =>
    simp only [stored] at assigned
    split at assigned
    · rename_i same
      cases assigned
      simp only [beq_iff_eq] at same
      subst same
      refine ⟨fun word => ⟨.inl, ?_⟩, fun other => ⟨.inl, ?_⟩⟩
      · rintro (there | inside)
        · exact there
        · exact ⟨name, prior, stored, inside⟩
      · rintro (there | inside)
        · exact there
        · rw [List.mem_singleton] at inside
          rw [inside, stored]
          rfl
    · cases assigned

theorem matchArgs_adds (ambient : ℕ) (site : RulePatternSite) (path : List ℕ) (depth : ℕ) (patterns : List Pattern)
    (each : ∀ pattern ∈ patterns, ∀ (path : List ℕ) (depth : ℕ) (assignment : Assignment) (term : Pattern)
      (found : Assignment), found ∈ matchAtWith literalBodyComparison rule spec ambient site path depth assignment
        pattern term → Adds new assignment found pattern.freeFvarNames (marks new term)) :
    ∀ (index : ℕ) (assignment : Assignment) (terms : List Pattern) (found : Assignment),
      found ∈ matchArgsAtWith literalBodyComparison rule spec ambient site path depth assignment index patterns terms →
        Adds new assignment found (patterns.flatMap Pattern.freeFvarNames) (terms.flatMap (marks new)) := by
  induction patterns with
  | nil =>
    intro index assignment terms found matched
    cases terms with
    | nil =>
      simp only [matchArgsAtWith, List.mem_singleton] at matched
      rw [matched]
      exact .refl _
    | cons _ _ => simp [matchArgsAtWith] at matched
  | cons pattern patterns later =>
    intro index assignment terms found matched
    cases terms with
    | nil => simp [matchArgsAtWith] at matched
    | cons term terms =>
      simp only [matchArgsAtWith, List.mem_flatMap] at matched
      obtain ⟨middle, first, rest⟩ := matched
      exact (each pattern (by simp) _ _ _ _ _ first).trans
        (later (fun item member => each item (by simp [member])) _ _ _ _ rest)

theorem matchBag_adds (ambient : ℕ) (site : RulePatternSite) (path : List ℕ) (depth : ℕ) (patterns : List Pattern)
    (each : ∀ pattern ∈ patterns, ∀ (path : List ℕ) (depth : ℕ) (assignment : Assignment) (term : Pattern)
      (found : Assignment), found ∈ matchAtWith literalBodyComparison rule spec ambient site path depth assignment
        pattern term → Adds new assignment found pattern.freeFvarNames (marks new term)) :
    ∀ (index : ℕ) (assignment : Assignment) (rest : Option String) (kind : CollType) (terms : List Pattern)
      (found : Assignment),
      found ∈ matchBagAtWith literalBodyComparison rule spec ambient site path depth assignment index patterns rest kind
          terms →
        Adds new assignment found (patterns.flatMap Pattern.freeFvarNames ++ rest.toList)
        (terms.flatMap (marks new)) := by
  induction patterns with
  | nil =>
    intro index assignment rest kind terms found matched
    cases rest with
    | none =>
      simp only [matchBagAtWith] at matched
      split at matched
      · rename_i empty
        rw [List.isEmpty_iff.mp empty]
        rw [List.mem_singleton.mp matched]
        exact .refl _
      · cases matched
    | some name =>
      simp only [matchBagAtWith, captureRestWith?_literal, captureRest?, Option.mem_toList] at matched
      simpa [marks] using capture_adds (new := new) matched
  | cons pattern patterns later =>
    intro index assignment rest kind terms found matched
    simp only [matchBagAtWith, List.mem_flatMap] at matched
    obtain ⟨⟨term, selected⟩, chosen, middle, first, remaining⟩ := matched
    have moved := (each pattern (by simp) _ _ _ _ _ first).trans
      (later (fun item member => each item (by simp [member])) _ _ _ _ _ _ remaining)
    refine moved.congr (fun name => by simp) fun word => ?_
    obtain ⟨bound, here⟩ := List.mem_zipIdx_iff_getElem?.mp chosen |> List.getElem?_eq_some_iff.mp
    rw [← here, ← List.flatMap_cons]
    exact ((List.getElem_cons_eraseIdx_perm bound).flatMap_right (marks new)).mem_iff

/-- **What a side has matched has the free words where its names are**, also with declared bindings. -/
theorem match_adds (ambient : ℕ) (site : RulePatternSite) (pattern : Pattern) : avoids new pattern = true →
    noExplicitSubst pattern = true → ∀ (path : List ℕ) (depth : ℕ) (assignment : Assignment) (term : Pattern)
      (found : Assignment), found ∈ matchAtWith literalBodyComparison rule spec ambient site path depth assignment
        pattern term → Adds new assignment found pattern.freeFvarNames (marks new term) := by
  induction pattern using Pattern.inductionOn with
  | hbvar expected =>
    intro _ _ path depth assignment term found matched
    cases term with
    | bvar actual =>
      simp only [matchAtWith] at matched
      split at matched
      · rw [List.mem_singleton.mp matched]
        exact .refl _
      · cases matched
    | _ => simp [matchAtWith] at matched
  | hfvar name =>
    intro _ _ path depth assignment term found matched
    simp only [matchAtWith, captureWith?_literal, Option.mem_toList] at matched
    exact capture_adds matched
  | happly label patterns each =>
    intro quiet plain path depth assignment term found matched
    simp only [avoids, Bool.and_eq_true, decide_eq_true_eq] at quiet
    cases term with
    | apply actual terms =>
      simp only [matchAtWith] at matched
      split at matched
      · rename_i same
        simp only [beq_iff_eq] at same
        subst same
        rw [marks_other quiet.1, Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap]
        exact matchArgs_adds ambient site path depth patterns
          (fun item member => each item member (avoidsList_iff.mp quiet.2 item member)
            (plain_list (by simpa [noExplicitSubst] using plain) item member)) 0 assignment terms found matched
      · cases matched
    | _ => simp [matchAtWith] at matched
  | hlambda _ _ inner =>
    intro quiet plain path depth assignment term found matched
    cases term with
    | lambda _ body =>
      simp only [matchAtWith] at matched
      exact inner (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain) _ _ _ body _ matched
    | _ => simp [matchAtWith] at matched
  | hmultiLambda arity _ _ inner =>
    intro quiet plain path depth assignment term found matched
    cases term with
    | multiLambda actual _ body =>
      simp only [matchAtWith] at matched
      split at matched
      · exact inner (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain) _ _ _ body _ matched
      · cases matched
    | _ => simp [matchAtWith] at matched
  | hsubst _ _ _ _ => intro _ plain; simp [noExplicitSubst] at plain
  | hcollection kind patterns rest each =>
    intro quiet plain path depth assignment term found matched
    simp only [avoids] at quiet
    have parts := fun item member => each item member (avoidsList_iff.mp quiet item member)
      (plain_list (by simpa [noExplicitSubst] using plain) item member)
    cases term with
    | collection actualKind terms actualRest =>
      simp only [marks, marksList_eq_flatMap, Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap]
      unfold matchAtWith at matched
      split at matched
      · split at matched
        · cases rest with
          | none =>
            simpa using matchArgs_adds ambient site path depth patterns parts 0 assignment terms found matched
          | some name =>
            simp only [List.mem_filterMap] at matched
            obtain ⟨middle, first, captured⟩ := matched
            simp only [captureRestWith?_literal, captureRest?] at captured
            have moved := (matchArgs_adds ambient site path depth patterns parts 0 assignment _ middle first).trans
              (capture_adds (new := new) captured)
            refine moved.congr (fun _ => by simp) fun word => ?_
            simp only [marks, marksList_eq_flatMap]
            rw [← List.flatMap_append, List.take_append_drop]
        · exact matchBag_adds ambient site path depth patterns parts 0 assignment rest kind terms found matched
      · cases matched
    | _ => simp [matchAtWith] at matched

theorem makeArgs_marks (ambient : ℕ) (site : RulePatternSite) (path : List ℕ) (depth : ℕ) (assignment : Assignment)
    (patterns : List Pattern)
    (each : ∀ pattern ∈ patterns, ∀ (path : List ℕ) (result : Pattern),
      instantiateWith? Substitution.instantiateBVar rule spec ambient site path depth assignment pattern = some result →
        ∀ {word : String × ℕ}, word ∈ marks new result ↔ ∃ name ∈ pattern.freeFvarNames, ∃ value,
          lookup assignment name = some value ∧ word ∈ marks new value.body) :
    ∀ (index : ℕ) (results : List Pattern),
      instantiateArgsWith? Substitution.instantiateBVar rule spec ambient site path depth assignment index patterns =
          some results →
        ∀ {word : String × ℕ}, word ∈ results.flatMap (marks new) ↔
          ∃ name ∈ patterns.flatMap Pattern.freeFvarNames, ∃ value,
            lookup assignment name = some value ∧ word ∈ marks new value.body := by
  induction patterns with
  | nil =>
    intro index results built word
    simp only [instantiateArgsWith?, Option.some.injEq] at built
    subst built
    simp
  | cons pattern patterns later =>
    intro index results built word
    simp only [instantiateArgsWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨head, first, tail, rest, built⟩ := built
    simp only [Option.some.injEq] at built
    subst built
    simp only [List.flatMap_cons, List.mem_append, or_and_right, exists_or]
    exact or_congr (each pattern (by simp) _ _ first)
      (later (fun item member => each item (by simp [member])) _ _ rest)

/-- **What a side becomes has the free words where its names are**, also with declared bindings. -/
theorem make_marks (uses : IgnoresUses new spec) (ambient : ℕ) (site : RulePatternSite) (pattern : Pattern) :
    avoids new pattern = true → noExplicitSubst pattern = true →
      ∀ (path : List ℕ) (depth : ℕ) (assignment : Assignment) (result : Pattern),
        instantiateWith? Substitution.instantiateBVar rule spec ambient site path depth assignment pattern =
            some result →
          ∀ {word : String × ℕ}, word ∈ marks new result ↔ ∃ name ∈ pattern.freeFvarNames, ∃ value,
            lookup assignment name = some value ∧ word ∈ marks new value.body := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
    intro _ _ path depth assignment result built word
    simp only [instantiateWith?, Option.some.injEq] at built
    subst built
    simp [marks, Pattern.freeFvarNames]
  | hfvar name =>
    intro _ _ path depth assignment result built word
    simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨value, stored, arguments, supplied, made⟩ := built
    simp only [Pattern.freeFvarNames, List.mem_singleton, exists_eq_left, stored, Option.some.injEq, exists_eq_left',
      marks_instantiated (uses.arguments supplied) made]
  | happly label patterns each =>
    intro quiet plain path depth assignment result built word
    simp only [avoids, Bool.and_eq_true, decide_eq_true_eq] at quiet
    simp only [noExplicitSubst] at plain
    simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨results, row, built⟩ := built
    simp only [Option.some.injEq] at built
    subst built
    rw [marks_other quiet.1, Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap]
    exact makeArgs_marks ambient site path depth assignment patterns (fun item member path' =>
      each item member (avoidsList_iff.mp quiet.2 item member) (plain_list plain item member) path' depth assignment)
      0 results row
  | hlambda _ _ inner =>
    intro quiet plain path depth assignment result built word
    simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨body, first, built⟩ := built
    simp only [Option.some.injEq] at built
    subst built
    exact inner (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain) _ _ _ body first
  | hmultiLambda _ _ _ inner =>
    intro quiet plain path depth assignment result built word
    simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨body, first, built⟩ := built
    simp only [Option.some.injEq] at built
    subst built
    exact inner (by simpa [avoids] using quiet) (by simpa [noExplicitSubst] using plain) _ _ _ body first
  | hsubst _ _ _ _ => intro _ plain; simp [noExplicitSubst] at plain
  | hcollection kind patterns rest each =>
    intro quiet plain path depth assignment result built word
    simp only [avoids] at quiet
    simp only [noExplicitSubst] at plain
    simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
    obtain ⟨explicit, row, built⟩ := built
    have shown := makeArgs_marks ambient site path depth assignment patterns (fun item member path' =>
      each item member (avoidsList_iff.mp quiet item member) (plain_list plain item member) path' depth assignment)
      0 explicit row (word := word)
    simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap]
    cases rest with
    | none =>
      simp only [Option.some.injEq] at built
      subst built
      simpa [marks] using shown
    | some name =>
      simp only [Option.bind_eq_some_iff] at built
      obtain ⟨value, stored, arguments, supplied, residual, made, built⟩ := built
      have same := marks_instantiated (uses.arguments supplied) made
      cases residual with
      | collection actualKind elements residualRest =>
        cases residualRest with
        | none =>
          simp only at built
          split_ifs at built
          simp only [Option.some.injEq] at built
          subst built
          simp only [marks, marksList_eq_flatMap] at same
          simp only [marks, marksList_eq_flatMap, List.flatMap_append, List.mem_append, Option.toList_some,
            List.mem_singleton, or_and_right, exists_or, exists_eq_left, stored, Option.some.injEq, exists_eq_left',
            shown, same]
        | some _ => simp at built
      | _ => simp at built

/-! ## Equations keep the free words -/

/-- **An equation that ignores the words and keeps what it says them of**: it has the same names on both sides. One
side may be just a name, as in `@*x = x`; but `x * 0 = 0` loses `x`. -/
structure Keeps (new : List String) (equation : Equation) : Prop extends Ignores new equation where
  same : ∀ name, name ∈ equation.left.freeFvarNames ↔ name ∈ equation.right.freeFvarNames

section Instances

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source} {equation : Equation}

theorem Keeps.oriented (keeps : Keeps new equation) (orientation : Orientation) (name : String) :
    name ∈ (orientedRule equation orientation).left.freeFvarNames ↔
      name ∈ (orientedRule equation orientation).right.freeFvarNames := by
  cases orientation
  · exact keeps.same name
  · exact (keeps.same name).symm

/-- The two sides of an instance have the same free words outermost. -/
theorem marks_instance (keeps : ∀ equation ∈ language.equations, Keeps new equation) {fuel : ℕ}
    {source target : Pattern} (law : EquationInstanceAt base language fuel source target) (word : String × ℕ) :
    word ∈ marks new source ↔ word ∈ marks new target := by
  have raw : ∀ {left right : Pattern} {bindings : Bindings}, MatchRel left source bindings →
      avoids new left = true → noExplicitSubst left = true → avoids new right = true → noExplicitSubst right = true →
        (∀ name, name ∈ left.freeFvarNames ↔ name ∈ right.freeFvarNames) →
          (∀ rest, rest ∈ rests right → rest ∈ rests left) →
            (word ∈ marks new source ↔ word ∈ marks new (applyBindings bindings right)) := by
    intro left right bindings matched one oneFlat other otherFlat same listing
    rw [marks_matched matched one oneFlat, marks_applied right other otherFlat
      fun rest inside => rest_listed matched rest (listing rest inside)]
    constructor
    · rintro ⟨name, value, found, inside⟩
      exact ⟨name, (same name).mp ((raw_matching_names_recursive matched name).mp (named_of_find found)), value, found,
        inside⟩
    · rintro ⟨name, _, value, found, inside⟩
      exact ⟨name, value, found, inside⟩
  cases law with
  | forward member _ matched premises built _ =>
    have here := keeps _ member
    rw [here.unconditional] at premises
    obtain rfl := premises_nil premises
    rw [← built]
    exact raw (matchPattern_sound matched) here.left here.plainLeft here.right here.plainRight here.same
      fun rest inside => (here.rests rest).mpr inside
  | reverse member _ matched premises built _ =>
    have here := keeps _ member
    rw [here.unconditional] at premises
    obtain rfl := premises_nil premises
    rw [← built]
    exact raw (matchPattern_sound matched) here.right here.plainRight here.left here.plainLeft
      (fun name => (here.same name).symm) fun rest inside => (here.rests rest).mp inside
  | @moving _ orientation _ _ _ _ member _ _ matched premises built =>
    have here := keeps _ member
    rw [here.unconditional] at premises
    obtain rfl := premises_nil premises
    have one := here.toIgnores.orientedLeft orientation
    have other := here.toIgnores.orientedRight orientation
    rw [← built, marks_appliedScoped _ _ _ other.2]
    exact raw (matchPattern_sound matched) one.1 one.2 other.1 other.2 (here.oriented orientation)
      fun rest inside => here.toIgnores.orientedRests orientation inside
  | @declared _ orientation ambient _ _ member _ made =>
    have here := keeps _ member
    have empty := here.unconditional
    obtain ⟨spec, captured, final, bound, admitted, sourceScoped, matched, premises, applied, targetScoped⟩ := made
    rw [empty] at premises
    obtain rfl := premises_nil premises
    rw [extendClosed_closedRoot] at applied
    have one := here.toIgnores.orientedLeft orientation
    have other := here.toIgnores.orientedRight orientation
    have added := match_adds (new := new) ambient .left _ one.1 one.2 [] 0 [] source captured matched
    have nothing : ∀ name, lookup [] name = none := fun _ => rfl
    have words := added.words word
    simp only [Holds, nothing, reduceCtorEq, false_and, exists_false, false_or] at words
    rw [← words, make_marks (here.toIgnores.orientedUses bound) ambient .right _ other.1 other.2 [] 0 captured target
      applied]
    constructor
    · rintro ⟨name, value, found, inside⟩
      have there := (added.names name).mp (by rw [found]; rfl)
      simp only [nothing, Option.isSome_none, Bool.false_eq_true, false_or] at there
      exact ⟨name, (here.oriented orientation name).mp there, value, found, inside⟩
    · rintro ⟨name, _, value, found, inside⟩
      exact ⟨name, value, found, inside⟩

end Instances

/-! ## The sorts of the words -/

/-- The sorts of the words: the sorts at which their constructors stand. -/
def wordSorts (new : List String) (language : LanguageDef.Source) : List String :=
  (language.terms.filter fun rule => decide (rule.label ∈ new)).map (·.category)

theorem mem_wordSorts {language : LanguageDef.Source} {rule : GrammarRule} (listed : rule ∈ language.terms)
    (word : rule.label ∈ new) : rule.category ∈ wordSorts new language :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨listed, by simpa using word⟩)

/-- A type that mentions no sort of a word. -/
def Own (new : List String) (language : LanguageDef.Source) (type : TypeExpr) : Prop :=
  ∀ sort ∈ type.baseNames, sort ∉ wordSorts new language

/-- **Only words are applied to words**: no other constructor takes something of the sort of a word, and no collection
contains it. -/
def Apart (new : List String) (language : LanguageDef.Source) : Prop :=
  ∀ rule ∈ language.terms, ∀ parameter ∈ rule.params,
    (rule.label ∈ new → ∃ kind, parameter.typeExpr.mentionsCollection kind = true) → Own new language parameter.typeExpr

theorem label_of_own {language : LanguageDef.Source} {rule : GrammarRule} (listed : rule ∈ language.terms)
    (own : Own new language (.base rule.category)) : rule.label ∉ new := fun word =>
  own rule.category (by simp [TypeExpr.baseNames]) (mem_wordSorts listed word)

theorem own_of_occurs {language : LanguageDef.Source} {kind : CollType} {elementType type : TypeExpr}
    (occurs : CollectionTypeOccurs kind elementType type) (own : Own new language type) :
    Own new language elementType := by
  induction occurs with
  | here => exact own
  | domain _ inner => exact inner fun sort inside => own sort (List.mem_append_left _ inside)
  | codomain _ inner => exact inner fun sort inside => own sort (List.mem_append_right _ inside)
  | binder _ inner => exact inner own
  | element _ inner => exact inner own

theorem own_of_parameter {language : LanguageDef.Source} {parameter : TermParam} {type : TypeExpr}
    (expected : parameterType? parameter = some type) (own : Own new language parameter.typeExpr) :
    Own new language type := by
  intro sort inside
  refine own sort ?_
  unfold parameterType? at expected
  split at expected <;> cases expected <;>
    simp_all [TermParam.typeExpr, TypeExpr.baseNames]

theorem mem_of_bareParams {rule : GrammarRule} {parameter : TermParam} (shape : rule.bareParams = [parameter]) :
    parameter ∈ rule.params := by
  unfold GrammarRule.bareParams at shape
  split at shape
  · rw [shape]
    exact List.mem_singleton_self _
  · simp at shape

section Typed

variable {R : Replacement} {language : LanguageDef.Source} {free : FreeTypeContext}

mutual
  /-- **A term of a sort that is not one of the words' has no outermost word**, except in a substitution that is
  written in it, so that the replacement leaves it as it is. -/
  theorem act_typed (apart : Apart R.new language) {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr}
      (typed : HasType language free bound pattern type) (own : Own R.new language type) : R.act pattern = pattern := by
    cases typed with
    | bvar _ => rfl
    | fvar _ => rfl
    | constructor listed _ arguments =>
      have other := label_of_own listed own
      rw [R.act_other other, arguments_act apart arguments fun parameter inside => apart _ listed parameter inside
        fun word => absurd word other]
    | lambda body =>
      simp only [Replacement.act, act_typed apart body fun sort inside => own sort (List.mem_append_right _ inside)]
    | multiLambda body =>
      simp only [Replacement.act, act_typed apart body fun sort inside => own sort (List.mem_append_right _ inside)]
    | subst _ _ => rfl
    | collection elements =>
      simp only [Replacement.act, Replacement.actList_eq_map, elements_act apart elements own]
    | collectionConstructor listed shape elements =>
      have other := label_of_own listed own
      simp only [Replacement.act, Replacement.actList_eq_map, elements_act apart elements
        (apart _ listed _ (mem_of_bareParams shape) fun word => absurd word other)]
  termination_by sizeOf pattern

  theorem arguments_act (apart : Apart R.new language) {bound : List TypeExpr} {patterns : List Pattern}
      {parameters : List TermParam} (typed : ArgumentsHaveTypes language free bound patterns parameters)
      (own : ∀ parameter ∈ parameters, Own R.new language parameter.typeExpr) : patterns.map R.act = patterns := by
    cases typed with
    | nil => rfl
    | cons _ expected head tail =>
      rw [List.map_cons, act_typed apart head (own_of_parameter expected (own _ List.mem_cons_self)),
        arguments_act apart tail fun parameter inside => own parameter (List.mem_cons_of_mem _ inside)]
  termination_by sizeOf patterns

  theorem elements_act (apart : Apart R.new language) {bound : List TypeExpr} {patterns : List Pattern}
      {type : TypeExpr} (typed : ElementsHaveType language free bound patterns type) (own : Own R.new language type) :
      patterns.map R.act = patterns := by
    cases typed with
    | nil => rfl
    | cons head tail => rw [List.map_cons, act_typed apart head own, elements_act apart tail own]
  termination_by sizeOf patterns
end

end Typed

/-! ### The laws of collections -/

section Laws

variable {language : LanguageDef.Source} {ruleOf : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra}

theorem Apart.own_collection (apart : Apart new language) (declared : AlgebraRule language ruleOf kind algebra) :
    Own new language (.base ruleOf.category) := by
  obtain ⟨name, shape⟩ := declared.selfSorted
  exact apart _ declared.authored (.simple name (.collection kind (.base ruleOf.category)))
    (by rw [shape]; exact List.mem_singleton_self _)
    fun _ => ⟨kind, by simp [TermParam.typeExpr, TypeExpr.mentionsCollection]⟩

/-- An operation with laws is not a word, and neither is its unit. -/
theorem Apart.operation (apart : Apart new language) (declared : AlgebraRule language ruleOf kind algebra) :
    ruleOf.label ∉ new ∧ ∀ unit, algebra.unit = some unit → unit ∉ new := by
  have own := apart.own_collection declared
  refine ⟨label_of_own declared.authored own, fun unit named => ?_⟩
  obtain ⟨unitRule, listed, label, category, _⟩ := declared.unitAuthored unit named
  exact label ▸ label_of_own listed (category ▸ own)

theorem map_fixed {change : Pattern → Pattern} : ∀ {elements : List Pattern},
    elements.map change = elements ↔ ∀ element ∈ elements, change element = element
  | [] => by simp
  | element :: elements => by simp [map_fixed (elements := elements)]

theorem collectionValue_inj {first second : List Pattern}
    (same : collectionValue ruleOf kind first = collectionValue ruleOf kind second) : first = second := by
  unfold collectionValue at same
  split at same <;> simpa using same

theorem act_collectionValue {R : Replacement} (other : ruleOf.label ∉ R.new) (elements : List Pattern) :
    R.act (collectionValue ruleOf kind elements) = collectionValue ruleOf kind (elements.map R.act) := by
  unfold collectionValue
  split
  · simp [Replacement.act]
  · rw [R.act_other other]
    simp [Replacement.act]

theorem marks_collectionValue (other : ruleOf.label ∉ new) (elements : List Pattern) :
    marks new (collectionValue ruleOf kind elements) = elements.flatMap (marks new) := by
  unfold collectionValue
  split
  · simp [marks]
  · rw [marks_other other]
    simp [marks]

/-- The members of a collection whose sort is not one of the words'. -/
theorem members_act {R : Replacement} (apart : Apart R.new language)
    (declared : AlgebraRule language ruleOf kind algebra) {elements : List Pattern}
    (sorted : SortedAt language (collectionValue ruleOf kind elements) ruleOf.category) :
    ∀ element ∈ elements, R.act element = element := by
  obtain ⟨_, _, typed⟩ := sorted
  have fixed := act_typed apart typed (apart.own_collection declared)
  rw [act_collectionValue (apart.operation declared).1] at fixed
  exact map_fixed.mp (collectionValue_inj fixed)

theorem typed_members_act {R : Replacement} (apart : Apart R.new language) (listed : ruleOf ∈ language.terms)
    {elements : List Pattern} (typed : CollectionTypedAt language ruleOf kind elements) :
    ∀ element ∈ elements, R.act element = element := by
  obtain ⟨parameter, present, elementType, occurs, _, _, typed⟩ := typed
  have fixed := act_typed apart typed
    (own_of_occurs (type := parameter.typeExpr) (elementType := elementType) occurs
      (apart _ listed parameter present fun _ => ⟨kind, occurs.mentions⟩))
  simp only [Replacement.act, Replacement.actList_eq_map, Pattern.collection.injEq, true_and, and_true] at fixed
  exact map_fixed.mp fixed

/-- **A replacement leaves the laws of collections as they are.** -/
theorem law_act {R : Replacement} (apart : Apart R.new language) {source target : Pattern}
    (law : DerivedInstance language source target) : R.act source = source ∧ R.act target = target := by
  have bare : ∀ {kind : CollType} {elements : List Pattern}, (∀ element ∈ elements, R.act element = element) →
      R.act (.collection kind elements none) = .collection kind elements none := fun fixed => by
    simp only [Replacement.act, Replacement.actList_eq_map, map_fixed.mpr fixed]
  have value : ∀ {rule : GrammarRule} {kind : CollType} {elements : List Pattern}, rule.label ∉ R.new →
      (∀ element ∈ elements, R.act element = element) →
        R.act (collectionValue rule kind elements) = collectionValue rule kind elements := fun other fixed => by
    rw [act_collectionValue other, map_fixed.mpr fixed]
  cases law with
  | bagPerm listed typed same | setPerm listed typed same =>
    have fixed := typed_members_act apart listed typed
    exact ⟨bare fixed, bare fun element inside => fixed element (same.mem_iff.mpr inside)⟩
  | setDedup listed typed =>
    have fixed := typed_members_act apart listed typed
    exact ⟨bare fixed, bare fun element inside => fixed element (List.mem_cons_of_mem _ inside)⟩
  | flatten declared _ sorted =>
    have other := (apart.operation declared).1
    have fixed := members_act apart declared sorted
    refine ⟨value other fixed, value other fun element inside => ?_⟩
    have nested := fixed (collectionValue _ _ _) (List.mem_append_right _ List.mem_cons_self)
    rw [act_collectionValue other] at nested
    simp only [List.mem_append] at inside
    rcases inside with (inside | inside) | inside
    · exact fixed element (List.mem_append_left _ inside)
    · exact map_fixed.mp (collectionValue_inj nested) element inside
    · exact fixed element (List.mem_append_right _ (List.mem_cons_of_mem _ inside))
  | singleton declared _ sorted =>
    have fixed := members_act apart declared sorted
    exact ⟨value (apart.operation declared).1 fixed, fixed _ (List.mem_singleton_self _)⟩
  | unitElim declared _ sorted =>
    have fixed := members_act apart declared sorted
    refine ⟨value (apart.operation declared).1 fixed, value (apart.operation declared).1 fun element inside => ?_⟩
    rcases List.mem_append.mp inside with inside | inside
    · exact fixed element (List.mem_append_left _ inside)
    · exact fixed element (List.mem_append_right _ (List.mem_cons_of_mem _ inside))
  | emptyUnit declared named sorted =>
    refine ⟨value (apart.operation declared).1 (members_act apart declared sorted), ?_⟩
    rw [R.act_other ((apart.operation declared).2 _ named)]
    rfl

/-- The laws of collections keep the outermost words. -/
theorem marks_law (apart : Apart new language) {source target : Pattern} (law : DerivedInstance language source target)
    (word : String × ℕ) : word ∈ marks new source ↔ word ∈ marks new target := by
  cases law with
  | bagPerm _ _ same | setPerm _ _ same =>
    simp only [marks, marksList_eq_flatMap]
    exact (same.flatMap_right (marks new)).mem_iff
  | setDedup _ _ => simp [marks]
  | flatten declared _ _ =>
    have other := (apart.operation declared).1
    simp [marks_collectionValue other]
  | singleton declared _ _ => simp [marks_collectionValue (apart.operation declared).1]
  | unitElim declared named _ =>
    have other := apart.operation declared
    simp [marks_collectionValue other.1, marks_other (other.2 _ named)]
  | emptyUnit declared named _ =>
    have other := apart.operation declared
    simp [marks_collectionValue other.1, marks_other (other.2 _ named)]

end Laws

/-! ## Equal terms have the same free words -/

/-- **The words are free in the language**: each equation ignores them and has the same names on both sides, and only
words are applied to words. -/
structure Free (new : List String) (language : LanguageDef.Source) : Prop where
  equations : ∀ equation ∈ language.equations, Keeps new equation
  apart : Apart new language

section Equal

variable {base : BasePremiseEvaluator} {language : LanguageDef.Source}

private theorem marks_fill {first second : Pattern} (same : ∀ word, word ∈ marks new first ↔ word ∈ marks new second) :
    ∀ (context : OneHoleContext) (word : String × ℕ),
      word ∈ marks new (context.fill first) ↔ word ∈ marks new (context.fill second)
  | .hole, word => same word
  | .apply label before inner after, word => by
      simp only [OneHoleContext.fill]
      by_cases inside : label ∈ new
      · simp [marks_word inside]
      · simp only [marks_other inside, List.flatMap_append, List.flatMap_cons, List.mem_append,
          marks_fill same inner word]
  | .lambda _ inner, word => marks_fill same inner word
  | .multiLambda _ _ inner, word => marks_fill same inner word
  | .substBody inner _, word => by
      simp only [OneHoleContext.fill, marks, List.mem_append, marks_fill same inner word]
  | .substReplacement _ inner, word => by
      simp only [OneHoleContext.fill, marks, List.mem_append, marks_fill same inner word]
  | .collection _ _ inner _ _, word => by
      simp only [OneHoleContext.fill, marks, marksList_eq_flatMap, List.flatMap_append, List.flatMap_cons,
        List.mem_append, marks_fill same inner word]

/-- **Equal terms have the same free words outermost**, each applied to as many parts. -/
theorem marks_equal (free : Free new language) {first second : Pattern}
    (equal : EquationEquiv base language first second) (word : String × ℕ) :
    word ∈ marks new first ↔ word ∈ marks new second := by
  induction equal with
  | rel _ _ step =>
    cases step with
    | inContext context law =>
      refine marks_fill (fun word => ?_) context word
      rcases law with ⟨_, law⟩ | law
      · exact marks_instance free.equations law word
      · exact marks_law free.apart law word
  | refl _ => exact Iff.rfl
  | symm _ _ _ earlier => exact earlier.symm
  | trans _ _ _ _ _ one two => exact one.trans two

/-- Whether a term avoids the words is the same for equal terms. -/
theorem avoids_equal (free : Free new language) {first second : Pattern}
    (equal : EquationEquiv base language first second) : avoids new first = true ↔ avoids new second = true := by
  simp only [avoids_iff_marks, List.eq_nil_iff_forall_not_mem]
  exact forall_congr' fun word => not_congr (marks_equal free equal word)

/-! ### The parts of a word -/

/-- The replacement that puts one of its parts in the place of a word. -/
def part (new : List String) (index : ℕ) : Replacement where
  new := new
  put _ parts := parts.getD index (.fvar "")
  lifts cutoff shift _ parts := by
    rw [show (Pattern.fvar "") = liftBVars cutoff shift (.fvar "") from rfl, List.getD_map]
    rfl
  substitutes assignment _ parts := by
    rw [show (Pattern.fvar "") = substitute assignment (.fvar "") from rfl, List.getD_map]
    rfl
  scopes {_ _ parts} inside := by
    by_cases bound : index < parts.length
    · rw [List.getD_eq_getElem _ _ bound]
      exact inside _ (List.getElem_mem bound)
    · rw [List.getD_eq_default _ _ (by omega)]
      rfl

/-- **Equal terms that begin with free words have equal parts.** For this it is enough that the equations ignore the
words; they may lose names. -/
theorem parts_equal (ignores : ∀ equation ∈ language.equations, Ignores new equation) (apart : Apart new language)
    {label other : String} {parts others : List Pattern} (one : label ∈ new) (two : other ∈ new)
    (equal : EquationEquiv base language (.apply label parts) (.apply other others)) (index : ℕ) :
    EquationEquiv base language (parts.getD index (.fvar "")) (others.getD index (.fvar "")) := by
  have moved := (part new index).equal_act (base := base) (language := language) ignores (fun law => by
    obtain ⟨source, target⟩ := law_act (R := part new index) apart law
    rw [source, target]
    exact .rel _ _ (.inContext .hole (.inr law))) (by
      intro _ word parts others same
      clear word
      show EquationEquiv base language (parts.getD index _) (others.getD index _)
      induction same generalizing index with
      | nil => exact .refl _
      | cons head _ more =>
        cases index with
        | zero => exact head
        | succ index => exact more index) equal
  rwa [Replacement.act_word _ one, Replacement.act_word _ two] at moved

/-- **A word that no equation mentions is free**: terms that begin with free words are equal only if they begin with the
same word and are equal part by part. The equations may have a name for one side, as in `@*x = x`, rests of collections,
and names that move across binders. -/
theorem free_word (free : Free new language) {label other : String} {parts others : List Pattern} (one : label ∈ new)
    (two : other ∈ new) (equal : EquationEquiv base language (.apply label parts) (.apply other others)) :
    label = other ∧ List.Forall₂ (EquationEquiv base language) parts others := by
  have same := (marks_equal free equal (label, parts.length)).mp (by simp [marks_word one])
  simp only [marks_word two, List.mem_singleton, Prod.mk.injEq] at same
  refine ⟨same.1, List.forall₂_iff_get.mpr ⟨same.2, fun index here there => ?_⟩⟩
  have found := parts_equal (fun equation listed => (free.equations equation listed).toIgnores) free.apart one two equal
    index
  rwa [List.getD_eq_getElem _ _ here, List.getD_eq_getElem _ _ there] at found

end Equal

/-! ## The same as a computation -/

/-- The equation ignores the words and has the same names on both sides. -/
def keeps (new : List String) (equation : Equation) : Bool :=
  equation.premises.isEmpty && avoids new equation.left && avoids new equation.right &&
    noExplicitSubst equation.left && noExplicitSubst equation.right &&
    (rests equation.left).all (fun rest => (rests equation.right).contains rest) &&
    (rests equation.right).all (fun rest => (rests equation.left).contains rest) &&
    (match equation.bindings with
      | none => true
      | some spec => spec.occurrences.all fun row => row.arguments.all (avoids new)) &&
    equation.left.freeFvarNames.all (fun name => equation.right.freeFvarNames.contains name) &&
    equation.right.freeFvarNames.all (fun name => equation.left.freeFvarNames.contains name)

theorem keeps_sound {equation : Equation} (checked : keeps new equation = true) : Keeps new equation := by
  simp only [keeps, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, List.contains_iff_mem] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨none, left⟩, right⟩, plainLeft⟩, plainRight⟩, one⟩, other⟩, uses⟩, forth⟩, back⟩ := checked
  refine ⟨⟨none, left, right, plainLeft, plainRight, fun rest => ⟨one rest, other rest⟩, fun spec declared => ?_⟩,
    fun name => ⟨forth name, back name⟩⟩
  rw [declared] at uses
  exact fun row listed argument inside => List.all_eq_true.mp (List.all_eq_true.mp uses row listed) argument inside

/-- Only words are applied to words. -/
def apart (new : List String) (language : LanguageDef.Source) : Bool :=
  language.terms.all fun rule => rule.params.all fun parameter =>
    (decide (rule.label ∈ new) &&
      [CollType.vec, .hashBag, .hashSet].all fun kind => !parameter.typeExpr.mentionsCollection kind) ||
    parameter.typeExpr.baseNames.all fun sort => !(wordSorts new language).contains sort

theorem apart_sound {language : LanguageDef.Source} (checked : apart new language = true) : Apart new language := by
  intro rule listed parameter present asks sort inside
  have found := List.all_eq_true.mp (List.all_eq_true.mp checked rule listed) parameter present
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at found
  rcases found with ⟨word, flat⟩ | own
  · obtain ⟨kind, mentions⟩ := asks word
    have none := flat kind (by cases kind <;> simp)
    rw [mentions] at none
    cases none
  · have there := own sort inside
    simpa using there

/-- The words are free in the language. -/
def free (new : List String) (language : LanguageDef.Source) : Bool := language.equations.all (keeps new) && apart new language

theorem free_sound {language : LanguageDef.Source} (checked : free new language = true) : Free new language := by
  simp only [free, Bool.and_eq_true] at checked
  exact ⟨fun equation listed => keeps_sound (List.all_eq_true.mp checked.1 equation listed), apart_sound checked.2⟩

/-! ## Examples -/

namespace Controls

/-- `{new x. p, ...rest} = new x. {p, ...rest}`: the rest moves across a binder. -/
def extrusion : Equation where
  name := "extrusion"
  typeContext := [("p", .base "T"), ("rest", .collection .hashBag (.base "T"))]
  premises := []
  left := .collection .hashBag [.apply "new" [.lambda none (.fvar "p")]] (some "rest")
  right := .apply "new" [.lambda none (.collection .hashBag [.fvar "p"] (some "rest"))]

/-- `x * 0 = 0`: the name `x` is lost. -/
def absorption : Equation where
  name := "absorption"
  typeContext := [("x", .base "T")]
  premises := []
  left := .apply "times" [.fvar "x", .apply "zero" []]
  right := .apply "zero" []

/-- Both equations ignore the word `coin`, but only the first one keeps what it is said of. -/
theorem extrusion_keeps : keeps ["coin"] extrusion = true ∧ keeps ["coin"] absorption = false ∧
    Ignores ["coin"] absorption :=
  ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by simp [absorption, rests, restsList], by simp [absorption]⟩

/-- An equation about the word does not ignore it: `coin(x) = x`. -/
theorem about_the_word : keeps ["coin"] { absorption with left := .apply "coin" [.fvar "x"], right := .fvar "x" } =
    false := by decide +kernel

end Controls

end Mettapedia.GSLT.LanguageDef.FreeWords
