module

public import Mettapedia.GSLT.LanguageDef.SortedEquationInstance
public import Mettapedia.GSLT.LanguageDef.CaptureScope
public import Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderTyping

/-!
# The capture convention and its binding declaration agree

The sorted equation theory reads an equation in one of two ways (`SortedEquationInstanceAt`). An equation the ordinary
matcher reads is read by the capture convention: each metavariable depends on the binders above its capture, its
orientation is typed by `RuleTyping`, and its reduct is the scope-correct applier's. An equation with binders that
declares its binding dependencies is read under its declaration: its orientation is typed against the declaration
(`DeclaredTyping`), and its reduct instantiates each occurrence with the arguments the declaration gives it. The
capture convention is one binding declaration (`CaptureBindingSpec.captureBindingSpec`), and the two readings agree
on it.

* **Produced sides** (`declaredHasType_of_weakening`, `weakening_of_declaredHasType`). A produced side free of explicit
  substitutions is typed under weakening (`weakeningContext`) exactly when it is typed against a declaration giving
  each metavariable the sorts of its scope and each occurrence its capture spine: a capture spine supplies its
  dependencies from the outermost binders of the occurrence (`argumentsTyped_captureSpine`,
  `suffix_of_argumentsTyped_captureSpine`).
* **The typing agreement** (`declaredTyping_captureBindingSpec`, `ruleTyping_of_declaredTyping_captureBindingSpec`).
  A rule typed by the capture convention is typed against its capture declaration at the same scope, when its
  metavariables are declared once, every metavariable of its instances occurs on its matched side, and its produced
  side holds no explicit substitution; and conversely. A typing against a capture declaration fixes the scope at the
  declaration's sorts (`scope_of_declaredTyping`), so the declaration of an equation fixes the sorts of the binders its
  metavariables depend on, which the capture convention leaves to the typing of each instance.
* **The reduct agreement** (`ruleReduct?_of_capture`). Under a declaration reading as its capture declaration, the
  reduct of a premise-free rule is the capture convention's.
* **The instance agreement** (`sortedEquationInstanceAt_captureDeclared`,
  `sortedEquationInstanceAt_of_captureDeclared`). The equation declaring its capture convention at sorts `sorts`
  (`captureDeclared`) addresses its own sides, and its reverse orientation reads the declaration with the sides
  exchanged (`arguments?_captureDeclared_reverse`). An instance of a premise-free equation through one orientation,
  read by the capture convention at a scope agreeing with `sorts` on the declared metavariables, is an instance of the
  equation declaring its capture convention at `sorts`; and an instance of the equation declaring its capture
  convention at any sorts is an instance of the equation read by the ordinary matcher, at the same source, target and
  place. A typing by the capture convention reads its scope only at the metavariables of its instances
  (`ruleTyping_of_agree`).

A match binds only metavariables of its matched side (`matchRel_names`), and sorted bindings bind every metavariable
of the instances (`bound_of_sortedBindings`), so every metavariable of an instance occurs on its matched side
(`mem_freeFvarNames_of_sorted`), as a typing against a declaration requires.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel MatchArgsRel MatchBagRel matchPattern_iff_matchRel)
open Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection (merge_members)
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst allNoExplicitSubst)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator PremisesAt)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (dependencies? arguments?)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (captureSpine captureSpine_length captureBindingSpec SpineOccurrence
  spineOccurrences spineOccurrencesList dependencies?_captureBindingSpec arguments?_captureBindingSpec)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (firstOccurrence? firstOccurrenceList? firstOccurrence?_entry
  bindingArguments? bindingArguments?_captureBindingSpec captureDepth_of_firstOccurrence?)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ruleReduct? captureSites captureOf readsByCapture
  ruleReduct?_of_readsByCapture)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule orientedRule_typeContext exchangeSite
  exchangeOccurrence exchangeBindings)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule applyBindingsForRule_eq_syntactic)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedBindings SortedEquationInstanceAt readsRaw)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping
open Mettapedia.GSLT.LanguageDef.CaptureScope

/-! ## Capture spines as typed arguments -/

/-- The capture spine of a capture at its own depth names the capture binders in order. -/
theorem captureSpine_self (capture : Nat) : captureSpine capture capture = (List.range capture).map Pattern.bvar := by
  simp [captureSpine]

/-- **A capture spine supplies its dependencies** when their sorts are the outermost binders of the occurrence. -/
theorem argumentsTyped_captureSpine {sorts bound : List TypeExpr} (suffix : sorts <:+ bound) :
    ArgumentsTyped bound (captureSpine sorts.length bound.length) sorts := by
  obtain ⟨inserted, rfl⟩ := suffix
  refine List.forall₂_iff_get.mpr ⟨by simp, fun index inSpine inSorts => ?_⟩
  refine ⟨inserted.length + index, ?_, ?_⟩
  · simp only [captureSpine, List.get_eq_getElem, List.getElem_map, List.getElem_range, List.length_append]
    congr 1
    omega
  · rw [List.getElem?_append_right (by omega)]
    simp

/-- **A capture spine that supplies its dependencies** places their sorts at the outermost binders of the
occurrence. -/
theorem suffix_of_argumentsTyped_captureSpine {sorts bound : List TypeExpr}
    (typed : ArgumentsTyped bound (captureSpine sorts.length bound.length) sorts) : sorts <:+ bound := by
  have entry : ∀ index (inside : index < sorts.length),
      bound[bound.length - sorts.length + index]? = some sorts[index] := by
    intro index inside
    obtain ⟨found, same, lookup⟩ := (List.forall₂_iff_get.mp typed).2 index (by simpa using inside) inside
    simp only [captureSpine, List.get_eq_getElem, List.getElem_map, List.getElem_range, Pattern.bvar.injEq] at same
    rw [same]
    exact lookup
  have fits : sorts.length ≤ bound.length := by
    by_contra short
    have outside := entry (sorts.length - 1) (by omega)
    rw [List.getElem?_eq_none (by omega)] at outside
    cases outside
  rw [List.suffix_iff_eq_drop]
  refine List.ext_getElem (by simp; omega) fun index inSorts inDrop => ?_
  have found := entry index inSorts
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at found
  simp only [List.getElem_drop]
  exact found.symm

/-! ## Metavariables and their first occurrences -/

mutual
/-- **A metavariable of a pattern has a first occurrence there.** -/
theorem firstOccurrence?_of_mem (name : String) :
    ∀ (pattern : Pattern), name ∈ pattern.freeFvarNames → ∃ path, firstOccurrence? name pattern = some path
  | .bvar _, member => by simp [Pattern.freeFvarNames] at member
  | .fvar other, member => by
      simp only [Pattern.freeFvarNames, List.mem_singleton] at member
      subst member
      exact ⟨[], by simp [firstOccurrence?]⟩
  | .apply _ arguments, member => by
      simpa only [firstOccurrence?] using
        firstOccurrenceList?_of_mem name 0 arguments (by simpa only [Pattern.freeFvarNames] using member)
  | .lambda _ body, member => by
      obtain ⟨path, found⟩ :=
        firstOccurrence?_of_mem name body (by simpa only [Pattern.freeFvarNames] using member)
      exact ⟨0 :: path, by simp [firstOccurrence?, found]⟩
  | .multiLambda _ _ body, member => by
      obtain ⟨path, found⟩ :=
        firstOccurrence?_of_mem name body (by simpa only [Pattern.freeFvarNames] using member)
      exact ⟨0 :: path, by simp [firstOccurrence?, found]⟩
  | .subst body replacement, member => by
      simp only [Pattern.freeFvarNames, List.mem_append] at member
      simp only [firstOccurrence?]
      cases found : firstOccurrence? name body with
      | some path => exact ⟨0 :: path, rfl⟩
      | none =>
          rcases member with inBody | inReplacement
          · obtain ⟨path, found'⟩ := firstOccurrence?_of_mem name body inBody
            rw [found] at found'
            cases found'
          · obtain ⟨path, found'⟩ := firstOccurrence?_of_mem name replacement inReplacement
            exact ⟨1 :: path, by simp [found']⟩
  | .collection _ elements rest, member => by
      simp only [Pattern.freeFvarNames, List.mem_append] at member
      simp only [firstOccurrence?]
      cases found : firstOccurrenceList? name 0 elements with
      | some path => exact ⟨path, rfl⟩
      | none =>
          rcases member with inElements | inRest
          · obtain ⟨path, found'⟩ := firstOccurrenceList?_of_mem name 0 elements inElements
            rw [found] at found'
            cases found'
          · cases rest with
            | none => cases inRest
            | some other =>
                simp only [Option.toList_some, List.mem_singleton] at inRest
                subst inRest
                exact ⟨[elements.length], by simp⟩

/-- The ordered companion. -/
theorem firstOccurrenceList?_of_mem (name : String) :
    ∀ (start : Nat) (patterns : List Pattern), name ∈ Pattern.freeFvarNamesList patterns →
      ∃ path, firstOccurrenceList? name start patterns = some path
  | _, [], member => by simp [Pattern.freeFvarNamesList] at member
  | start, pattern :: patterns, member => by
      simp only [Pattern.freeFvarNamesList, List.mem_append] at member
      simp only [firstOccurrenceList?]
      cases found : firstOccurrence? name pattern with
      | some path => exact ⟨start :: path, rfl⟩
      | none =>
          rcases member with here | later
          · obtain ⟨path, found'⟩ := firstOccurrence?_of_mem name pattern here
            rw [found] at found'
            cases found'
          · exact firstOccurrenceList?_of_mem name (start + 1) patterns later
end

/-- A metavariable of a pattern is captured there. -/
theorem captureDepth_isSome_of_mem {name : String} {pattern : Pattern} (member : name ∈ pattern.freeFvarNames)
    (depth : Nat) : (captureDepth name depth pattern).isSome := by
  obtain ⟨_, found⟩ := firstOccurrence?_of_mem name pattern member
  exact captureDepth_of_firstOccurrence? found

/-! ## Matching binds metavariables of the matched side -/

mutual
/-- **A match binds only metavariables of its schema.** -/
theorem matchRel_names : ∀ {pattern term : Pattern} {bindings : Bindings}, MatchRel pattern term bindings →
    ∀ entry ∈ bindings, entry.1 ∈ pattern.freeFvarNames
  | _, _, _, .fvar, entry, member => by
      simp only [List.mem_singleton] at member
      subst member
      simp [Pattern.freeFvarNames]
  | _, _, _, .bvar, _, member => by cases member
  | _, _, _, .apply arguments _, entry, member => by
      simpa only [Pattern.freeFvarNames] using matchArgsRel_names arguments entry member
  | _, _, _, .lambda body, entry, member => by
      simpa only [Pattern.freeFvarNames] using matchRel_names body entry member
  | _, _, _, .multiLambda body, entry, member => by
      simpa only [Pattern.freeFvarNames] using matchRel_names body entry member
  | _, _, _, .collection _ bag, entry, member => by
      simpa only [Pattern.freeFvarNames] using matchBagRel_names bag entry member
  | _, _, _, .vector arguments, entry, member => by
      simpa [Pattern.freeFvarNames] using matchArgsRel_names arguments entry member
  | _, _, _, .vectorRest arguments merged, entry, member => by
      simp only [Pattern.freeFvarNames, List.mem_append]
      rcases List.mem_append.mp (merge_members merged member) with fromPrefix | fromRest
      · exact .inl (matchArgsRel_names arguments entry fromPrefix)
      · simp only [List.mem_singleton] at fromRest
        subst fromRest
        simp
  | _, _, _, .subst body replacement merged, entry, member => by
      simp only [Pattern.freeFvarNames, List.mem_append]
      rcases List.mem_append.mp (merge_members merged member) with inBody | inReplacement
      · exact .inl (matchRel_names body entry inBody)
      · exact .inr (matchRel_names replacement entry inReplacement)

/-- The ordered companion: a match of argument lists binds only metavariables of the schemas. -/
theorem matchArgsRel_names : ∀ {patterns terms : List Pattern} {bindings : Bindings},
    MatchArgsRel patterns terms bindings → ∀ entry ∈ bindings, entry.1 ∈ Pattern.freeFvarNamesList patterns
  | _, _, _, .nil, _, member => by cases member
  | _, _, _, .cons head tail merged, entry, member => by
      simp only [Pattern.freeFvarNamesList, List.mem_append]
      rcases List.mem_append.mp (merge_members merged member) with inHead | inTail
      · exact .inl (matchRel_names head entry inHead)
      · exact .inr (matchArgsRel_names tail entry inTail)

/-- The multiset companion: a bag match binds only metavariables of the element schemas and the rest. -/
theorem matchBagRel_names : ∀ {patterns : List Pattern} {rest : Option String} {kind : CollType}
    {terms : List Pattern} {bindings : Bindings}, MatchBagRel patterns rest kind terms bindings →
      ∀ entry ∈ bindings, entry.1 ∈ Pattern.freeFvarNamesList patterns ++ rest.toList
  | _, _, _, _, _, .nilNoRest, _, member => by cases member
  | _, _, _, _, _, .nilRest, entry, member => by
      simp only [List.mem_singleton] at member
      subst member
      simp [Pattern.freeFvarNamesList]
  | _, _, _, _, _, .cons _ _ head tail merged, entry, member => by
      simp only [Pattern.freeFvarNamesList, List.append_assoc, List.mem_append]
      rcases List.mem_append.mp (merge_members merged member) with inHead | inTail
      · exact .inl (matchRel_names head entry inHead)
      · exact .inr (List.mem_append.mp (matchBagRel_names tail entry inTail))
end

/-- **Sorted bindings bind every metavariable they sort**: an unbound metavariable is no object term at the empty
free context. -/
theorem bound_of_sortedBindings {language : LanguageDef} {bound : List TypeExpr} {scope : BinderScope}
    {typeContext : List (String × TypeExpr)} {bindings : Bindings}
    (sorted : SortedBindings language FreeTypeContext.empty bound scope typeContext bindings) :
    ∀ entry ∈ typeContext, ∃ value, (entry.1, value) ∈ bindings := by
  rintro ⟨name, type⟩ member
  have object := sorted name type member
  cases found : bindings.find? (·.1 == name) with
  | none =>
      rw [applyBindings_fvar_of_find_none found] at object
      cases object.1 with
      | fvar lookup => cases lookup
  | some pair =>
      obtain ⟨key, value⟩ := pair
      have keyIs : key = name := by simpa using List.find?_some found
      subst keyIs
      exact ⟨value, List.mem_of_find?_eq_some found⟩

/-- **The metavariables a match sorts are metavariables of the matched side.** -/
theorem mem_freeFvarNames_of_sorted {language : LanguageDef} {bound : List TypeExpr} {scope : BinderScope}
    {typeContext : List (String × TypeExpr)} {pattern source : Pattern} {bindings : Bindings}
    (matched : bindings ∈ matchPattern pattern source)
    (sorted : SortedBindings language FreeTypeContext.empty bound scope typeContext bindings) :
    ∀ entry ∈ typeContext, entry.1 ∈ pattern.freeFvarNames := by
  intro entry member
  obtain ⟨value, bound⟩ := bound_of_sortedBindings sorted entry member
  exact matchRel_names (matchPattern_iff_matchRel.mp matched) (entry.1, value) bound

/-! ## The occurrences of a typed schema -/

mutual
/-- **Every occurrence of a schema typed in a metavariable context is answered there**, under binders as many as
its depth. -/
theorem ScopedHasType.occurrence_answered {language : LanguageDef} {metaContext : MetaContext}
    (capture : String → Nat) (site : RulePatternSite) :
    ∀ {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
      ScopedHasType language metaContext bound pattern type → ∀ (path : List Nat),
        ∀ entry ∈ spineOccurrences capture site path bound.length pattern,
          ∃ binders sort, binders.length = entry.depth ∧ metaContext binders entry.occurrence.name = some sort
  | _, _, _, .bvar _, _, _, inside => by simp [spineOccurrences] at inside
  | bound, _, type, .fvar lookup, _, entry, inside => by
      simp only [spineOccurrences, List.mem_singleton] at inside
      subst inside
      exact ⟨bound, type, rfl, lookup⟩
  | _, _, _, .constructor _ _ arguments, path, entry, inside =>
      ScopedArgumentsHaveTypes.occurrence_answered capture site arguments path 0 entry
        (by simpa only [spineOccurrences] using inside)
  | _, _, _, .lambda body, path, entry, inside =>
      ScopedHasType.occurrence_answered capture site body (path ++ [0]) entry
        (by simpa only [spineOccurrences, List.length_cons] using inside)
  | _, _, _, @ScopedHasType.multiLambda _ _ _ arity _ _ _ _ body, path, entry, inside =>
      ScopedHasType.occurrence_answered capture site body (path ++ [0]) entry
        (by simpa only [spineOccurrences, List.length_append, List.length_replicate, Nat.add_comm] using inside)
  | _, _, _, .subst body replacement, path, entry, inside => by
      simp only [spineOccurrences, List.mem_append] at inside
      rcases inside with inBody | inReplacement
      · exact ScopedHasType.occurrence_answered capture site body (path ++ [0]) entry
          (by simpa only [List.length_cons] using inBody)
      · exact ScopedHasType.occurrence_answered capture site replacement (path ++ [1]) entry inReplacement
  | bound, _, _, @ScopedHasType.collection _ _ _ _ _ rest _ elements restTyped, path, entry, inside => by
      simp only [spineOccurrences, List.mem_append, List.mem_map, Option.mem_toList] at inside
      rcases inside with inElements | ⟨name, named, rfl⟩
      · exact ScopedElementsHaveType.occurrence_answered capture site elements path 0 entry inElements
      · subst named
        exact ⟨bound, _, rfl, restTyped⟩
  | bound, _, _, @ScopedHasType.collectionConstructor _ _ _ _ _ _ _ rest _ _ _ elements restTyped, path, entry,
      inside => by
      simp only [spineOccurrences, List.mem_append, List.mem_map, Option.mem_toList] at inside
      rcases inside with inElements | ⟨name, named, rfl⟩
      · exact ScopedElementsHaveType.occurrence_answered capture site elements path 0 entry inElements
      · subst named
        exact ⟨bound, _, rfl, restTyped⟩

/-- The ordered companion. -/
theorem ScopedArgumentsHaveTypes.occurrence_answered {language : LanguageDef} {metaContext : MetaContext}
    (capture : String → Nat) (site : RulePatternSite) :
    ∀ {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam},
      ScopedArgumentsHaveTypes language metaContext bound arguments parameters → ∀ (path : List Nat) (start : Nat),
        ∀ entry ∈ spineOccurrencesList capture site path bound.length start arguments,
          ∃ binders sort, binders.length = entry.depth ∧ metaContext binders entry.occurrence.name = some sort
  | _, _, _, .nil, _, _, _, inside => by simp [spineOccurrencesList] at inside
  | _, _, _, .cons _ _ argument arguments, path, start, entry, inside => by
      simp only [spineOccurrencesList, List.mem_append] at inside
      rcases inside with here | later
      · exact ScopedHasType.occurrence_answered capture site argument (path ++ [start]) entry here
      · exact ScopedArgumentsHaveTypes.occurrence_answered capture site arguments path (start + 1) entry later

/-- The collection companion. -/
theorem ScopedElementsHaveType.occurrence_answered {language : LanguageDef} {metaContext : MetaContext}
    (capture : String → Nat) (site : RulePatternSite) :
    ∀ {bound : List TypeExpr} {elements : List Pattern} {elementType : TypeExpr},
      ScopedElementsHaveType language metaContext bound elements elementType → ∀ (path : List Nat) (start : Nat),
        ∀ entry ∈ spineOccurrencesList capture site path bound.length start elements,
          ∃ binders sort, binders.length = entry.depth ∧ metaContext binders entry.occurrence.name = some sort
  | _, _, _, .nil _ _, _, _, _, inside => by simp [spineOccurrencesList] at inside
  | _, _, _, .cons element elements, path, start, entry, inside => by
      simp only [spineOccurrencesList, List.mem_append] at inside
      rcases inside with here | later
      · exact ScopedHasType.occurrence_answered capture site element (path ++ [start]) entry here
      · exact ScopedElementsHaveType.occurrence_answered capture site elements path (start + 1) entry later
end

/-! ## Produced sides under weakening and under the capture declaration

A produced side typed under weakening (`weakeningContext`) uses each metavariable under binders whose outermost ones
have the sorts of its dependencies. A declaration that gives every occurrence its capture spine supplies exactly
those binders, so the two typings of a produced side free of explicit substitutions coincide. -/

/-- A metavariable of the instances is declared by the rule. -/
theorem declared_of_instanceContext {rule : RewriteRule} {name : String} {sort : TypeExpr}
    (lookup : FreeTypeContext.ofList (instanceContext rule) name = some sort) :
    name ∈ rule.typeContext.map Prod.fst :=
  List.mem_map_of_mem (f := Prod.fst) (mem_of_ofList_eq_some (instanceContext_sound lookup))

/-- The weakening context answers a declared metavariable under binders whose outermost ones are its scope. -/
theorem weakeningContext_of_suffix {scope : BinderScope} {typeContext : List (String × TypeExpr)}
    {bound : List TypeExpr} {name : String} {sort : TypeExpr} (suffix : scope name <:+ bound)
    (lookup : FreeTypeContext.ofList typeContext name = some sort) :
    weakeningContext scope typeContext bound name = some sort := by
  simp [weakeningContext, List.isSuffixOf_iff_suffix.mpr suffix, lookup]

section Weakening

variable {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec} {sorts : BinderScope}

/-- A collection rest typed under weakening is typed against a declaration of capture spines. -/
theorem declaredRest_of_weakening
    (dependencies : ∀ name ∈ rule.typeContext.map Prod.fst, dependencies? spec name = some (sorts name))
    {path : List Nat} {bound : List TypeExpr} {kind : CollType} {elementType : TypeExpr} :
    ∀ {rest : Option String},
      ScopedRestHasType (weakeningContext sorts (instanceContext rule)) bound kind elementType rest →
      (∀ name, rest = some name → name ∈ rule.typeContext.map Prod.fst →
        arguments? rule spec name .right path = some (captureSpine (sorts name).length bound.length)) →
      DeclaredRestHasType rule spec path bound kind elementType rest
  | none, _, _ => .none
  | some name, typed, spines => by
      have lookup : weakeningContext sorts (instanceContext rule) bound name = some (.collection kind elementType) :=
        typed
      obtain ⟨suffix, declaredSort⟩ := weakeningContext_eq_some lookup
      have isDeclared := declared_of_instanceContext declaredSort
      exact .some declaredSort (dependencies _ isDeclared) (spines name rfl isDeclared)
        (argumentsTyped_captureSpine suffix)

/-- A collection rest typed against a declaration of capture spines is typed under weakening. -/
theorem weakeningRest_of_declared
    (dependencies : ∀ name ∈ rule.typeContext.map Prod.fst, dependencies? spec name = some (sorts name))
    {path : List Nat} {bound : List TypeExpr} {kind : CollType} {elementType : TypeExpr} :
    ∀ {rest : Option String}, DeclaredRestHasType rule spec path bound kind elementType rest →
      (∀ name, rest = some name → name ∈ rule.typeContext.map Prod.fst →
        arguments? rule spec name .right path = some (captureSpine (sorts name).length bound.length)) →
      ScopedRestHasType (weakeningContext sorts (instanceContext rule)) bound kind elementType rest
  | none, _, _ => trivial
  | some name, @DeclaredRestHasType.some _ _ _ _ _ _ _ deps args declaredSort found «given» typed, spines => by
      have isDeclared := declared_of_instanceContext declaredSort
      rw [dependencies _ isDeclared] at found
      cases found
      rw [spines name rfl isDeclared] at «given»
      cases «given»
      exact weakeningContext_of_suffix (suffix_of_argumentsTyped_captureSpine typed) declaredSort

mutual
/-- **A produced side typed under weakening is typed against a declaration of capture spines**: one that gives each
metavariable the sorts of its scope as dependencies and each occurrence its capture spine. -/
theorem declaredHasType_of_weakening
    (dependencies : ∀ name ∈ rule.typeContext.map Prod.fst, dependencies? spec name = some (sorts name)) :
    ∀ {path : List Nat} {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
      ScopedHasType language (weakeningContext sorts (instanceContext rule)) bound pattern type →
      noExplicitSubst pattern = true →
      (∀ entry ∈ spineOccurrences (fun name => (sorts name).length) .right path bound.length pattern,
        entry.occurrence.name ∈ rule.typeContext.map Prod.fst →
          arguments? rule spec entry.occurrence.name .right entry.occurrence.path =
            some (captureSpine (sorts entry.occurrence.name).length entry.depth)) →
      DeclaredHasType language rule spec path bound pattern type
  | _, _, _, _, .bvar lookup, _, _ => .bvar lookup
  | _, _, _, _, .fvar lookup, _, spines => by
      obtain ⟨suffix, declaredSort⟩ := weakeningContext_eq_some lookup
      have isDeclared := declared_of_instanceContext declaredSort
      exact .fvar declaredSort (dependencies _ isDeclared) (spines _ (List.mem_singleton_self _) isDeclared)
        (argumentsTyped_captureSpine suffix)
  | _, _, _, _, .constructor member notBare arguments, plain, spines =>
      .constructor member notBare (declaredArguments_of_weakening dependencies arguments
        (by simpa only [noExplicitSubst] using plain) (by simpa only [spineOccurrences] using spines))
  | _, _, _, _, .lambda body, plain, spines =>
      .lambda (declaredHasType_of_weakening dependencies body (by simpa only [noExplicitSubst] using plain)
        (by simpa only [spineOccurrences, List.length_cons] using spines))
  | _, _, _, _, @ScopedHasType.multiLambda _ _ _ arity _ _ _ _ body, plain, spines =>
      .multiLambda (declaredHasType_of_weakening dependencies body (by simpa only [noExplicitSubst] using plain)
        (by simpa only [spineOccurrences, List.length_append, List.length_replicate, Nat.add_comm] using spines))
  | _, _, _, _, .subst _ _, plain, _ => by simp [noExplicitSubst] at plain
  | path, bound, _, _, @ScopedHasType.collection _ _ _ kind elements _ _ elementsTyped restTyped, plain,
      spines => by
      simp only [spineOccurrences, List.mem_append] at spines
      refine .collection (declaredElements_of_weakening dependencies elementsTyped
        (by simpa only [noExplicitSubst] using plain) fun entry inside => spines entry (.inl inside)) ?_
      refine declaredRest_of_weakening dependencies restTyped fun name named isDeclared => ?_
      subst named
      exact spines ⟨⟨name, .right, path ++ [elements.length], captureSpine (sorts name).length bound.length⟩,
        bound.length, some kind⟩ (.inr (by simp)) isDeclared
  | path, bound, _, _, @ScopedHasType.collectionConstructor _ _ _ _ _ kind elements _ _ member shape elementsTyped
      restTyped, plain, spines => by
      simp only [spineOccurrences, List.mem_append] at spines
      refine .collectionConstructor member shape (declaredElements_of_weakening dependencies elementsTyped
        (by simpa only [noExplicitSubst] using plain) fun entry inside => spines entry (.inl inside)) ?_
      refine declaredRest_of_weakening dependencies restTyped fun name named isDeclared => ?_
      subst named
      exact spines ⟨⟨name, .right, path ++ [elements.length], captureSpine (sorts name).length bound.length⟩,
        bound.length, some kind⟩ (.inr (by simp)) isDeclared

/-- The ordered companion. -/
theorem declaredArguments_of_weakening
    (dependencies : ∀ name ∈ rule.typeContext.map Prod.fst, dependencies? spec name = some (sorts name)) :
    ∀ {path : List Nat} {bound : List TypeExpr} {index : Nat} {arguments : List Pattern}
      {parameters : List TermParam},
      ScopedArgumentsHaveTypes language (weakeningContext sorts (instanceContext rule)) bound arguments parameters →
      allNoExplicitSubst arguments = true →
      (∀ entry ∈ spineOccurrencesList (fun name => (sorts name).length) .right path bound.length index arguments,
        entry.occurrence.name ∈ rule.typeContext.map Prod.fst →
          arguments? rule spec entry.occurrence.name .right entry.occurrence.path =
            some (captureSpine (sorts entry.occurrence.name).length entry.depth)) →
      DeclaredArgumentsHaveTypes language rule spec path bound index arguments parameters
  | _, _, _, _, _, .nil, _, _ => .nil
  | _, _, _, _, _, .cons represented expected argument arguments, plain, spines => by
      simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
      simp only [spineOccurrencesList, List.mem_append] at spines
      exact .cons represented expected
        (declaredHasType_of_weakening dependencies argument plain.1 fun entry inside => spines entry (.inl inside))
        (declaredArguments_of_weakening dependencies arguments plain.2 fun entry inside => spines entry (.inr inside))

/-- The collection companion. -/
theorem declaredElements_of_weakening
    (dependencies : ∀ name ∈ rule.typeContext.map Prod.fst, dependencies? spec name = some (sorts name)) :
    ∀ {path : List Nat} {bound : List TypeExpr} {index : Nat} {elements : List Pattern} {elementType : TypeExpr},
      ScopedElementsHaveType language (weakeningContext sorts (instanceContext rule)) bound elements elementType →
      allNoExplicitSubst elements = true →
      (∀ entry ∈ spineOccurrencesList (fun name => (sorts name).length) .right path bound.length index elements,
        entry.occurrence.name ∈ rule.typeContext.map Prod.fst →
          arguments? rule spec entry.occurrence.name .right entry.occurrence.path =
            some (captureSpine (sorts entry.occurrence.name).length entry.depth)) →
      DeclaredElementsHaveType language rule spec path bound index elements elementType
  | _, _, _, _, _, .nil _ _, _, _ => .nil
  | _, _, _, _, _, .cons element elements, plain, spines => by
      simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
      simp only [spineOccurrencesList, List.mem_append] at spines
      exact .cons
        (declaredHasType_of_weakening dependencies element plain.1 fun entry inside => spines entry (.inl inside))
        (declaredElements_of_weakening dependencies elements plain.2 fun entry inside => spines entry (.inr inside))
end

mutual
/-- **A produced side typed against a declaration of capture spines is typed under weakening**: each occurrence's
capture spine supplies its dependencies only from binders whose outermost ones are its sorts. -/
theorem weakening_of_declaredHasType
    (dependencies : ∀ name ∈ rule.typeContext.map Prod.fst, dependencies? spec name = some (sorts name)) :
    ∀ {path : List Nat} {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr},
      DeclaredHasType language rule spec path bound pattern type →
      (∀ entry ∈ spineOccurrences (fun name => (sorts name).length) .right path bound.length pattern,
        entry.occurrence.name ∈ rule.typeContext.map Prod.fst →
          arguments? rule spec entry.occurrence.name .right entry.occurrence.path =
            some (captureSpine (sorts entry.occurrence.name).length entry.depth)) →
      ScopedHasType language (weakeningContext sorts (instanceContext rule)) bound pattern type
  | _, _, _, _, .bvar lookup, _ => .bvar lookup
  | path, bound, _, _, @DeclaredHasType.fvar _ _ _ _ _ name _ deps args declaredSort found «given» typed, spines => by
      have isDeclared := declared_of_instanceContext declaredSort
      rw [dependencies _ isDeclared] at found
      cases found
      rw [show arguments? rule spec name .right path = some (captureSpine (sorts name).length bound.length) from
        spines _ (List.mem_singleton_self _) isDeclared] at «given»
      cases «given»
      exact .fvar (weakeningContext_of_suffix (suffix_of_argumentsTyped_captureSpine typed) declaredSort)
  | _, _, _, _, .constructor member notBare arguments, spines =>
      .constructor member notBare (weakeningArguments_of_declared dependencies arguments
        (by simpa only [spineOccurrences] using spines))
  | _, _, _, _, .lambda body, spines =>
      .lambda (weakening_of_declaredHasType dependencies body
        (by simpa only [spineOccurrences, List.length_cons] using spines))
  | _, _, _, _, @DeclaredHasType.multiLambda _ _ _ _ _ arity _ _ _ _ body, spines =>
      .multiLambda (weakening_of_declaredHasType dependencies body
        (by simpa only [spineOccurrences, List.length_append, List.length_replicate, Nat.add_comm] using spines))
  | path, bound, _, _, @DeclaredHasType.collection _ _ _ _ _ kind elements _ _ elementsTyped restTyped, spines => by
      simp only [spineOccurrences, List.mem_append] at spines
      refine .collection (weakeningElements_of_declared dependencies elementsTyped
        fun entry inside => spines entry (.inl inside)) ?_
      refine weakeningRest_of_declared dependencies restTyped fun name named isDeclared => ?_
      subst named
      exact spines ⟨⟨name, .right, path ++ [elements.length], captureSpine (sorts name).length bound.length⟩,
        bound.length, some kind⟩ (.inr (by simp)) isDeclared
  | path, bound, _, _, @DeclaredHasType.collectionConstructor _ _ _ _ _ _ _ kind elements _ _ member shape
      elementsTyped restTyped, spines => by
      simp only [spineOccurrences, List.mem_append] at spines
      refine .collectionConstructor member shape (weakeningElements_of_declared dependencies elementsTyped
        fun entry inside => spines entry (.inl inside)) ?_
      refine weakeningRest_of_declared dependencies restTyped fun name named isDeclared => ?_
      subst named
      exact spines ⟨⟨name, .right, path ++ [elements.length], captureSpine (sorts name).length bound.length⟩,
        bound.length, some kind⟩ (.inr (by simp)) isDeclared

/-- The ordered companion. -/
theorem weakeningArguments_of_declared
    (dependencies : ∀ name ∈ rule.typeContext.map Prod.fst, dependencies? spec name = some (sorts name)) :
    ∀ {path : List Nat} {bound : List TypeExpr} {index : Nat} {arguments : List Pattern}
      {parameters : List TermParam},
      DeclaredArgumentsHaveTypes language rule spec path bound index arguments parameters →
      (∀ entry ∈ spineOccurrencesList (fun name => (sorts name).length) .right path bound.length index arguments,
        entry.occurrence.name ∈ rule.typeContext.map Prod.fst →
          arguments? rule spec entry.occurrence.name .right entry.occurrence.path =
            some (captureSpine (sorts entry.occurrence.name).length entry.depth)) →
      ScopedArgumentsHaveTypes language (weakeningContext sorts (instanceContext rule)) bound arguments parameters
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons represented expected argument arguments, spines => by
      simp only [spineOccurrencesList, List.mem_append] at spines
      exact .cons represented expected
        (weakening_of_declaredHasType dependencies argument fun entry inside => spines entry (.inl inside))
        (weakeningArguments_of_declared dependencies arguments fun entry inside => spines entry (.inr inside))

/-- The collection companion. -/
theorem weakeningElements_of_declared
    (dependencies : ∀ name ∈ rule.typeContext.map Prod.fst, dependencies? spec name = some (sorts name)) :
    ∀ {path : List Nat} {bound : List TypeExpr} {index : Nat} {elements : List Pattern} {elementType : TypeExpr},
      DeclaredElementsHaveType language rule spec path bound index elements elementType →
      (∀ entry ∈ spineOccurrencesList (fun name => (sorts name).length) .right path bound.length index elements,
        entry.occurrence.name ∈ rule.typeContext.map Prod.fst →
          arguments? rule spec entry.occurrence.name .right entry.occurrence.path =
            some (captureSpine (sorts entry.occurrence.name).length entry.depth)) →
      ScopedElementsHaveType language (weakeningContext sorts (instanceContext rule)) bound elements elementType
  | _, _, _, _, _, .nil, _ => .nil _ _
  | _, _, _, _, _, .cons element elements, spines => by
      simp only [spineOccurrencesList, List.mem_append] at spines
      exact .cons (weakening_of_declaredHasType dependencies element fun entry inside => spines entry (.inl inside))
        (weakeningElements_of_declared dependencies elements fun entry inside => spines entry (.inr inside))
end

end Weakening

/-! ## Declarations that read as the capture declaration -/

/-- **A declaration's arguments read its occurrence rows up to order**: declarations with the same dependencies and
permuted occurrence rows give every occurrence the same arguments. -/
theorem arguments?_perm {rule : RewriteRule} {first second : RuleBindingSpec}
    (sameDependencies : first.dependencies = second.dependencies)
    (permuted : first.occurrences.Perm second.occurrences) :
    arguments? rule first = arguments? rule second := by
  funext name site path
  have sameLookup : dependencies? first name = dependencies? second name := by
    simp only [dependencies?, sameDependencies]
  have filtered := permuted.filter (fun row => row.name == name && row.site == site && row.path == path)
  rw [arguments?, arguments?, sameLookup]
  rcases firstRows : first.occurrences.filter (fun row => row.name == name && row.site == site && row.path == path)
    with _ | ⟨row, _ | ⟨row', rows⟩⟩
  · rw [firstRows, List.nil_perm] at filtered
    rw [firstRows, filtered]
  · rw [firstRows, List.singleton_perm] at filtered
    rw [firstRows, ← filtered]
  · rw [firstRows] at filtered
    obtain ⟨other, other', others, secondRows⟩ :
        ∃ other other' others, second.occurrences.filter
          (fun row => row.name == name && row.site == site && row.path == path) = other :: other' :: others := by
      have lengths := filtered.length_eq
      generalize second.occurrences.filter (fun row => row.name == name && row.site == site && row.path == path) =
        secondList at lengths
      match secondList, lengths with
      | other :: other' :: others, _ => exact ⟨other, other', others, rfl⟩
    rw [firstRows, secondRows]

mutual
/-- Exchanging the site of every occurrence of a side reads the side's occurrences at the exchanged site. -/
theorem spineOccurrences_exchange (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern),
      (spineOccurrences capture site path depth pattern).map (exchangeOccurrence ∘ SpineOccurrence.occurrence) =
        (spineOccurrences capture (exchangeSite site) path depth pattern).map SpineOccurrence.occurrence
  | _, _, .bvar _ => rfl
  | _, _, .fvar _ => rfl
  | path, depth, .apply _ arguments => by
      simpa only [spineOccurrences] using spineOccurrencesList_exchange capture site path depth 0 arguments
  | path, depth, .lambda _ body => by
      simpa only [spineOccurrences] using spineOccurrences_exchange capture site (path ++ [0]) (depth + 1) body
  | path, depth, .multiLambda arity _ body => by
      simpa only [spineOccurrences] using spineOccurrences_exchange capture site (path ++ [0]) (depth + arity) body
  | path, depth, .subst body replacement => by
      simp only [spineOccurrences, List.map_append, spineOccurrences_exchange capture site (path ++ [0]) (depth + 1)
        body, spineOccurrences_exchange capture site (path ++ [1]) depth replacement]
  | path, depth, .collection kind elements rest => by
      simp only [spineOccurrences, List.map_append, spineOccurrencesList_exchange capture site path depth 0 elements,
        List.map_map]
      rfl

/-- The ordered companion. -/
theorem spineOccurrencesList_exchange (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth start : Nat) (patterns : List Pattern),
      (spineOccurrencesList capture site path depth start patterns).map
          (exchangeOccurrence ∘ SpineOccurrence.occurrence) =
        (spineOccurrencesList capture (exchangeSite site) path depth start patterns).map SpineOccurrence.occurrence
  | _, _, _, [] => rfl
  | path, depth, start, pattern :: patterns => by
      simp only [spineOccurrencesList, List.map_append, spineOccurrences_exchange capture site (path ++ [start]) depth
        pattern, spineOccurrencesList_exchange capture site path depth (start + 1) patterns]
end

/-- **The capture declaration of an equation, exchanged, is the capture declaration of its reverse orientation**,
up to the order of its occurrence rows. -/
theorem exchangeBindings_captureBindingSpec_perm (equation : Equation) (sorts : BinderScope) :
    (exchangeBindings (captureBindingSpec (orientedRule equation .forward) sorts)).occurrences.Perm
      (captureBindingSpec (orientedRule equation .reverse) sorts).occurrences := by
  simp only [exchangeBindings, captureBindingSpec, List.map_append, List.map_map, orientedRule]
  rw [spineOccurrences_exchange, spineOccurrences_exchange]
  exact List.perm_append_comm

/-! ## Typings under the capture convention and against the capture declaration -/

/-- A metavariable of the instances of a rule is one of its declared metavariables. -/
theorem mem_typeContext_of_instanceContext {rule : RewriteRule} {entry : String × TypeExpr}
    (member : entry ∈ instanceContext rule) : entry ∈ rule.typeContext := by
  unfold instanceContext premiseContext at member
  exact List.mem_of_mem_filter (List.mem_of_mem_filter member)

/-- The metavariables of the instances of a premise-free rule are its declared ones. -/
theorem instanceContext_of_premiseFree {rule : RewriteRule} (premiseFree : rule.premises = []) :
    instanceContext rule = rule.typeContext := by
  unfold instanceContext premiseContext bodyLocalNames
  rw [premiseFree]
  simp

/-- **A rule typed by the capture convention is typed against every declaration that reads as its capture
declaration**: one with the capture declaration's dependencies and occurrence arguments. Its metavariables are
declared once, every metavariable of its instances occurs on its matched side, and its produced side holds no explicit
substitution. -/
theorem declaredTyping_of_ruleTyping {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec}
    {scope : BinderScope} {type : TypeExpr} (typed : RuleTyping language rule scope type)
    (distinct : (rule.typeContext.map Prod.fst).Nodup)
    (bound : ∀ entry ∈ instanceContext rule, entry.1 ∈ rule.left.freeFvarNames)
    (substitutionFree : noExplicitSubst rule.right = true)
    (sameDependencies : dependencies? spec = dependencies? (captureBindingSpec rule scope))
    (sameArguments : arguments? rule spec = arguments? rule (captureBindingSpec rule scope)) :
    DeclaredTyping language rule spec scope type := by
  have dependencies : ∀ name ∈ rule.typeContext.map Prod.fst, dependencies? spec name = some (scope name) :=
    fun name declared => by
      rw [sameDependencies]
      exact dependencies?_captureBindingSpec distinct declared
  refine ⟨typed.left, ?_, typed.canonical, fun entry member => firstOccurrence?_of_mem entry.1 rule.left
    (bound entry member), ?_, ?_⟩
  · exact declaredHasType_of_weakening dependencies (typed.right.mono weakeningContext_of_ruleUseContext)
      substitutionFree fun entry inside declared => by
        rw [sameArguments]
        exact arguments?_captureBindingSpec distinct (.inr ⟨rfl, rfl⟩) inside declared
  · intro name path found
    obtain ⟨entry, inside, named, address, captured⟩ :=
      firstOccurrence?_entry (fun name => (scope name).length) .left name [] 0 rule.left found
    obtain ⟨binders, sort, length, lookup⟩ :=
      ScopedHasType.occurrence_answered (fun name => (scope name).length) .left typed.left [] entry inside
    obtain ⟨sameScope, declaredSort⟩ := captureContext_eq_some lookup
    rw [named] at sameScope declaredSort
    have depth : entry.depth = (scope name).length := by rw [← length, sameScope]
    have isDeclared := declared_of_instanceContext declaredSort
    have arguments :=
      arguments?_captureBindingSpec distinct (.inl ⟨rfl, rfl⟩) inside (by rw [named]; exact isDeclared)
    rw [named, address, List.nil_append, depth, captureSpine_self] at arguments
    refine ⟨by rw [captured, depth], scope name, List.range (scope name).length, dependencies name isDeclared,
      by rw [sameArguments]; exact arguments, List.Perm.refl _, ?_⟩
    have spineTyped := argumentsTyped_captureSpine (List.suffix_refl (scope name))
    rwa [captureSpine_self] at spineTyped
  · -- Every occurrence of the matched side sits under its scope and receives its capture spine there.
    intro name path found
    obtain ⟨entry, inside, named, address, -⟩ :=
      exists_spineOccurrence_of_occurrenceAt? (fun name => (scope name).length) .left [] 0 rule.left found
    obtain ⟨binders, sort, length, lookup⟩ :=
      ScopedHasType.occurrence_answered (fun name => (scope name).length) .left typed.left [] entry inside
    obtain ⟨sameScope, declaredSort⟩ := captureContext_eq_some lookup
    rw [named] at sameScope declaredSort
    have depth : entry.depth = (scope name).length := by rw [← length, sameScope]
    have isDeclared := declared_of_instanceContext declaredSort
    have arguments :=
      arguments?_captureBindingSpec distinct (.inl ⟨rfl, rfl⟩) inside (by rw [named]; exact isDeclared)
    rw [named, address, List.nil_append, depth, captureSpine_self] at arguments
    have spineTyped := argumentsTyped_captureSpine (List.suffix_refl (scope name))
    rw [captureSpine_self] at spineTyped
    exact ⟨scope name, (List.range (scope name).length).map Pattern.bvar, dependencies name isDeclared,
      by rw [sameArguments]; exact arguments, spineTyped⟩

/-- **A typing against a declaration that reads as a capture declaration fixes the scope**: every metavariable of
the instances is captured on the matched side under binders of the sorts the declaration gives it, so its scope is
those sorts. -/
theorem scope_of_declaredTyping {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec}
    {scope sorts : BinderScope} {type : TypeExpr} (typed : DeclaredTyping language rule spec scope type)
    (distinct : (rule.typeContext.map Prod.fst).Nodup)
    (sameDependencies : dependencies? spec = dependencies? (captureBindingSpec rule sorts))
    (sameArguments : arguments? rule spec = arguments? rule (captureBindingSpec rule sorts)) :
    ∀ entry ∈ instanceContext rule, scope entry.1 = sorts entry.1 ∧
      captureDepth entry.1 0 rule.left = some (sorts entry.1).length := by
  rintro ⟨name, sort⟩ member
  obtain ⟨path, found⟩ := typed.bound (name, sort) member
  have bindingTyped := typed.binding name path found
  obtain ⟨dependencies, binding, dependenciesFound, argumentsFound, permutation, argumentsTyped⟩ :=
    bindingTyped.spine
  have isDeclared : name ∈ rule.typeContext.map Prod.fst :=
    List.mem_map_of_mem (f := Prod.fst) (mem_typeContext_of_instanceContext member)
  rw [sameDependencies, dependencies?_captureBindingSpec distinct isDeclared] at dependenciesFound
  cases dependenciesFound
  obtain ⟨entry, inside, named, address, captured⟩ :=
    firstOccurrence?_entry (fun name => (sorts name).length) .left name [] 0 rule.left found
  have depth : entry.depth = (scope name).length := by
    have capturedAtScope := bindingTyped.captured
    rw [captured] at capturedAtScope
    exact Option.some.inj capturedAtScope
  have arguments :=
    arguments?_captureBindingSpec distinct (.inl ⟨rfl, rfl⟩) inside (by rw [named]; exact isDeclared)
  rw [named, address, List.nil_append, depth] at arguments
  rw [sameArguments, arguments, Option.some.injEq] at argumentsFound
  have lengths : (sorts name).length = (scope name).length := by
    have spineLength := congrArg List.length argumentsFound
    simp only [captureSpine_length, List.length_map] at spineLength
    rw [spineLength]
    simpa using permutation.length_eq
  rw [← argumentsFound] at argumentsTyped
  have same : sorts name = scope name := (suffix_of_argumentsTyped_captureSpine argumentsTyped).eq_of_length lengths
  exact ⟨same.symm, by rw [bindingTyped.captured, lengths]⟩

/-- **A rule typed against a declaration that reads as its capture declaration is typed by the capture
convention**, at the same scope. -/
theorem ruleTyping_of_declaredTyping {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec}
    {scope sorts : BinderScope} {type : TypeExpr} (typed : DeclaredTyping language rule spec scope type)
    (distinct : (rule.typeContext.map Prod.fst).Nodup)
    (sameDependencies : dependencies? spec = dependencies? (captureBindingSpec rule sorts))
    (sameArguments : arguments? rule spec = arguments? rule (captureBindingSpec rule sorts)) :
    RuleTyping language rule scope type := by
  have scopes := scope_of_declaredTyping typed distinct sameDependencies sameArguments
  have dependencies : ∀ name ∈ rule.typeContext.map Prod.fst, dependencies? spec name = some (sorts name) :=
    fun name declared => by
      rw [sameDependencies]
      exact dependencies?_captureBindingSpec distinct declared
  refine ⟨typed.left, ?_, typed.canonical⟩
  refine (weakening_of_declaredHasType dependencies typed.right fun entry inside declared => ?_).mono ?_
  · rw [sameArguments]
    exact arguments?_captureBindingSpec distinct (.inr ⟨rfl, rfl⟩) inside declared
  · intro binders name sort lookup
    obtain ⟨suffix, declaredSort⟩ := weakeningContext_eq_some lookup
    obtain ⟨sameScope, captured⟩ := scopes (name, sort) (mem_of_ofList_eq_some declaredSort)
    have use : scopedUse rule.left scope name binders = true := by
      simp [scopedUse, captured, sameScope, List.isSuffixOf_iff_suffix.mpr suffix]
    simp [ruleUseContext, use, declaredSort]

/-- **Under a declaration that reads as its capture declaration, a premise-free rule's reduct is the capture
convention's**, when its produced side is typed under weakening at the declaration's sorts and every metavariable of
its instances is captured on its matched side under as many binders as its sorts. -/
theorem ruleReduct?_of_capture {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec}
    {sorts : BinderScope} {type : TypeExpr} (declared : rule.bindings = some spec) (premiseFree : rule.premises = [])
    (distinct : (rule.typeContext.map Prod.fst).Nodup)
    (sameArguments : arguments? rule spec = arguments? rule (captureBindingSpec rule sorts))
    (typedRight : ScopedHasType language (weakeningContext sorts (instanceContext rule)) [] rule.right type)
    (captured : ∀ entry ∈ instanceContext rule, captureDepth entry.1 0 rule.left = some (sorts entry.1).length)
    (bindings : Bindings) :
    ruleReduct? rule bindings = some (applyRuleBindings rule bindings) := by
  have sites : CaptureAlike (captureSites rule) rule.left := by
    simpa only [captureSites, premiseFree] using captureSitesOf_nil_alike rule.left
  have bindingSame : bindingArguments? rule spec = bindingArguments? rule (captureBindingSpec rule sorts) := by
    funext capture name
    simp only [bindingArguments?, sameArguments]
  have facts : ∀ entry ∈ spineOccurrences (fun name => (sorts name).length) .right [] 0 rule.right,
      arguments? rule spec entry.occurrence.name .right entry.occurrence.path =
          some (captureSpine (sorts entry.occurrence.name).length entry.depth) ∧
        bindingArguments? rule spec (sorts entry.occurrence.name).length entry.occurrence.name =
          some (captureSpine (sorts entry.occurrence.name).length (sorts entry.occurrence.name).length) ∧
        captureDepth entry.occurrence.name 0 (captureSites rule) = some (sorts entry.occurrence.name).length ∧
        (sorts entry.occurrence.name).length ≤ entry.depth := by
    intro entry inside
    obtain ⟨binders, sort, length, lookup⟩ :=
      ScopedHasType.occurrence_answered (fun name => (sorts name).length) .right typedRight [] entry inside
    obtain ⟨suffix, declaredSort⟩ := weakeningContext_eq_some lookup
    have isDeclared := declared_of_instanceContext declaredSort
    have capturedHere := captured _ (mem_of_ofList_eq_some declaredSort)
    refine ⟨?_, ?_, (sites _).trans capturedHere, ?_⟩
    · rw [sameArguments]
      exact arguments?_captureBindingSpec distinct (.inr ⟨rfl, rfl⟩) inside isDeclared
    · rw [bindingSame]
      exact bindingArguments?_captureBindingSpec distinct isDeclared fun _ _ => capturedHere
    · rw [← length]
      exact suffix.length_le
  have captures : ∀ entry ∈ spineOccurrences (fun name => (sorts name).length) .right [] 0 rule.right,
      captureOf rule entry.occurrence.name = (sorts entry.occurrence.name).length := fun entry inside => by
    simp only [captureOf, (facts entry inside).2.2.1, Option.getD_some]
  have reads : readsByCapture rule = true := by
    unfold readsByCapture
    rw [declared, Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences_congr .right [] 0 rule.right captures]
    simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    intro entry inside
    obtain ⟨atUse, atBinding, capturedAt, fits⟩ := facts entry inside
    rw [captures entry inside]
    exact ⟨⟨⟨atUse, atBinding⟩, by simp [capturedAt]⟩, fits⟩
  rw [ruleReduct?_of_readsByCapture reads]
  exact congrArg some (applyBindingsScoped_congr sites bindings 0 rule.right)

/-! ## The typing agreement -/

/-- **A rule typed by the capture convention is typed against its capture declaration**, at the same scope, the
declaration giving each metavariable the sorts of its scope as dependencies. Its metavariables are declared once,
every metavariable of its instances occurs on its matched side, and its produced side holds no explicit
substitution. -/
theorem declaredTyping_captureBindingSpec {language : LanguageDef} {rule : RewriteRule} {scope : BinderScope}
    {type : TypeExpr} (typed : RuleTyping language rule scope type)
    (distinct : (rule.typeContext.map Prod.fst).Nodup)
    (bound : ∀ entry ∈ instanceContext rule, entry.1 ∈ rule.left.freeFvarNames)
    (substitutionFree : noExplicitSubst rule.right = true) :
    DeclaredTyping language { rule with bindings := some (captureBindingSpec rule scope) }
      (captureBindingSpec rule scope) scope type :=
  declaredTyping_of_ruleTyping (rule := { rule with bindings := some (captureBindingSpec rule scope) })
    ⟨typed.left, typed.right, typed.canonical⟩ distinct bound substitutionFree rfl rfl

/-- **A rule typed against its capture declaration is typed by the capture convention**, at the same scope, when its
metavariables are declared once. -/
theorem ruleTyping_of_declaredTyping_captureBindingSpec {language : LanguageDef} {rule : RewriteRule}
    {scope sorts : BinderScope} {type : TypeExpr}
    (typed : DeclaredTyping language { rule with bindings := some (captureBindingSpec rule sorts) }
      (captureBindingSpec rule sorts) scope type)
    (distinct : (rule.typeContext.map Prod.fst).Nodup) :
    RuleTyping language rule scope type :=
  let ruleTyped := ruleTyping_of_declaredTyping (rule := { rule with bindings := some (captureBindingSpec rule sorts) })
    (sorts := sorts) typed distinct rfl rfl
  ⟨ruleTyped.left, ruleTyped.right, ruleTyped.canonical⟩

/-- **A premise-free rule typed against a declaration that reads as its capture declaration declares each
metavariable once**: the declaration reads a metavariable's dependencies from a single row. -/
theorem distinct_of_declaredTyping {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec}
    {scope sorts : BinderScope} {type : TypeExpr} (premiseFree : rule.premises = [])
    (typed : DeclaredTyping language rule spec scope type)
    (sameDependencies : dependencies? spec = dependencies? (captureBindingSpec rule sorts)) :
    (rule.typeContext.map Prod.fst).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro name
  by_cases declared : name ∈ rule.typeContext.map Prod.fst
  · obtain ⟨⟨key, sort⟩, member, rfl⟩ := List.mem_map.mp declared
    have instanceMember : (key, sort) ∈ instanceContext rule := by
      rwa [instanceContext_of_premiseFree premiseFree]
    obtain ⟨path, found⟩ := typed.bound _ instanceMember
    obtain ⟨dependencies, -, dependenciesFound, -⟩ := (typed.binding _ path found).spine
    rw [sameDependencies] at dependenciesFound
    have single : ((captureBindingSpec rule sorts).dependencies.filter fun entry => entry.1 == key).length = 1 := by
      unfold dependencies? at dependenciesFound
      split at dependenciesFound
      · rename_i rows
        rw [rows]
        rfl
      · cases dependenciesFound
    have counted : (rule.typeContext.map Prod.fst).count key =
        ((captureBindingSpec rule sorts).dependencies.filter fun entry => entry.1 == key).length := by
      simp [captureBindingSpec, List.count_eq_length_filter, List.filter_map, Function.comp_def]
    show (rule.typeContext.map Prod.fst).count key ≤ 1
    omega
  · rw [List.count_eq_zero_of_not_mem declared]
    omega

/-! ## Instances of an equation under its capture declaration -/

/-- **An equation declaring its capture convention** at the binder sorts `sorts`: the declaration addresses the
equation's own sides, each metavariable depending on binders of the sorts `sorts` gives it and each occurrence on
either side receiving its capture spine. Its reverse orientation reads the declaration with the sides exchanged. -/
def captureDeclared (equation : Equation) (sorts : BinderScope) : Equation :=
  { equation with bindings := some (captureBindingSpec (orientedRule equation .forward) sorts) }

/-- **In its reverse orientation, the capture declaration of an equation gives every occurrence the arguments of the
orientation's own capture declaration.** -/
theorem arguments?_captureDeclared_reverse (equation : Equation) (sorts : BinderScope) :
    arguments? (orientedRule (captureDeclared equation sorts) .reverse)
        (exchangeBindings (captureBindingSpec (orientedRule equation .forward) sorts)) =
      arguments? (orientedRule (captureDeclared equation sorts) .reverse)
        (captureBindingSpec (orientedRule (captureDeclared equation sorts) .reverse) sorts) :=
  arguments?_perm rfl (exchangeBindings_captureBindingSpec_perm equation sorts)

/-- **An orientation typed by the capture convention, read under a declaration that reads as its capture
declaration**, is typed against the declaration and has the capture convention's reduct. -/
theorem declared_of_oriented {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec}
    {scope : BinderScope} {type : TypeExpr} (declared : rule.bindings = some spec) (premiseFree : rule.premises = [])
    (distinct : (rule.typeContext.map Prod.fst).Nodup) (substitutionFree : noExplicitSubst rule.right = true)
    (sameDependencies : dependencies? spec = dependencies? (captureBindingSpec rule scope))
    (sameArguments : arguments? rule spec = arguments? rule (captureBindingSpec rule scope))
    (typed : RuleTyping language rule scope type)
    (bound : ∀ entry ∈ instanceContext rule, entry.1 ∈ rule.left.freeFvarNames) (bindings : Bindings) :
    DeclaredTyping language rule spec scope type ∧
      ruleReduct? rule bindings = some (applyRuleBindings rule bindings) :=
  ⟨declaredTyping_of_ruleTyping typed distinct bound substitutionFree sameDependencies sameArguments,
    ruleReduct?_of_capture declared premiseFree distinct sameArguments
      (typed.right.mono weakeningContext_of_ruleUseContext)
      (fun entry member => RuleTyping.captureDepth_left_eq typed (captureDepth_isSome_of_mem (bound entry member) 0))
      bindings⟩

/-- **A left side typed in a capture context reads by capture**, without a declaration, or under one that reads as its
capture declaration and declares its metavariables once: every left occurrence sits under its scope, which is its
capture depth, and receives its capture spine there, as its binding occurrence does. So the reference match of such a
rule is the plain match (`ReferenceStep.matchRule_eq_matchPattern`). -/
theorem leftByCapture_of_ruleTyping {language : LanguageDef} {rule : RewriteRule} {scope : BinderScope}
    {type : TypeExpr} (typed : RuleTyping language rule scope type)
    (reading : ∀ spec, rule.bindings = some spec → (rule.typeContext.map Prod.fst).Nodup ∧
      arguments? rule spec = arguments? rule (captureBindingSpec rule scope)) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.leftByCapture rule = true := by
  -- Every left occurrence is answered by the capture context, under its scope.
  have answered : ∀ entry ∈ spineOccurrences (fun name => (scope name).length) .left [] 0 rule.left,
      entry.depth = (scope entry.occurrence.name).length ∧
        entry.occurrence.name ∈ rule.typeContext.map Prod.fst ∧
        captureDepth entry.occurrence.name 0 rule.left = some (scope entry.occurrence.name).length := by
    intro entry inside
    obtain ⟨binders, sort, length, lookup⟩ := ScopedHasType.occurrence_answered _ .left typed.left [] entry inside
    obtain ⟨atScope, declaredSort⟩ := captureContext_eq_some lookup
    have member := Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.mem_freeFvarNames_of_mem_spineOccurrences _ .left [] 0 rule.left entry inside
    refine ⟨by rw [← length, atScope], ?_, RuleTyping.captureDepth_left_eq typed (captureDepth_isSome_of_mem member 0)⟩
    exact List.mem_map.mpr ⟨_, mem_typeContext_of_instanceContext (mem_of_ofList_eq_some declaredSort), rfl⟩
  have sameOccurrences : spineOccurrences (Mettapedia.OSLF.MeTTaIL.ReferenceStep.leftCapture rule) .left [] 0 rule.left =
      spineOccurrences (fun name => (scope name).length) .left [] 0 rule.left :=
    Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences_congr .left [] 0 rule.left fun entry inside => by
      simp only [Mettapedia.OSLF.MeTTaIL.ReferenceStep.leftCapture, (answered entry inside).2.2, Option.getD_some]
  simp only [Mettapedia.OSLF.MeTTaIL.ReferenceStep.leftByCapture, sameOccurrences, List.all_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  intro entry inside
  obtain ⟨depthIs, declared, captured⟩ := answered entry inside
  refine ⟨by rw [captured, depthIs], ?_⟩
  cases bound : rule.bindings with
  | none => rfl
  | some spec =>
      obtain ⟨distinct, sameArguments⟩ := reading spec bound
      -- Every left occurrence receives its capture spine, the binding occurrence included.
      have spineAt : ∀ other ∈ spineOccurrences (fun name => (scope name).length) .left [] 0 rule.left,
          arguments? rule spec other.occurrence.name .left other.occurrence.path =
            some (captureSpine other.depth other.depth) := by
        intro other otherInside
        obtain ⟨otherDepth, otherDeclared, -⟩ := answered other otherInside
        rw [sameArguments, arguments?_captureBindingSpec distinct (.inl ⟨rfl, rfl⟩) otherInside otherDeclared,
          otherDepth]
      have member := Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.mem_freeFvarNames_of_mem_spineOccurrences _ .left
        [] 0 rule.left entry inside
      obtain ⟨path, first⟩ := firstOccurrence?_of_mem entry.occurrence.name rule.left member
      obtain ⟨binding, bindingInside, named, pathIs, bindingCaptured⟩ :=
        firstOccurrence?_entry (fun name => (scope name).length) .left entry.occurrence.name [] 0 rule.left first
      have bindingDepth : binding.depth = entry.depth := by
        rw [captured, ← depthIs] at bindingCaptured
        exact (Option.some.inj bindingCaptured).symm
      dsimp only
      unfold Mettapedia.OSLF.MeTTaIL.ReferenceStep.receivesCaptureBinders
      rw [spineAt entry inside]
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨?_, ?_⟩
      · have bindingArguments := spineAt binding bindingInside
        rw [named, pathIs, List.nil_append, bindingDepth] at bindingArguments
        simp only [bindingArguments?, first, bindingArguments]
      · rw [Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.variableSpine?_captureSpine]
        exact decide_eq_true (List.Perm.refl _)

/-- **An orientation typed against a declaration that reads as its capture declaration** is typed by the capture
convention, and its reduct is the capture convention's. -/
theorem oriented_of_declared {language : LanguageDef} {rule : RewriteRule} {spec : RuleBindingSpec}
    {scope sorts : BinderScope} {type : TypeExpr} {bindings : Bindings} {target : Pattern}
    (declared : rule.bindings = some spec) (premiseFree : rule.premises = [])
    (sameDependencies : dependencies? spec = dependencies? (captureBindingSpec rule sorts))
    (sameArguments : arguments? rule spec = arguments? rule (captureBindingSpec rule sorts))
    (typed : DeclaredTyping language rule spec scope type)
    (reduct : ruleReduct? rule bindings = some target) :
    RuleTyping language rule scope type ∧ applyRuleBindings rule bindings = target := by
  have distinct := distinct_of_declaredTyping premiseFree typed sameDependencies
  have scopes := scope_of_declaredTyping typed distinct sameDependencies sameArguments
  have dependencies : ∀ name ∈ rule.typeContext.map Prod.fst, dependencies? spec name = some (sorts name) :=
    fun name declared => by
      rw [sameDependencies]
      exact dependencies?_captureBindingSpec distinct declared
  have typedRight := weakening_of_declaredHasType dependencies typed.right fun entry inside declared => by
    rw [sameArguments]
    exact arguments?_captureBindingSpec distinct (.inr ⟨rfl, rfl⟩) inside declared
  rw [ruleReduct?_of_capture declared premiseFree distinct sameArguments typedRight
    (fun entry member => (scopes entry member).2) bindings] at reduct
  exact ⟨ruleTyping_of_declaredTyping typed distinct sameDependencies sameArguments, Option.some.inj reduct⟩

/-! ### Scopes agreeing on the declared metavariables -/

/-- **The capture context reads a scope only at the declared metavariables.** -/
theorem captureContext_congr {scope sorts : BinderScope} {typeContext : List (String × TypeExpr)}
    (agree : ∀ entry ∈ typeContext, scope entry.1 = sorts entry.1) :
    captureContext scope typeContext = captureContext sorts typeContext := by
  funext bound name
  cases lookup : FreeTypeContext.ofList typeContext name with
  | none => simp [captureContext, lookup]
  | some sort => simp [captureContext, agree (name, sort) (mem_of_ofList_eq_some lookup)]

/-- The metavariable context of the scope-correct applier reads a scope only at the declared metavariables. -/
theorem ruleUseContext_congr {lhs : Pattern} {scope sorts : BinderScope} {typeContext : List (String × TypeExpr)}
    (agree : ∀ entry ∈ typeContext, scope entry.1 = sorts entry.1) :
    ruleUseContext lhs scope typeContext = ruleUseContext lhs sorts typeContext := by
  funext bound name
  cases lookup : FreeTypeContext.ofList typeContext name with
  | none => simp [ruleUseContext, lookup]
  | some sort =>
      unfold ruleUseContext scopedUse
      rw [agree (name, sort) (mem_of_ofList_eq_some lookup)]

/-- **A typing by the capture convention reads its scope only at the metavariables of the instances.** -/
theorem ruleTyping_of_agree {language : LanguageDef} {rule : RewriteRule} {scope sorts : BinderScope}
    {type : TypeExpr} (typed : RuleTyping language rule scope type)
    (agree : ∀ entry ∈ instanceContext rule, scope entry.1 = sorts entry.1) : RuleTyping language rule sorts type :=
  ⟨captureContext_congr agree ▸ typed.left, ruleUseContext_congr agree ▸ typed.right, typed.canonical⟩

/-- Sorted bindings read their scope only at the metavariables they sort. -/
theorem sortedBindings_of_agree {language : LanguageDef} {free : FreeTypeContext} {bound : List TypeExpr}
    {scope sorts : BinderScope} {typeContext : List (String × TypeExpr)} {bindings : Bindings}
    (sorted : SortedBindings language free bound scope typeContext bindings)
    (agree : ∀ entry ∈ typeContext, scope entry.1 = sorts entry.1) :
    SortedBindings language free bound sorts typeContext bindings :=
  fun name type member => agree (name, type) member ▸ sorted name type member

/-- **The instance agreement, from the capture convention to the capture declaration.** The data of an instance of
a premise-free equation through one orientation read by the capture convention, at a scope agreeing with the sorts
`sorts` on the declared metavariables, give an instance, with the same source and target at the same place, of any
language holding the equation declaring its capture convention at `sorts`: through that orientation read under the
declaration, or, when neither side holds a binder, read as the ordinary matcher reads it. The equation declares its
metavariables once and the orientation's produced side holds no explicit substitution. -/
theorem sortedEquationInstanceAt_captureDeclared {base : BasePremiseEvaluator} {language : LanguageDef}
    {bound : List TypeExpr} {type : TypeExpr} {fuel : Nat} {equation : Equation} {orientation : Orientation}
    {scope sorts : BinderScope} {source target : Pattern} {initialBindings finalBindings : Bindings}
    (member : captureDeclared equation sorts ∈ language.equations)
    (agree : ∀ entry ∈ equation.typeContext, scope entry.1 = sorts entry.1) (premiseFree : equation.premises = [])
    (distinct : (equation.typeContext.map Prod.fst).Nodup)
    (substitutionFree : noExplicitSubst (orientedRule equation orientation).right = true)
    (object : OpenPatternWellSorted language FreeTypeContext.empty bound type source)
    (matched : initialBindings ∈ matchPattern (orientedRule equation orientation).left source)
    (premises : PremisesAt base language fuel initialBindings equation.premises finalBindings)
    (typed : RuleTyping language (orientedRule equation orientation) scope type)
    (sorted : SortedBindings language FreeTypeContext.empty bound scope
      (instanceContext (orientedRule equation orientation)) finalBindings)
    (spliced : RestsSpliced (orientedRule equation orientation).right finalBindings)
    (applied : applyBindingsForRule language (orientedRule equation orientation) finalBindings = target) :
    SortedEquationInstanceAt base language bound type fuel source target := by
  have agreeInstances : ∀ entry ∈ instanceContext (orientedRule equation orientation),
      scope entry.1 = sorts entry.1 := fun entry inside =>
    agree entry (by simpa only [orientedRule_typeContext] using mem_typeContext_of_instanceContext inside)
  replace typed := ruleTyping_of_agree typed agreeInstances
  replace sorted := sortedBindings_of_agree sorted agreeInstances
  rw [premiseFree] at premises
  cases premises
  rw [applyBindingsForRule_eq_syntactic] at applied
  have occurs := mem_freeFvarNames_of_sorted matched sorted
  by_cases sidesBinderFree : (binderFree equation.left && binderFree equation.right) = true
  · have raw : readsRaw (captureDeclared equation sorts) = true := by
      simp [readsRaw, captureDeclared, sidesBinderFree]
    have nilPremises : PremisesAt base language fuel initialBindings (captureDeclared equation sorts).premises
        initialBindings := by
      rw [show (captureDeclared equation sorts).premises = [] from premiseFree]
      exact .nil _
    cases orientation with
    | forward =>
        exact .oriented (orientation := .forward) member raw object matched nilPremises
          ⟨typed.left, typed.right, typed.canonical⟩ sorted spliced
          (by rw [applyBindingsForRule_eq_syntactic]; exact applied)
    | reverse =>
        exact .oriented (orientation := .reverse) member raw object matched nilPremises
          ⟨typed.left, typed.right, typed.canonical⟩ sorted spliced
          (by rw [applyBindingsForRule_eq_syntactic]; exact applied)
  · have notRaw : readsRaw (captureDeclared equation sorts) = false := by
      simpa [readsRaw, captureDeclared] using sidesBinderFree
    cases orientation with
    | forward =>
        obtain ⟨declaredTyped, reduct⟩ := declared_of_oriented
          (rule := orientedRule (captureDeclared equation sorts) .forward) rfl premiseFree distinct substitutionFree
          rfl rfl ⟨typed.left, typed.right, typed.canonical⟩ occurs _
        have reads := leftByCapture_of_ruleTyping (rule := orientedRule (captureDeclared equation sorts) .forward)
          ⟨typed.left, typed.right, typed.canonical⟩ fun _ declared => by cases declared; exact ⟨distinct, rfl⟩
        exact .declared (orientation := .forward) member notRaw premiseFree rfl object
          (by rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule_eq_matchPattern reads]; exact matched) declaredTyped
          sorted spliced (reduct.trans (congrArg some applied))
    | reverse =>
        obtain ⟨declaredTyped, reduct⟩ := declared_of_oriented
          (rule := orientedRule (captureDeclared equation sorts) .reverse) rfl premiseFree distinct substitutionFree
          rfl (arguments?_captureDeclared_reverse equation sorts) ⟨typed.left, typed.right, typed.canonical⟩
          occurs _
        have reads := leftByCapture_of_ruleTyping (rule := orientedRule (captureDeclared equation sorts) .reverse)
          ⟨typed.left, typed.right, typed.canonical⟩ fun _ declared => by
            cases declared
            exact ⟨distinct, arguments?_captureDeclared_reverse equation sorts⟩
        exact .declared (orientation := .reverse) member notRaw premiseFree rfl object
          (by rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule_eq_matchPattern reads]; exact matched) declaredTyped
          sorted spliced (reduct.trans (congrArg some applied))

/-- **The instance agreement, from the capture declaration to the capture convention.** The data of an instance of
the equation declaring its capture convention at any sorts, through one orientation read under the declaration, give
an instance, with the same source and target at the same place, of any language holding the equation read by the
ordinary matcher: through the same orientation read by the capture convention, at the same scope. -/
theorem sortedEquationInstanceAt_of_captureDeclared {base : BasePremiseEvaluator} {language : LanguageDef}
    {bound : List TypeExpr} {type : TypeExpr} {fuel : Nat} {equation : Equation} {orientation : Orientation}
    {scope sorts : BinderScope} {spec : RuleBindingSpec} {source target : Pattern} {bindings : Bindings}
    (member : equation ∈ language.equations) (raw : readsRaw equation = true)
    (premiseFree : equation.premises = [])
    (declared : (orientedRule (captureDeclared equation sorts) orientation).bindings = some spec)
    (object : OpenPatternWellSorted language FreeTypeContext.empty bound type source)
    (matched : bindings ∈ Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule
      (orientedRule (captureDeclared equation sorts) orientation) source)
    (typed : DeclaredTyping language (orientedRule (captureDeclared equation sorts) orientation) spec scope type)
    (sorted : SortedBindings language FreeTypeContext.empty bound scope
      (instanceContext (orientedRule (captureDeclared equation sorts) orientation)) bindings)
    (spliced : RestsSpliced (orientedRule (captureDeclared equation sorts) orientation).right bindings)
    (reduct : ruleReduct? (orientedRule (captureDeclared equation sorts) orientation) bindings = some target) :
    SortedEquationInstanceAt base language bound type fuel source target := by
  have nilPremises : PremisesAt base language fuel bindings equation.premises bindings := by
    rw [premiseFree]
    exact .nil _
  cases orientation with
  | forward =>
      cases declared
      obtain ⟨ruleTyped, applied⟩ := oriented_of_declared
        (rule := orientedRule (captureDeclared equation sorts) .forward) (sorts := sorts) rfl premiseFree rfl rfl
        typed reduct
      have distinct := distinct_of_declaredTyping premiseFree typed rfl
      have reads := leftByCapture_of_ruleTyping
        (ruleTyping_of_agree ruleTyped fun entry inside => (scope_of_declaredTyping typed distinct rfl rfl entry inside).1)
        fun _ declared => by cases declared; exact ⟨distinct, rfl⟩
      rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule_eq_matchPattern reads] at matched
      exact .oriented (orientation := .forward) member raw object matched nilPremises
        ⟨ruleTyped.left, ruleTyped.right, ruleTyped.canonical⟩ sorted spliced
        (by rw [applyBindingsForRule_eq_syntactic]; exact applied)
  | reverse =>
      cases declared
      obtain ⟨ruleTyped, applied⟩ := oriented_of_declared
        (rule := orientedRule (captureDeclared equation sorts) .reverse) (sorts := sorts) rfl premiseFree rfl
        (arguments?_captureDeclared_reverse equation sorts) typed reduct
      have distinct := distinct_of_declaredTyping premiseFree typed rfl
      have reads := leftByCapture_of_ruleTyping
        (ruleTyping_of_agree ruleTyped fun entry inside =>
          (scope_of_declaredTyping typed distinct rfl (arguments?_captureDeclared_reverse equation sorts) entry
            inside).1)
        fun _ declared => by cases declared; exact ⟨distinct, arguments?_captureDeclared_reverse equation sorts⟩
      rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule_eq_matchPattern reads] at matched
      exact .oriented (orientation := .reverse) member raw object matched nilPremises
        ⟨ruleTyped.left, ruleTyped.right, ruleTyped.canonical⟩ sorted spliced
        (by rw [applyBindingsForRule_eq_syntactic]; exact applied)

end Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement
