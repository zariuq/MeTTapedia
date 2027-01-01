module

public import Mettapedia.GSLT.LanguageDef.EquationSortInference
public import Mettapedia.GSLT.LanguageDef.SortedStepCompleteness
public import Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck

/-!
# Where an equation is typed

An authored equation states the sorts of its variables, declared or inferred from their positions
(`EquationSortInference.inferTypeContext`), but not its own sort: its sides determine it. Many-sorted equational logic
reads an equation only at the sorts at which it is typed, and the sorted theory reads each orientation of an equation as
a rule (`ScopedEquationExecution.orientedRule`), at the sorts at which that rule is typed (`SortedRewriting.RuleTyping`):
its matched side captures every variable exactly in its scope, and its produced side uses each under binders that
extend its scope, the scope-correct applier lifting the value there. So a compiler of equations must know the sorts of
each orientation. This module computes them, over the theory of `EquationSortInference`.

* **Candidates.** The roots of the sides determine a finite list of candidate sorts (`EquationSortInference.candidates`).
  An equation neither of whose sides determines candidates, such as a binder or an empty collection with no rest on
  both sides, has no computed sorts (`equationSorts` is `none`).
* **Scopes.** At a candidate sort, the occurrences of both sides, the matched side's first, record the binders above
  every variable, and the first occurrence of each variable gives its scope
  (`EquationSortInference.orientationScope`): a variable of the matched side has the scope of its capture there, and a
  variable only the produced side holds, which the applier does not lift, the scope of its uses.
* **Sorts.** The sorts of an orientation are the candidates at which the checker accepts its typing at that scope
  (`orientationSorts`): its capture-convention typing when the ordinary matcher reads the equation, and its typing
  against its binding declaration otherwise (`DeclaredSchemaTyping.DeclaredTyping`). The sorts of the equation are those
  of either orientation (`equationSorts`). Every computed sort is a typing (`orientationSorts_sound`,
  `orientationSorts_declared_sound`, `equationSorts_sound`), and for sides free of explicit substitutions every typing
  of an orientation is at a computed sort (`orientationSorts_complete`, `orientationSorts_declared_complete`): the
  descent follows the derivation
  (`EquationSortInference.occurrences_recorded`), a typing depends on its scope only at the variables of its sides
  (`EquationSortInference.scopedHasType_congr`), and the checker is complete without explicit substitutions
  (`EquationSortInference.checkScopedHasType_complete`). Scope extrusion `{ν.P, ...rest} = ν.{P, ...rest}` is typed
  by the orientation that matches `rest` outside the binder and lifts it under it; the other orientation, which would
  move `rest` out from under the binder, has no typing.

An orientation can have a sorted instance only when its matched side or its premises bind every variable of its
instances (`bindsDeclared`, `bindsDeclared_of_sorted`), for a base evaluator whose answers bind only the names their
premises bind (`BindsPremiseNames`), as the engine's does (`engineBasePremises_bindsPremiseNames`).

All definitions recurse structurally, so they evaluate by `decide` and `rfl` on concrete presentations.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.EquationSorts

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst allNoExplicitSubst)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator PremiseAt PremisesAt engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedBindings readsRaw)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTyping (DeclaredTyping BindingTyped)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck (checkDeclaredTyping declaredTyping_of_check
  checkDeclaredHasType_complete bindingCheck_of_typed sortContext sortContext_sound scoped_of_declared
  bindingTyped_congr checkLeftOccurrences_congr checkLeftOccurrences_iff)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (rootSorts candidates orientationScope equationScope scopeOf
  occurrences rootSorts_complete occurrences_recorded occurrences_names scopeOf_eq scopeOf_eq_of scopeOf_append_left
  scopeOf_append_right scopedHasType_congr checkScopedHasType_complete)

/-! ## The sorts of an equation -/

/-- Whether one orientation of an equation is typed at a sort, at the scope the sort gives it: by the capture
convention when the ordinary matcher reads the equation, and against the orientation's binding declaration otherwise. -/
def orientationTyped (language : LanguageDef.Source) (equation : Equation) (orientation : Orientation) (type : TypeExpr) :
    Bool :=
  if readsRaw equation then
    checkRuleTyping language (orientedRule equation orientation) (orientationScope language equation orientation type)
      type
  else
    match (orientedRule equation orientation).bindings with
    | some spec => checkDeclaredTyping language (orientedRule equation orientation) spec
        (orientationScope language equation orientation type) type
    | none => false

/-- **The sorts of one orientation of an equation**: the candidates its sides determine at which it is typed. -/
def orientationSorts (language : LanguageDef.Source) (equation : Equation) (orientation : Orientation) : List TypeExpr :=
  (candidates language equation).filter (orientationTyped language equation orientation)

/-- **The sorts of an equation**: the candidates its sides determine at which one of its orientations is typed;
`none` when neither side determines candidates. -/
def equationSorts (language : LanguageDef.Source) (equation : Equation) : Option (List TypeExpr) :=
  if (rootSorts language equation.typeContext equation.left).isNone &&
      (rootSorts language equation.typeContext equation.right).isNone then none
  else some ((candidates language equation).filter fun type =>
    orientationTyped language equation .forward type || orientationTyped language equation .reverse type)

/-! ## Every computed sort is a typing -/

theorem orientationSorts_sound {language : LanguageDef.Source} {equation : Equation} {orientation : Orientation}
    {type : TypeExpr} (member : type ∈ orientationSorts language equation orientation)
    (raw : readsRaw equation = true := by decide +kernel) :
    RuleTyping language (orientedRule equation orientation) (orientationScope language equation orientation type)
      type := by
  have checked := (List.mem_filter.mp member).2
  simp only [orientationTyped, raw, ite_true] at checked
  exact ruleTyping_of_check checked

/-- **A computed sort of a declared orientation is a typing against its declaration.** -/
theorem orientationSorts_declared_sound {language : LanguageDef.Source} {equation : Equation} {orientation : Orientation}
    {type : TypeExpr} (member : type ∈ orientationSorts language equation orientation)
    (notRaw : readsRaw equation = false) :
    ∃ spec, (orientedRule equation orientation).bindings = some spec ∧
      DeclaredTyping language (orientedRule equation orientation) spec
        (orientationScope language equation orientation type) type := by
  have checked := (List.mem_filter.mp member).2
  simp only [orientationTyped, notRaw, Bool.false_eq_true, ite_false] at checked
  cases declared : (orientedRule equation orientation).bindings with
  | none => simp [declared] at checked
  | some spec =>
      simp only [declared] at checked
      exact ⟨spec, rfl, declaredTyping_of_check checked⟩

theorem equationSorts_sound {language : LanguageDef.Source} {equation : Equation} {sorts : List TypeExpr}
    (computed : equationSorts language equation = some sorts) {type : TypeExpr} (member : type ∈ sorts) :
    ∃ orientation, type ∈ orientationSorts language equation orientation := by
  unfold equationSorts at computed
  split at computed
  · cases computed
  · cases computed
    obtain ⟨candidate, typed⟩ := List.mem_filter.mp member
    rcases Bool.or_eq_true_iff.mp typed with forward | reverse
    · exact ⟨.forward, List.mem_filter.mpr ⟨candidate, forward⟩⟩
    · exact ⟨.reverse, List.mem_filter.mpr ⟨candidate, reverse⟩⟩

/-- A sort of an orientation is a sort of its equation. -/
theorem mem_equationSorts_of_orientation {language : LanguageDef.Source} {equation : Equation} {sorts : List TypeExpr}
    (computed : equationSorts language equation = some sorts) {orientation : Orientation} {type : TypeExpr}
    (member : type ∈ orientationSorts language equation orientation) : type ∈ sorts := by
  unfold equationSorts at computed
  split at computed
  · cases computed
  · cases computed
    obtain ⟨candidate, typed⟩ := List.mem_filter.mp member
    refine List.mem_filter.mpr ⟨candidate, ?_⟩
    cases orientation <;> simp [typed]

/-! ## Every typing of an orientation is a computed sort -/

mutual
  /-- A name a pattern does not hold is captured nowhere in it. -/
  theorem captureDepth_eq_none (name : String) : ∀ (depth : ℕ) (pattern : Pattern),
      name ∉ pattern.freeFvarNames → captureDepth name depth pattern = none
    | _, .bvar _, _ => rfl
    | _, .fvar other, absent => by
        have different : other ≠ name := fun same => absent (by simp [Pattern.freeFvarNames, same])
        simp [captureDepth, different]
    | depth, .apply _ arguments, absent =>
        captureDepthList_eq_none name depth arguments (by simpa only [Pattern.freeFvarNames] using absent)
    | depth, .lambda _ body, absent =>
        captureDepth_eq_none name (depth + 1) body (by simpa only [Pattern.freeFvarNames] using absent)
    | depth, .multiLambda arity _ body, absent =>
        captureDepth_eq_none name (depth + arity) body (by simpa only [Pattern.freeFvarNames] using absent)
    | depth, .subst body replacement, absent => by
        simp only [Pattern.freeFvarNames, List.mem_append, not_or] at absent
        simp only [captureDepth, captureDepth_eq_none name (depth + 1) body absent.1,
          captureDepth_eq_none name depth replacement absent.2]
    | depth, .collection _ elements rest, absent => by
        simp only [Pattern.freeFvarNames, List.mem_append, not_or] at absent
        simp only [captureDepth, captureDepthList_eq_none name depth elements absent.1]
        cases rest with
        | none => rfl
        | some other =>
            have different : other ≠ name := fun same => absent.2 (by simp [same])
            simp [different]

  theorem captureDepthList_eq_none (name : String) : ∀ (depth : ℕ) (patterns : List Pattern),
      name ∉ Pattern.freeFvarNamesList patterns → captureDepthList name depth patterns = none
    | _, [], _ => rfl
    | depth, pattern :: patterns, absent => by
        simp only [Pattern.freeFvarNamesList, List.mem_append, not_or] at absent
        simp only [captureDepthList, captureDepth_eq_none name depth pattern absent.1,
          captureDepthList_eq_none name depth patterns absent.2]
end

/-- **Every typing of an orientation whose sides hold no explicit substitution is at a computed sort**: the scope the
sort gives the orientation agrees with the typing's at every variable of its sides. -/
theorem orientationSorts_complete {language : LanguageDef.Source} (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {equation : Equation}
    (leftPlain : noExplicitSubst equation.left = true) (rightPlain : noExplicitSubst equation.right = true)
    (determined : ((rootSorts language equation.typeContext equation.left).isNone &&
      (rootSorts language equation.typeContext equation.right).isNone) = false)
    {orientation : Orientation} {scope : BinderScope} {type : TypeExpr}
    (typed : RuleTyping language (orientedRule equation orientation) scope type)
    (raw : readsRaw equation = true := by decide +kernel) :
    type ∈ orientationSorts language equation orientation := by
  have sound : ∀ {metaContext : MetaContext}, (∀ bound name sort, metaContext bound name = some sort →
      FreeTypeContext.ofList (instanceContext (orientedRule equation orientation)) name = some sort) →
      ∀ bound name sort, metaContext bound name = some sort →
        FreeTypeContext.ofList equation.typeContext name = some sort := by
    intro metaContext declared bound name sort lookup
    simpa only [Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule_typeContext] using
      instanceContext_sound (declared bound name sort lookup)
  have matchedSound := sound (captureContext_sound (scope := scope))
  have producedSound := sound (ruleUseContext_sound (lhs := (orientedRule equation orientation).left)
    (scope := scope))
  have matchedPlain : noExplicitSubst (orientedRule equation orientation).left = true := by
    cases orientation
    · exact leftPlain
    · exact rightPlain
  have producedPlain : noExplicitSubst (orientedRule equation orientation).right = true := by
    cases orientation
    · exact rightPlain
    · exact leftPlain
  -- the sort is a candidate
  have candidate : type ∈ candidates language equation := by
    have sides : ∀ side, side = equation.left ∨ side = equation.right →
        ∀ found, rootSorts language equation.typeContext side = some found → type ∈ found := by
      intro side isSide found sideSorts
      cases orientation with
      | forward =>
          rcases isSide with rfl | rfl
          · exact rootSorts_complete matchedSound _ typed.left sideSorts
          · exact rootSorts_complete producedSound _ typed.right sideSorts
      | reverse =>
          rcases isSide with rfl | rfl
          · exact rootSorts_complete producedSound _ typed.right sideSorts
          · exact rootSorts_complete matchedSound _ typed.left sideSorts
    unfold candidates
    rw [List.mem_eraseDups]
    cases leftSorts : rootSorts language equation.typeContext equation.left with
    | some found =>
        refine List.mem_append_left _ ?_
        simpa only [leftSorts, Option.getD_some] using sides _ (.inl rfl) found leftSorts
    | none =>
        rw [leftSorts] at determined
        cases rightSorts : rootSorts language equation.typeContext equation.right with
        | some found =>
            refine List.mem_append_right _ ?_
            simpa only [rightSorts, Option.getD_some] using sides _ (.inr rfl) found rightSorts
        | none => rw [rightSorts] at determined; simp at determined
  -- the scope the sort gives agrees with the typing's at the variables of both sides
  have matchedRecords := occurrences_recorded valid choice typed.left matchedPlain
  have producedRecords := occurrences_recorded valid choice typed.right producedPlain
  have agree : ∀ name, name ∈ (orientedRule equation orientation).left.freeFvarNames ∨
      name ∈ (orientedRule equation orientation).right.freeFvarNames →
      orientationScope language equation orientation type name = scope name := by
    intro name inSides
    change scopeOf (occurrences language [] type (orientedRule equation orientation).left ++
      occurrences language [] type (orientedRule equation orientation).right) name = scope name
    by_cases matchedHolds : name ∈ (orientedRule equation orientation).left.freeFvarNames
    · rw [scopeOf_append_left (matchedRecords.2 name matchedHolds)]
      exact scopeOf_eq matchedRecords matchedHolds
    · have producedHolds := inSides.resolve_left matchedHolds
      rw [scopeOf_append_right (name := name) fun occurrence member same =>
        matchedHolds (same ▸ occurrences_names language _ occurrence member)]
      refine scopeOf_eq_of (producedRecords.2 name producedHolds) fun occurrence member named => ?_
      obtain ⟨use, -⟩ := ruleUseContext_eq_some (producedRecords.1 occurrence member)
      rw [named] at use
      exact scopedUse_uncaptured (captureDepth_eq_none name 0 _ matchedHolds) use
  have leftAgree : ∀ name ∈ (orientedRule equation orientation).left.freeFvarNames, ∀ binders,
      captureContext (orientationScope language equation orientation type)
          (instanceContext (orientedRule equation orientation)) binders name =
        captureContext scope (instanceContext (orientedRule equation orientation)) binders name := by
    intro name member binders
    simp only [captureContext, agree name (.inl member)]
  have rightAgree : ∀ name ∈ (orientedRule equation orientation).right.freeFvarNames, ∀ binders,
      ruleUseContext (orientedRule equation orientation).left (orientationScope language equation orientation type)
          (instanceContext (orientedRule equation orientation)) binders name =
        ruleUseContext (orientedRule equation orientation).left scope
          (instanceContext (orientedRule equation orientation)) binders name := by
    intro name member binders
    unfold ruleUseContext scopedUse
    rw [agree name (.inr member)]
  refine List.mem_filter.mpr ⟨candidate, ?_⟩
  simp only [orientationTyped, raw, ite_true, checkRuleTyping, Bool.and_eq_true]
  exact ⟨⟨checkScopedHasType_complete (scopedHasType_congr typed.left leftAgree) matchedPlain,
    checkScopedHasType_complete (scopedHasType_congr typed.right rightAgree) producedPlain⟩, typed.canonical⟩

/-- **Every typing of a declared orientation against its declaration is at a computed sort**, for sides free of
explicit substitutions: the scope the sort gives agrees with the typing's at the variables of the matched side, the
only scope a typing against a declaration reads. -/
theorem orientationSorts_declared_complete {language : LanguageDef.Source} (valid : language.validate = [])
    (choice : CollectionChoiceDeterministic language) {equation : Equation}
    (leftPlain : noExplicitSubst equation.left = true) (rightPlain : noExplicitSubst equation.right = true)
    (determined : ((rootSorts language equation.typeContext equation.left).isNone &&
      (rootSorts language equation.typeContext equation.right).isNone) = false)
    (notRaw : readsRaw equation = false) {orientation : Orientation} {spec : RuleBindingSpec}
    {scope : BinderScope} {type : TypeExpr} (declared : (orientedRule equation orientation).bindings = some spec)
    (typed : DeclaredTyping language (orientedRule equation orientation) spec scope type) :
    type ∈ orientationSorts language equation orientation := by
  have sound : ∀ {metaContext : MetaContext}, (∀ bound name sort, metaContext bound name = some sort →
      FreeTypeContext.ofList (instanceContext (orientedRule equation orientation)) name = some sort) →
      ∀ bound name sort, metaContext bound name = some sort →
        FreeTypeContext.ofList equation.typeContext name = some sort := by
    intro metaContext declaredSorts bound name sort lookup
    simpa only [Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution.orientedRule_typeContext] using
      instanceContext_sound (declaredSorts bound name sort lookup)
  have matchedSound := sound (captureContext_sound (scope := scope))
  have producedSound := sound (sortContext_sound (rule := orientedRule equation orientation))
  have producedTyped := scoped_of_declared typed.right
  have matchedPlain : noExplicitSubst (orientedRule equation orientation).left = true := by
    cases orientation
    · exact leftPlain
    · exact rightPlain
  have candidate : type ∈ candidates language equation := by
    have sides : ∀ side, side = equation.left ∨ side = equation.right →
        ∀ found, rootSorts language equation.typeContext side = some found → type ∈ found := by
      intro side isSide found sideSorts
      cases orientation with
      | forward =>
          rcases isSide with rfl | rfl
          · exact rootSorts_complete matchedSound _ typed.left sideSorts
          · exact rootSorts_complete producedSound _ producedTyped sideSorts
      | reverse =>
          rcases isSide with rfl | rfl
          · exact rootSorts_complete producedSound _ producedTyped sideSorts
          · exact rootSorts_complete matchedSound _ typed.left sideSorts
    unfold candidates
    rw [List.mem_eraseDups]
    cases leftSorts : rootSorts language equation.typeContext equation.left with
    | some found =>
        refine List.mem_append_left _ ?_
        simpa only [leftSorts, Option.getD_some] using sides _ (.inl rfl) found leftSorts
    | none =>
        rw [leftSorts] at determined
        cases rightSorts : rootSorts language equation.typeContext equation.right with
        | some found =>
            refine List.mem_append_right _ ?_
            simpa only [rightSorts, Option.getD_some] using sides _ (.inr rfl) found rightSorts
        | none => rw [rightSorts] at determined; simp at determined
  have matchedRecords := occurrences_recorded valid choice typed.left matchedPlain
  have agree : ∀ name ∈ (orientedRule equation orientation).left.freeFvarNames,
      orientationScope language equation orientation type name = scope name := by
    intro name matchedHolds
    change scopeOf (occurrences language [] type (orientedRule equation orientation).left ++
      occurrences language [] type (orientedRule equation orientation).right) name = scope name
    rw [scopeOf_append_left (matchedRecords.2 name matchedHolds)]
    exact scopeOf_eq matchedRecords matchedHolds
  have leftAgree : ∀ name ∈ (orientedRule equation orientation).left.freeFvarNames, ∀ binders,
      captureContext (orientationScope language equation orientation type)
          (instanceContext (orientedRule equation orientation)) binders name =
        captureContext scope (instanceContext (orientedRule equation orientation)) binders name := by
    intro name member binders
    simp only [captureContext, agree name member]
  refine List.mem_filter.mpr ⟨candidate, ?_⟩
  simp only [orientationTyped, notRaw, Bool.false_eq_true, ite_false, declared, checkDeclaredTyping,
    Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨checkScopedHasType_complete (scopedHasType_congr typed.left leftAgree) matchedPlain,
    checkDeclaredHasType_complete typed.right⟩, typed.canonical⟩, fun entry member => ?_⟩, fun name member => ?_⟩,
    ?_⟩
  · obtain ⟨path, found⟩ := typed.bound entry member
    simp [found]
  · cases found : Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.firstOccurrence? name
        (orientedRule equation orientation).left with
    | none => rfl
    | some path =>
        exact bindingCheck_of_typed (bindingTyped_congr (typed.binding name path found) (agree name member))
  · rw [checkLeftOccurrences_congr agree]
    exact checkLeftOccurrences_iff.mpr typed.occurrences

/-! ## Orientations that bind their declared variables -/

/-- **A rule binds the variables of its instances** when each is a variable of its left side or is bound by a
premise. An orientation of an equation is read as its rule. -/
def bindsDeclared (rule : RewriteRule) : Bool :=
  (instanceContext rule).all fun entry =>
    entry.1 ∈ rule.left.freeFvarNames ++ rule.premises.flatMap (LanguageDef.Source.premiseProducedFvarNames [])

theorem bindsDeclared_iff {rule : RewriteRule} :
    bindsDeclared rule = true ↔
      ∀ entry ∈ instanceContext rule,
        entry.1 ∈ rule.left.freeFvarNames ++ rule.premises.flatMap (LanguageDef.Source.premiseProducedFvarNames []) := by
  simp [bindsDeclared]

/-- **A base evaluator that binds only what its premises bind**: an answer to a freshness premise holds only entries of
the bindings asked with, and an answer to a relation query holds only those and entries at the query's variables. -/
structure BindsPremiseNames (base : BasePremiseEvaluator) (language : LanguageDef.Source) : Prop where
  freshness : ∀ {bindings result : Bindings} {condition : FreshnessCondition},
    result ∈ base language bindings (.freshness condition) → ∀ entry ∈ result, entry ∈ bindings
  relationQuery : ∀ {bindings result : Bindings} {relation : String} {arguments : List Pattern},
    result ∈ base language bindings (.relationQuery relation arguments) →
      ∀ entry ∈ result, entry ∈ bindings ∨ entry.1 ∈ arguments.flatMap Pattern.freeFvarNames

mutual
  /-- A match binds only the variables of its pattern. -/
  theorem matchRel_entries : ∀ (pattern : Pattern) {term : Pattern} {found : Bindings},
      MatchRel pattern term found → ∀ entry ∈ found, entry.1 ∈ pattern.freeFvarNames
    | .fvar _, _, _, matched => by
        cases matched
        intro entry member
        simp only [List.mem_singleton] at member
        subst member
        simp [Pattern.freeFvarNames]
    | .bvar _, _, _, matched => by
        cases matched
        intro entry member
        cases member
    | .apply _ arguments, _, _, matched => by
        cases matched with
        | apply argumentsMatched _ =>
            simpa only [Pattern.freeFvarNames] using matchArgs_entries arguments argumentsMatched
    | .lambda _ body, _, _, matched => by
        cases matched with
        | lambda bodyMatched => simpa only [Pattern.freeFvarNames] using matchRel_entries body bodyMatched
    | .multiLambda _ _ body, _, _, matched => by
        cases matched with
        | multiLambda bodyMatched => simpa only [Pattern.freeFvarNames] using matchRel_entries body bodyMatched
    | .subst body replacement, _, _, matched => by
        cases matched with
        | subst bodyMatched replacementMatched merged =>
            intro entry member
            simp only [Pattern.freeFvarNames, List.mem_append]
            rcases List.mem_append.mp
                (Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection.merge_members merged member) with
              inBody | inReplacement
            · exact .inl (matchRel_entries body bodyMatched entry inBody)
            · exact .inr (matchRel_entries replacement replacementMatched entry inReplacement)
    | .collection kind elements rest, _, _, matched => by
        cases matched with
        | collection _ bagMatched =>
            simpa only [Pattern.freeFvarNames] using matchBag_entries elements bagMatched
        | vector elementsMatched =>
            simpa only [Pattern.freeFvarNames, Option.toList_none, List.append_nil] using
              matchArgs_entries elements elementsMatched
        | vectorRest prefixMatched merged =>
            intro entry member
            simp only [Pattern.freeFvarNames, List.mem_append, Option.toList_some, List.mem_singleton]
            rcases List.mem_append.mp
                (Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection.merge_members merged member) with
              inPrefix | inRest
            · exact .inl (matchArgs_entries elements prefixMatched entry inPrefix)
            · simp only [List.mem_singleton] at inRest
              subst inRest
              exact .inr rfl

  theorem matchArgs_entries : ∀ (patterns : List Pattern) {terms : List Pattern} {found : Bindings},
      MatchArgsRel patterns terms found → ∀ entry ∈ found, entry.1 ∈ Pattern.freeFvarNamesList patterns
    | [], _, _, matched => by
        cases matched
        intro entry member
        cases member
    | pattern :: patterns, _, _, matched => by
        cases matched with
        | cons headMatched tailMatched merged =>
            intro entry member
            simp only [Pattern.freeFvarNamesList, List.mem_append]
            rcases List.mem_append.mp
                (Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection.merge_members merged member) with
              inHead | inTail
            · exact .inl (matchRel_entries pattern headMatched entry inHead)
            · exact .inr (matchArgs_entries patterns tailMatched entry inTail)

  theorem matchBag_entries : ∀ (patterns : List Pattern) {rest : Option String} {kind : CollType}
      {terms : List Pattern} {found : Bindings},
      MatchBagRel patterns rest kind terms found →
        ∀ entry ∈ found, entry.1 ∈ Pattern.freeFvarNamesList patterns ++ rest.toList
    | [], _, _, _, _, matched => by
        cases matched with
        | nilNoRest => intro entry member; cases member
        | nilRest =>
            intro entry member
            simp only [List.mem_singleton] at member
            subst member
            simp [Pattern.freeFvarNamesList]
    | pattern :: patterns, _, _, _, _, matched => by
        cases matched with
        | cons _ _ headMatched tailMatched merged =>
            intro entry member
            simp only [Pattern.freeFvarNamesList, List.append_assoc, List.mem_append]
            rcases List.mem_append.mp
                (Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection.merge_members merged member) with
              inHead | inTail
            · exact .inl (matchRel_entries pattern headMatched entry inHead)
            · exact .inr (List.mem_append.mp (matchBag_entries patterns tailMatched entry inTail))
end

/-- **A match binds only the variables of its pattern.** -/
theorem matchPattern_entries {pattern term : Pattern} {found : Bindings} (matched : found ∈ matchPattern pattern term) :
    ∀ entry ∈ found, entry.1 ∈ pattern.freeFvarNames :=
  matchRel_entries pattern (matchPattern_sound matched)

/-- **One premise binds only the names it binds.** -/
theorem premiseAt_entries {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    (binds : BindsPremiseNames base language) {fuel : ℕ} {initial final : Bindings} {premise : Premise}
    (held : PremiseAt base language fuel initial premise final) :
    ∀ entry ∈ final, entry ∈ initial ∨ entry.1 ∈ (LanguageDef.Source.premiseProducedFvarNames []) premise := by
  cases held with
  | freshness answered => exact fun entry member => .inl (binds.freshness answered entry member)
  | relationQuery answered =>
      have unbound : LanguageDef.Source.patternFvarNames [] = Pattern.freeFvarNames :=
        funext fun pattern => by simp [LanguageDef.Source.patternFvarNames]
      exact fun entry member => by
        simpa [LanguageDef.Source.premiseProducedFvarNames, unbound] using binds.relationQuery answered entry member
  | forAll _ _ => exact fun entry member => .inl member
  | congruence _ matched merged =>
      intro entry member
      rcases List.mem_append.mp
          (Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection.merge_members merged member) with
        earlier | later
      · exact .inl earlier
      · exact .inr (by
          simpa [LanguageDef.Source.premiseProducedFvarNames, LanguageDef.Source.patternFvarNames] using
            matchPattern_entries matched entry later)
  | scopedRoot _ _ matched merged =>
      intro entry member
      rcases List.mem_append.mp
          (Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection.merge_members merged member) with
        earlier | later
      · exact .inl earlier
      · exact .inr (by
          simpa [LanguageDef.Source.premiseProducedFvarNames, LanguageDef.Source.patternFvarNames] using
            matchPattern_entries matched entry later)

/-- **Premises bind only the names they bind.** -/
theorem premisesAt_entries {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    (binds : BindsPremiseNames base language) {fuel : ℕ} :
    ∀ {premises : List Premise} {initial final : Bindings}, PremisesAt base language fuel initial premises final →
      ∀ entry ∈ final, entry ∈ initial ∨ entry.1 ∈ premises.flatMap (LanguageDef.Source.premiseProducedFvarNames [])
  | [], _, _, held => by
      cases held
      exact fun entry member => .inl member
  | premise :: premises, _, _, held => by
      cases held with
      | cons first rest =>
          intro entry member
          rcases premisesAt_entries binds rest entry member with inMiddle | later
          · rcases premiseAt_entries binds first entry inMiddle with earlier | here
            · exact .inl earlier
            · exact .inr (List.mem_append_left _ here)
          · exact .inr (List.mem_append_right _ later)

/-- **A sorted instance of a rule binds the variables of its instances**: a variable neither matched nor bound by a
premise keeps no value, and stays a free name, which no object term of the empty free context is. -/
theorem bindsDeclared_of_sorted {base : BasePremiseEvaluator} {language : LanguageDef.Source}
    (binds : BindsPremiseNames base language) {bound : List TypeExpr} {scope : BinderScope} {fuel : ℕ}
    {rule : RewriteRule} {source : Pattern} {initial final : Bindings}
    (found : initial ∈ matchPattern rule.left source)
    (premises : PremisesAt base language fuel initial rule.premises final)
    (sorted : SortedBindings language FreeTypeContext.empty bound scope (instanceContext rule) final) :
    bindsDeclared rule = true := by
  rw [bindsDeclared_iff]
  intro entry declared
  by_contra unbound
  have keyless : final.find? (fun pair => pair.1 == entry.1) = none := by
    rw [List.find?_eq_none]
    intro pair member same
    rw [beq_iff_eq] at same
    apply unbound
    rcases premisesAt_entries binds premises pair member with initialPair | premisePair
    · exact List.mem_append_left _ (same ▸ matchPattern_entries found pair initialPair)
    · exact List.mem_append_right _ (same ▸ premisePair)
  have object := sorted entry.1 entry.2 declared
  simp only [applyBindings, keyless] at object
  cases object.1 with
  | fvar lookup => simp [FreeTypeContext.empty] at lookup

/-- **The engine's evaluator binds only what its premises bind.** -/
theorem engineBasePremises_bindsPremiseNames (relEnv : RelationEnv) (language : LanguageDef.Source) :
    BindsPremiseNames (engineBasePremises relEnv) language := by
  refine ⟨fun answered entry member => ?_, fun answered entry member => ?_⟩
  · rw [Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises_eq_premiseStepWithEnv] at answered
    rw [premiseStepWithEnv_freshness_mem answered] at member
    exact member
  · rw [Mettapedia.OSLF.MeTTaIL.ContextualStep.engineBasePremises_eq_premiseStepWithEnv] at answered
    simp only [premiseStepWithEnv, relationQueryStep, List.mem_flatMap, List.mem_filterMap] at answered
    obtain ⟨tuple, -, extension, extensionMember, merged⟩ := answered
    rcases List.mem_append.mp
        (Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection.merge_members merged member) with earlier | later
    · exact .inl earlier
    · exact .inr (relationArgs_entries _ _ _ extensionMember entry later)
where
  relationArgs_entries : ∀ (seed : Bindings) (arguments values : List Pattern) {extension : Bindings},
      extension ∈ matchRelationArgs seed arguments values →
        ∀ entry ∈ extension, entry.1 ∈ arguments.flatMap Pattern.freeFvarNames
    | _, [], _, _, member => by
        obtain ⟨-, rfl⟩ := Mettapedia.OSLF.Framework.GeneralCanonicalAgreement.matchRelationArgs_nil_inv member
        intro entry inside
        cases inside
    | _, _ :: _, [], _, member => by
        rw [Mettapedia.OSLF.Framework.GeneralCanonicalAgreement.matchRelationArgs_cons_nil] at member
        cases member
    | seed, argument :: arguments, value :: values, _, member => by
        obtain ⟨head, extended, tail, headMember, -, tailMember, combined⟩ :=
          Mettapedia.OSLF.Framework.GeneralCanonicalAgreement.matchRelationArgs_cons_inv member
        intro entry inside
        simp only [List.flatMap_cons, List.mem_append]
        rcases List.mem_append.mp
            (Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProjection.merge_members combined inside) with
          inHead | inTail
        · refine .inl ?_
          unfold matchRelationArgument at headMember
          split at headMember
          · rename_i name
            split at headMember
            · split at headMember
              · simp only [List.mem_singleton] at headMember
                subst headMember
                cases inHead
              · cases headMember
            · simp only [List.mem_singleton] at headMember
              subst headMember
              simp only [List.mem_singleton] at inHead
              subst inHead
              simp [Pattern.freeFvarNames]
          · exact matchPattern_entries headMember entry inHead
        · exact .inr (relationArgs_entries extended arguments values tailMember entry inTail)

end Mettapedia.GSLT.Compilation.Uniform.EquationSorts

#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationSorts.orientationSorts_sound
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationSorts.equationSorts_sound
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationSorts.orientationSorts_complete
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationSorts.bindsDeclared_of_sorted
#print axioms Mettapedia.GSLT.Compilation.Uniform.EquationSorts.engineBasePremises_bindsPremiseNames
