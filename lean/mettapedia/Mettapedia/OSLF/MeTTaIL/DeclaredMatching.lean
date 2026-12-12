module

public import Mettapedia.OSLF.MeTTaIL.ReferenceMatching

/-!
# The reference match of a declared rule is a scoped match

The reference match of a rule with a binding declaration (`ReferenceStep.matchRule`) binds each metavariable to the
value its occurrences read at its binding occurrence (`ReferenceStep.declaredReading`), and compares the readings of a
repeated metavariable. The scoped matcher (`ScopedRuleMatching.matchAtWith`) captures at each occurrence the
contextual value that the occurrence's declared arguments recover from the subterm met, in an ambient context, and
compares the captures of a repeated metavariable.

* **At an occurrence.** When the binding occurrence of a metavariable receives distinct local binders
  (`BindingSpine`), an occurrence reading a value from a subterm that fits the ambient context captures there the
  contextual value of what it reads, which exists (`captureWith?_of_declaredReading`). Occurrences reading one value
  capture one contextual value.
* **The binding occurrence.** A reference match reads every occurrence (`exists_read_of_mem_matchPatternReading`), its
  binding occurrences included, so these receive distinct local binders (`bindingSpine_of_matchPatternReading`); and it
  binds each metavariable to what one of its occurrences reads (`exists_occurrence_of_lookup`). So every value a
  reference match binds, against a term that fits the ambient context, has a contextual value
  (`contextualValue?_isSome_of_matchRule`).
* **The match.** Against a term whose collections carry no rest (`Pattern.restFree`) and that fits the ambient
  context, from an assignment holding nothing or the contextual value for each metavariable the reference match
  binds, the scoped matcher reaches every reference match, with an assignment holding the contextual value of each
  binding and agreeing with the start elsewhere (`simulates_matchPatternReading`), under every comparison of repeated
  bodies that accepts equal ones. Left sides need not be linear. At a rule's left side the scoped matcher starts from
  the empty assignment (`matchRuleAt_of_matchRule`).

Both matchers choose bag elements in one order and bind a collection's remaining elements to its rest at the child
address after the explicit elements, so the scoped matcher follows the reference match's choices.

**Weakening.** Weakening a term by `shift` ambient binders lifts its loose indices past the binders above each
subterm. Through a declaration an occurrence reads a subterm in two steps, recovery by its own arguments and
instantiation at the binding occurrence's, and both commute with weakening (`RuleBinding.recoverValue?_liftBVars`,
`RuleBinding.instantiateValue?_liftBVars`), so the declared reading does when the binding occurrence receives local
arguments (`ReferenceStep.declaredReading_liftBVars`, `BindingLocal`); a non-local argument names an ambient variable,
which weakening moves and the argument does not (`nonlocal_not_weakening`). The reference match of every rule in scope
commutes with weakening the matched term (`ReferenceStep.matchRule_liftBVars`): a match reads its binding occurrences,
whose arguments are then distinct local binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (SpineOccurrence spineOccurrences spineOccurrencesList captureSpine)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (declaredReading)

/-! ## Merged bindings -/

/-- A binding list reads a name from its first entry when that entry binds it, and from the rest otherwise. -/
theorem bindings_lookup_cons (key name : String) (value : Pattern) (rest : Bindings) :
    Bindings.lookup ((key, value) :: rest) name = if key = name then some value else rest.lookup name := by
  unfold Bindings.lookup
  by_cases same : key = name <;> simp [same]

/-- A single binding binds its own name only. -/
theorem bindings_lookup_singleton {key name : String} {value found : Pattern} :
    Bindings.lookup [(key, value)] name = some found ↔ key = name ∧ value = found := by
  rw [bindings_lookup_cons]
  by_cases same : key = name <;> simp [same, Bindings.lookup]

/-- **A merge reads a name from its left bindings first**, and from its right bindings when the left leaves it
unbound. -/
theorem lookup_of_mergeBindingsWith_eq_some {equivalent : Pattern → Pattern → Bool} :
    ∀ {left right merged : Bindings}, mergeBindingsWith equivalent left right = some merged →
      ∀ name, merged.lookup name = (left.lookup name).or (right.lookup name)
  | left, [], merged, mergedEq, name => by
      simp only [mergeBindingsWith, List.foldlM_nil, Option.pure_def, Option.some.injEq] at mergedEq
      subst mergedEq
      simp [Bindings.lookup]
  | left, (key, value) :: right, merged, mergedEq, name => by
      simp only [mergeBindingsWith, List.foldlM_cons] at mergedEq
      cases found : left.find? (fun entry => entry.1 == key) with
      | none =>
          rw [found] at mergedEq
          have later := lookup_of_mergeBindingsWith_eq_some (left := (key, value) :: left) mergedEq name
          rw [later]
          by_cases same : key = name
          · subst same
            simp [Bindings.lookup, found]
          · simp [Bindings.lookup, same]
      | some prior =>
          rw [found] at mergedEq
          obtain ⟨priorKey, existing⟩ := prior
          by_cases agree : equivalent existing value = true
          · simp only [agree, ite_true, Option.bind_eq_bind, Option.bind_some] at mergedEq
            have later := lookup_of_mergeBindingsWith_eq_some (left := left) mergedEq name
            rw [later]
            by_cases same : key = name
            · subst same
              have present : left.lookup key = some existing := by simp [Bindings.lookup, found]
              simp [present]
            · simp [Bindings.lookup, same]
          · simp [agree] at mergedEq

/-- **A merge succeeds only where its sides agree**: a name both sides bind is bound to equivalent values. -/
theorem agree_of_mergeBindingsWith_eq_some {equivalent : Pattern → Pattern → Bool} :
    ∀ {left right merged : Bindings}, mergeBindingsWith equivalent left right = some merged →
      ∀ {name : String} {leftValue rightValue : Pattern}, left.lookup name = some leftValue →
        right.lookup name = some rightValue → equivalent leftValue rightValue = true
  | _, [], _, _, _, _, _, _, rightBound => by simp [Bindings.lookup] at rightBound
  | left, (key, value) :: right, merged, mergedEq, name, leftValue, rightValue, leftBound, rightBound => by
      simp only [mergeBindingsWith, List.foldlM_cons] at mergedEq
      rw [bindings_lookup_cons] at rightBound
      by_cases same : key = name
      · subst same
        rw [ite_eq_left rfl, Option.some.injEq] at rightBound
        subst rightBound
        simp only [Bindings.lookup, Option.map_eq_some_iff] at leftBound
        obtain ⟨⟨priorKey, existing⟩, found, rfl⟩ := leftBound
        rw [found] at mergedEq
        by_cases agree : equivalent existing value = true
        · exact agree
        · simp [agree] at mergedEq
      · rw [ite_eq_right same] at rightBound
        cases found : left.find? (fun entry => entry.1 == key) with
        | none =>
            rw [found] at mergedEq
            exact agree_of_mergeBindingsWith_eq_some (left := (key, value) :: left) (name := name) mergedEq
              (by rw [bindings_lookup_cons, ite_eq_right same]; exact leftBound) rightBound
        | some prior =>
            rw [found] at mergedEq
            obtain ⟨priorKey, existing⟩ := prior
            by_cases agree : equivalent existing value = true
            · simp only [agree, ite_true, Option.bind_eq_bind, Option.bind_some] at mergedEq
              exact agree_of_mergeBindingsWith_eq_some (left := left) mergedEq leftBound rightBound
            · simp [agree] at mergedEq

/-! ## An occurrence captures the contextual value of what it reads -/

/-- **A metavariable's binding occurrence receives distinct local binders**: the arguments it receives there, under
its capture binders, are a variable spine. -/
def BindingSpine (rule : RewriteRule) (spec : RuleBindingSpec) (name : String) : Prop :=
  ∀ binding, bindingArguments? rule spec ((captureDepth name 0 rule.left).getD 0) name = some binding →
    (variableSpine? ((captureDepth name 0 rule.left).getD 0) binding).isSome

/-- **An instance substitutes the occurrence's arguments into the body**, one argument per dependency. -/
theorem instantiateValue?_eq_some {value : ContextualValue} {ambient depth : Nat} {arguments : List Pattern}
    {result : Pattern} (instantiated : instantiateValue? value ambient depth arguments = some result) :
    arguments.length = value.dependencies.length ∧
      ContextSubstitution.substitute (occurrenceAssignment value.dependencies.length depth arguments) value.body =
        result := by
  unfold instantiateValue? at instantiated
  split at instantiated
  · cases instantiated
  split at instantiated
  · cases instantiated
  rename_i lengths
  split at instantiated
  · cases instantiated
  split at instantiated
  · cases instantiated
  dsimp only at instantiated
  split at instantiated
  · cases instantiated
    exact ⟨by simpa using lengths, rfl⟩
  · cases instantiated

/-- **An occurrence captures the contextual value of what it reads**: when the binding occurrence of `name` receives
distinct local binders, an occurrence of `name` reading `read` from a subterm that fits the ambient context captures
there the contextual value of `read`, which exists. -/
theorem captureWith?_of_declaredReading (compare : String → Pattern → Pattern → Bool) {rule : RewriteRule}
    {spec : RuleBindingSpec} {ambient depth : Nat} {name : String} {path : List Nat} {value read : Pattern}
    (assignment : Assignment) (spine : BindingSpine rule spec name)
    (reads : declaredReading rule spec name path depth value = some read)
    (fits : value.isWellScopedAt (depth + ambient) = true) :
    (contextualValue? rule spec rule.left ambient name read).isSome ∧
      captureWith? compare rule spec ambient depth .left path assignment name value =
        (contextualValue? rule spec rule.left ambient name read).bind (assignWith compare assignment name) := by
  simp only [declaredReading, Option.bind_eq_bind, Option.bind_eq_some_iff] at reads
  obtain ⟨dependencies, declared, arguments, supplied, contextual, recovered, binding, bound, instantiated⟩ := reads
  obtain ⟨indices, spineIs⟩ := Option.isSome_iff_exists.mp (spine binding bound)
  have reach : value.looseBVarRange - depth ≤ ambient := by
    have := (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mp fits
    omega
  have captured := recoverValue?_weaken recovered reach
  obtain ⟨contextualIs, bodyScoped, -, -⟩ := recoverValue?_instance recovered
  rw [contextualIs] at instantiated
  have readScoped := instantiateValue?_scoped _ _ _ _ _ instantiated
  obtain ⟨lengths, readIs⟩ := instantiateValue?_eq_some instantiated
  dsimp only at lengths readIs readScoped
  have arity : indices.length = dependencies.length := by
    rw [← lengths, (variableSpine?_arguments spineIs).1, List.length_map]
  have atBinding := recoverValue?_substitute (ambient := ambient) spineIs arity (body := contextual.body)
    (ScopedPattern.isWellScopedAt_mono bodyScoped (by omega))
  rw [readIs] at atBinding
  have readFits : read.looseBVarRange - (captureDepth name 0 rule.left).getD 0 ≤ ambient := by
    have := (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mp readScoped
    omega
  have contextualRead : contextualValue? rule spec rule.left ambient name read =
      some ⟨dependencies, ambient, contextual.body⟩ := by
    rw [contextualValue?_eq_recoverValue? readFits]
    simp only [declared, bound, atBinding, Option.bind_some]
  refine ⟨by simp [contextualRead], ?_⟩
  simp only [captureWith?, declared, supplied, captured, contextualRead, Option.bind_eq_bind, Option.bind_some]

/-! ## What a reference match reads -/

mutual
/-- **A reference match reads every occurrence**: each occurrence of a matched pattern reads a value from some
subterm. -/
theorem exists_read_of_mem_matchPatternReading (equivalent : Pattern → Pattern → Bool)
    (reading : OccurrenceReading) (capture : String → Nat) (site : RulePatternSite) :
    ∀ (pattern term : Pattern) (path : List Nat) (depth : Nat) (bindings : Bindings),
      bindings ∈ matchPatternReading equivalent reading path depth pattern term →
      ∀ entry ∈ spineOccurrences capture site path depth pattern,
        ∃ met, (reading entry.occurrence.name entry.occurrence.path entry.depth met).isSome
  | .fvar name, term, path, depth, bindings, matched, entry, inside => by
      simp only [spineOccurrences, List.mem_singleton] at inside
      subst inside
      simp only [matchPatternReading, readBinding] at matched
      cases reads : reading name path depth term with
      | none => simp [reads] at matched
      | some _ => exact ⟨term, by simp [reads]⟩
  | .bvar _, _, _, _, _, _, entry, inside => by simp [spineOccurrences] at inside
  | .apply _ patterns, term, path, depth, bindings, matched, entry, inside => by
      cases term
      case apply actualLabel targets =>
        simp [matchPatternReading] at matched
        exact exists_read_of_mem_matchArgsReading equivalent reading capture site patterns targets path depth 0
          bindings matched.2 entry (by simpa [spineOccurrences] using inside)
      all_goals simp [matchPatternReading] at matched
  | .lambda _ body, term, path, depth, bindings, matched, entry, inside => by
      cases term
      case lambda actualBinder targetBody =>
        simp only [matchPatternReading] at matched
        exact exists_read_of_mem_matchPatternReading equivalent reading capture site body targetBody _ _ bindings
          matched entry (by simpa [spineOccurrences] using inside)
      all_goals simp [matchPatternReading] at matched
  | .multiLambda arity _ body, term, path, depth, bindings, matched, entry, inside => by
      cases term
      case multiLambda actualArity actualBinders targetBody =>
        simp [matchPatternReading] at matched
        exact exists_read_of_mem_matchPatternReading equivalent reading capture site body targetBody _ _ bindings
          matched.2 entry (by simpa [spineOccurrences] using inside)
      all_goals simp [matchPatternReading] at matched
  | .subst body replacement, term, path, depth, bindings, matched, entry, inside => by
      cases term
      case subst targetBody targetReplacement =>
        simp only [matchPatternReading, List.mem_flatMap, List.mem_filterMap] at matched
        obtain ⟨first, firstMatched, second, secondMatched, -⟩ := matched
        simp only [spineOccurrences, List.mem_append] at inside
        rcases inside with inBody | inReplacement
        · exact exists_read_of_mem_matchPatternReading equivalent reading capture site body targetBody _ _ first
            firstMatched entry inBody
        · exact exists_read_of_mem_matchPatternReading equivalent reading capture site replacement targetReplacement
            _ _ second secondMatched entry inReplacement
      all_goals simp [matchPatternReading] at matched
  | .collection kind patterns rest, term, path, depth, bindings, matched, entry, inside => by
      cases term
      case collection actualKind targets actualRest =>
        simp only [spineOccurrences, List.mem_append] at inside
        by_cases vector : kind = .vec
        · subst vector
          cases rest with
          | none =>
              simp [matchPatternReading] at matched
              simp only [Option.toList_none, List.map_nil, List.not_mem_nil, or_false] at inside
              exact exists_read_of_mem_matchArgsReading equivalent reading capture site patterns targets path depth 0
                bindings matched.2 entry inside
          | some name =>
              simp [matchPatternReading] at matched
              obtain ⟨-, first, firstMatched, restRead⟩ := matched
              rcases inside with inElements | inRest
              · exact exists_read_of_mem_matchArgsReading equivalent reading capture site patterns _ path depth 0
                  first firstMatched entry inElements
              · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at inRest
                subst inRest
                obtain ⟨read, reads, -⟩ := Option.bind_eq_some_iff.mp restRead
                exact ⟨_, Option.isSome_iff_exists.mpr ⟨read, reads⟩⟩
        · have bagMatched : kind = actualKind ∧ bindings ∈ matchBagReading equivalent reading path depth 0 patterns
              rest kind targets := by
            cases rest <;> simpa [matchPatternReading, vector] using matched
          exact exists_read_of_mem_matchBagReading equivalent reading capture site patterns rest kind targets path
            depth 0 bindings bagMatched.2 entry (by simpa using inside)
      all_goals simp [matchPatternReading] at matched
termination_by pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

/-- A reference match of a row reads every occurrence, the `index`-th pattern at child address `index`. -/
theorem exists_read_of_mem_matchArgsReading (equivalent : Pattern → Pattern → Bool)
    (reading : OccurrenceReading) (capture : String → Nat) (site : RulePatternSite) :
    ∀ (patterns terms : List Pattern) (path : List Nat) (depth index : Nat) (bindings : Bindings),
      bindings ∈ matchArgsReading equivalent reading path depth index patterns terms →
      ∀ entry ∈ spineOccurrencesList capture site path depth index patterns,
        ∃ met, (reading entry.occurrence.name entry.occurrence.path entry.depth met).isSome
  | [], _, _, _, _, _, _, entry, inside => by simp [spineOccurrencesList] at inside
  | _ :: _, [], _, _, _, _, matched, _, _ => by simp [matchArgsReading] at matched
  | pattern :: patterns, term :: terms, path, depth, index, bindings, matched, entry, inside => by
      simp only [matchArgsReading, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨first, firstMatched, second, secondMatched, -⟩ := matched
      simp only [spineOccurrencesList, List.mem_append] at inside
      rcases inside with here | later
      · exact exists_read_of_mem_matchPatternReading equivalent reading capture site pattern term _ _ first
          firstMatched entry here
      · exact exists_read_of_mem_matchArgsReading equivalent reading capture site patterns terms path depth
          (index + 1) second secondMatched entry later
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec

/-- A reference match of a bag reads every occurrence, its rest at the child address after its elements. -/
theorem exists_read_of_mem_matchBagReading (equivalent : Pattern → Pattern → Bool)
    (reading : OccurrenceReading) (capture : String → Nat) (site : RulePatternSite) :
    ∀ (patterns : List Pattern) (rest : Option String) (kind : CollType) (terms : List Pattern) (path : List Nat)
      (depth index : Nat) (bindings : Bindings),
      bindings ∈ matchBagReading equivalent reading path depth index patterns rest kind terms →
      ∀ entry ∈ spineOccurrencesList capture site path depth index patterns ++ rest.toList.map fun name =>
          (⟨⟨name, site, path ++ [index + patterns.length], captureSpine (capture name) depth⟩, depth, some kind⟩ :
            SpineOccurrence),
        ∃ met, (reading entry.occurrence.name entry.occurrence.path entry.depth met).isSome
  | [], none, _, _, _, _, _, _, _, entry, inside => by simp [spineOccurrencesList] at inside
  | [], some name, kind, terms, path, depth, index, bindings, matched, entry, inside => by
      simp [spineOccurrencesList] at inside
      subst inside
      simp only [matchBagReading, readBinding] at matched
      cases reads : reading name (path ++ [index]) depth (.collection kind terms none) with
      | none => simp [reads] at matched
      | some _ => exact ⟨.collection kind terms none, by simp only [reads, Option.isSome_some]⟩
  | pattern :: patterns, rest, kind, terms, path, depth, index, bindings, matched, entry, inside => by
      simp only [matchBagReading, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨⟨term, selected⟩, -, first, firstMatched, second, secondMatched, -⟩ := matched
      simp only [spineOccurrencesList, List.mem_append, List.length_cons,
        show index + (patterns.length + 1) = index + 1 + patterns.length by omega] at inside
      rcases inside with (here | later) | inRest
      · exact exists_read_of_mem_matchPatternReading equivalent reading capture site pattern term _ _ first
          firstMatched entry here
      · exact exists_read_of_mem_matchBagReading equivalent reading capture site patterns rest kind _ path depth
          (index + 1) second secondMatched entry (List.mem_append_left _ later)
      · exact exists_read_of_mem_matchBagReading equivalent reading capture site patterns rest kind _ path depth
          (index + 1) second secondMatched entry (List.mem_append_right _ inRest)
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec
end

mutual
/-- **A reference match binds what an occurrence reads**: each value it binds is read at some occurrence, from a
subterm fitting the binders there and `scope` more, when the matched term fits its binders and `scope` more. -/
theorem exists_occurrence_of_lookup (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading)
    (scope : Nat) :
    ∀ (pattern term : Pattern) (path : List Nat) (depth : Nat) (bindings : Bindings),
      bindings ∈ matchPatternReading equivalent reading path depth pattern term →
      term.isWellScopedAt (depth + scope) = true →
      ∀ name value, bindings.lookup name = some value →
        ∃ occurrencePath occurrenceDepth met, met.isWellScopedAt (occurrenceDepth + scope) = true ∧
          reading name occurrencePath occurrenceDepth met = some value
  | .fvar other, term, path, depth, bindings, matched, fits, name, value, bound => by
      simp only [matchPatternReading, readBinding] at matched
      cases reads : reading other path depth term with
      | none => simp [reads] at matched
      | some read =>
          simp only [reads, Option.map_some, Option.toList_some, List.mem_singleton] at matched
          subst matched
          obtain ⟨rfl, rfl⟩ := bindings_lookup_singleton.mp bound
          exact ⟨path, depth, term, fits, reads⟩
  | .bvar _, term, _, _, bindings, matched, _, name, value, bound => by
      cases term <;> simp [matchPatternReading] at matched
      obtain ⟨-, rfl⟩ := matched
      simp [Bindings.lookup] at bound
  | .apply _ patterns, term, path, depth, bindings, matched, fits, name, value, bound => by
      cases term
      case apply actualLabel targets =>
        simp [matchPatternReading] at matched
        simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff] at fits
        exact exists_occurrence_of_lookup_matchArgsReading equivalent reading scope patterns targets path depth 0
          bindings matched.2 fits name value bound
      all_goals simp [matchPatternReading] at matched
  | .lambda _ body, term, path, depth, bindings, matched, fits, name, value, bound => by
      cases term
      case lambda actualBinder targetBody =>
        simp only [matchPatternReading] at matched
        simp only [Pattern.isWellScopedAt] at fits
        exact exists_occurrence_of_lookup equivalent reading scope body targetBody _ _ bindings matched
          (by rwa [Nat.add_right_comm]) name value bound
      all_goals simp [matchPatternReading] at matched
  | .multiLambda arity _ body, term, path, depth, bindings, matched, fits, name, value, bound => by
      cases term
      case multiLambda actualArity actualBinders targetBody =>
        simp [matchPatternReading] at matched
        obtain ⟨rfl, matched⟩ := matched
        simp only [Pattern.isWellScopedAt] at fits
        exact exists_occurrence_of_lookup equivalent reading scope body targetBody _ _ bindings matched
          (by rwa [Nat.add_right_comm]) name value bound
      all_goals simp [matchPatternReading] at matched
  | .subst body replacement, term, path, depth, bindings, matched, fits, name, value, bound => by
      cases term
      case subst targetBody targetReplacement =>
        simp only [matchPatternReading, List.mem_flatMap, List.mem_filterMap] at matched
        obtain ⟨first, firstMatched, second, secondMatched, merged⟩ := matched
        simp only [Pattern.isWellScopedAt, Bool.and_eq_true] at fits
        rw [lookup_of_mergeBindingsWith_eq_some merged] at bound
        cases firstBound : first.lookup name with
        | some firstValue =>
            rw [firstBound, Option.some_or] at bound
            cases bound
            exact exists_occurrence_of_lookup equivalent reading scope body targetBody _ _ first firstMatched
              (by rw [Nat.add_right_comm]; exact fits.1) name _ firstBound
        | none =>
            rw [firstBound, Option.none_or] at bound
            exact exists_occurrence_of_lookup equivalent reading scope replacement targetReplacement _ _ second
              secondMatched fits.2 name value bound
      all_goals simp [matchPatternReading] at matched
  | .collection kind patterns rest, term, path, depth, bindings, matched, fits, name, value, bound => by
      cases term
      case collection actualKind targets actualRest =>
        simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff] at fits
        by_cases vector : kind = .vec
        · subst vector
          cases rest with
          | none =>
              simp [matchPatternReading] at matched
              exact exists_occurrence_of_lookup_matchArgsReading equivalent reading scope patterns targets path depth 0
                bindings matched.2 fits name value bound
          | some restName =>
              simp [matchPatternReading] at matched
              obtain ⟨-, first, firstMatched, restMerged⟩ := matched
              obtain ⟨read, reads, merged⟩ := Option.bind_eq_some_iff.mp restMerged
              rw [lookup_of_mergeBindingsWith_eq_some merged] at bound
              cases firstBound : first.lookup name with
              | some firstValue =>
                  rw [firstBound, Option.some_or] at bound
                  cases bound
                  exact exists_occurrence_of_lookup_matchArgsReading equivalent reading scope patterns _ path depth 0
                    first firstMatched (fun target inside => fits target (List.mem_of_mem_take inside)) name _
                    firstBound
              | none =>
                  rw [firstBound, Option.none_or] at bound
                  obtain ⟨rfl, rfl⟩ := bindings_lookup_singleton.mp bound
                  refine ⟨_, depth, _, ?_, reads⟩
                  simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff]
                  exact fun target inside => fits target (List.mem_of_mem_drop inside)
        · have bagMatched : kind = actualKind ∧ bindings ∈ matchBagReading equivalent reading path depth 0 patterns
              rest kind targets := by
            cases rest <;> simpa [matchPatternReading, vector] using matched
          exact exists_occurrence_of_lookup_matchBagReading equivalent reading scope patterns rest kind targets path
            depth 0 bindings bagMatched.2 fits name value bound
      all_goals simp [matchPatternReading] at matched
termination_by pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

/-- A reference match of a row binds what an occurrence reads. -/
theorem exists_occurrence_of_lookup_matchArgsReading (equivalent : Pattern → Pattern → Bool)
    (reading : OccurrenceReading) (scope : Nat) :
    ∀ (patterns terms : List Pattern) (path : List Nat) (depth index : Nat) (bindings : Bindings),
      bindings ∈ matchArgsReading equivalent reading path depth index patterns terms →
      (∀ term ∈ terms, term.isWellScopedAt (depth + scope) = true) →
      ∀ name value, bindings.lookup name = some value →
        ∃ occurrencePath occurrenceDepth met, met.isWellScopedAt (occurrenceDepth + scope) = true ∧
          reading name occurrencePath occurrenceDepth met = some value
  | [], [], _, _, _, bindings, matched, _, name, value, bound => by
      simp only [matchArgsReading, List.mem_singleton] at matched
      subst matched
      simp [Bindings.lookup] at bound
  | [], _ :: _, _, _, _, _, matched, _, _, _, _ => by simp [matchArgsReading] at matched
  | _ :: _, [], _, _, _, _, matched, _, _, _, _ => by simp [matchArgsReading] at matched
  | pattern :: patterns, term :: terms, path, depth, index, bindings, matched, fits, name, value, bound => by
      simp only [matchArgsReading, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨first, firstMatched, second, secondMatched, merged⟩ := matched
      rw [lookup_of_mergeBindingsWith_eq_some merged] at bound
      cases firstBound : first.lookup name with
      | some firstValue =>
          rw [firstBound, Option.some_or] at bound
          cases bound
          exact exists_occurrence_of_lookup equivalent reading scope pattern term _ _ first firstMatched
            (fits term List.mem_cons_self) name _ firstBound
      | none =>
          rw [firstBound, Option.none_or] at bound
          exact exists_occurrence_of_lookup_matchArgsReading equivalent reading scope patterns terms path depth
            (index + 1) second secondMatched (fun other inside => fits other (List.mem_cons_of_mem _ inside)) name
            value bound
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec

/-- A reference match of a bag binds what an occurrence reads. -/
theorem exists_occurrence_of_lookup_matchBagReading (equivalent : Pattern → Pattern → Bool)
    (reading : OccurrenceReading) (scope : Nat) :
    ∀ (patterns : List Pattern) (rest : Option String) (kind : CollType) (terms : List Pattern) (path : List Nat)
      (depth index : Nat) (bindings : Bindings),
      bindings ∈ matchBagReading equivalent reading path depth index patterns rest kind terms →
      (∀ term ∈ terms, term.isWellScopedAt (depth + scope) = true) →
      ∀ name value, bindings.lookup name = some value →
        ∃ occurrencePath occurrenceDepth met, met.isWellScopedAt (occurrenceDepth + scope) = true ∧
          reading name occurrencePath occurrenceDepth met = some value
  | [], none, _, terms, _, _, _, bindings, matched, _, name, value, bound => by
      simp [matchBagReading] at matched
      obtain ⟨-, rfl⟩ := matched
      simp [Bindings.lookup] at bound
  | [], some restName, kind, terms, path, depth, index, bindings, matched, fits, name, value, bound => by
      simp only [matchBagReading, readBinding] at matched
      cases reads : reading restName (path ++ [index]) depth (.collection kind terms none) with
      | none => simp [reads] at matched
      | some read =>
          simp only [reads, Option.map_some, Option.toList_some, List.mem_singleton] at matched
          subst matched
          obtain ⟨rfl, rfl⟩ := bindings_lookup_singleton.mp bound
          refine ⟨_, depth, _, ?_, reads⟩
          simpa only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff] using fits
  | pattern :: patterns, rest, kind, terms, path, depth, index, bindings, matched, fits, name, value, bound => by
      simp only [matchBagReading, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨⟨term, selected⟩, chosen, first, firstMatched, second, secondMatched, merged⟩ := matched
      rw [lookup_of_mergeBindingsWith_eq_some merged] at bound
      cases firstBound : first.lookup name with
      | some firstValue =>
          rw [firstBound, Option.some_or] at bound
          cases bound
          exact exists_occurrence_of_lookup equivalent reading scope pattern term _ _ first firstMatched
            (fits term (List.fst_mem_of_mem_zipIdx chosen)) name _ firstBound
      | none =>
          rw [firstBound, Option.none_or] at bound
          exact exists_occurrence_of_lookup_matchBagReading equivalent reading scope patterns rest kind _ path depth
            (index + 1) second secondMatched (fun other inside => fits other (List.mem_of_mem_eraseIdx inside)) name
            value bound
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec
end

/-- **A reference match through the declared reading gives each binding occurrence distinct local binders**: it
reads the binding occurrence, whose arguments therefore recover a value. -/
theorem bindingSpine_of_matchPatternReading {equivalent : Pattern → Pattern → Bool} {rule : RewriteRule}
    {spec : RuleBindingSpec} {source : Pattern} {bindings : Bindings}
    (matched : bindings ∈ matchPatternReading equivalent (declaredReading rule spec) [] 0 rule.left source)
    (name : String) : BindingSpine rule spec name := by
  intro binding bound
  cases found : firstOccurrence? name rule.left with
  | none =>
      simp only [bindingArguments?, found, Option.some.injEq] at bound
      subst bound
      simp [variableSpine?_captureSpine]
  | some path =>
      obtain ⟨entry, inside, named, address, captured⟩ :=
        firstOccurrence?_entry (fun _ => 0) .left name [] 0 rule.left found
      obtain ⟨met, reads⟩ := exists_read_of_mem_matchPatternReading equivalent (declaredReading rule spec)
        (fun _ => 0) .left rule.left source [] 0 bindings matched entry inside
      rw [named, address, List.nil_append] at reads
      obtain ⟨read, reads⟩ := Option.isSome_iff_exists.mp reads
      simp only [declaredReading, Option.bind_eq_bind, Option.bind_eq_some_iff] at reads
      obtain ⟨dependencies, -, arguments, supplied, contextual, recovered, -⟩ := reads
      obtain ⟨-, -, ⟨indices, spineIs, -⟩, -⟩ := recoverValue?_instance recovered
      simp only [bindingArguments?, found, supplied, Option.some.injEq] at bound
      subst bound
      simp [captured, spineIs]

/-! ## Scoped steps that reproduce reference bindings -/

/-- **A scoped matching step reproduces reference bindings.** From every assignment holding, for each name `bindings`
binds, nothing or the contextual value of its binding, `step` reaches an assignment holding the contextual value of
each binding and agreeing with the start on every name `bindings` leaves unbound. -/
def Simulates (rule : RewriteRule) (spec : RuleBindingSpec) (ambient : Nat) (bindings : Bindings)
    (step : Assignment → List Assignment) : Prop :=
  ∀ assignment : Assignment,
    (∀ name value, bindings.lookup name = some value →
      lookup assignment name = none ∨ lookup assignment name = contextualValue? rule spec rule.left ambient name value) →
    ∃ extended ∈ step assignment,
      (∀ name value, bindings.lookup name = some value →
        lookup extended name = contextualValue? rule spec rule.left ambient name value) ∧
      ∀ name, bindings.lookup name = none → lookup extended name = lookup assignment name

section Simulation

variable {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat}

/-- A step with more results reproduces what a smaller one does. -/
theorem Simulates.mono {bindings : Bindings} {step larger : Assignment → List Assignment}
    (simulates : Simulates rule spec ambient bindings step)
    (within : ∀ assignment, ∀ extended ∈ step assignment, extended ∈ larger assignment) :
    Simulates rule spec ambient bindings larger := by
  intro assignment start
  obtain ⟨extended, member, reads, frame⟩ := simulates assignment start
  exact ⟨extended, within assignment extended member, reads, frame⟩

/-- **Steps compose along a merge**: running the second step from every result of the first reproduces the merge of
the bindings each reproduces, whether or not the two share names. -/
theorem Simulates.seq {first second bindings : Bindings} {firstStep secondStep : Assignment → List Assignment}
    (merged : mergeBindingsWith (· == ·) first second = some bindings)
    (firstSimulates : Simulates rule spec ambient first firstStep)
    (secondSimulates : Simulates rule spec ambient second secondStep) :
    Simulates rule spec ambient bindings fun assignment => (firstStep assignment).flatMap secondStep := by
  intro assignment start
  have lookups := lookup_of_mergeBindingsWith_eq_some merged
  have agree : ∀ {name : String} {firstValue secondValue : Pattern}, first.lookup name = some firstValue →
      second.lookup name = some secondValue → firstValue = secondValue := fun firstBound secondBound =>
    beq_iff_eq.mp (agree_of_mergeBindingsWith_eq_some merged firstBound secondBound)
  have fromSecond : ∀ {name : String} {value : Pattern}, second.lookup name = some value →
      bindings.lookup name = some value := by
    intro name value secondBound
    rw [lookups]
    cases firstBound : first.lookup name with
    | none => simpa using secondBound
    | some firstValue => rw [agree firstBound secondBound]; rfl
  obtain ⟨found, foundMember, firstReads, firstFrame⟩ := firstSimulates assignment fun name value firstBound =>
    start name value (by rw [lookups, firstBound]; rfl)
  obtain ⟨extended, extendedMember, secondReads, secondFrame⟩ := secondSimulates found fun name value secondBound => by
    cases firstBound : first.lookup name with
    | none =>
        rw [firstFrame name firstBound]
        exact start name value (fromSecond secondBound)
    | some firstValue =>
        rw [firstReads name firstValue firstBound, agree firstBound secondBound]
        exact .inr rfl
  refine ⟨extended, List.mem_flatMap.mpr ⟨found, foundMember, extendedMember⟩, ?_, ?_⟩
  · intro name value bound
    cases secondBound : second.lookup name with
    | some secondValue =>
        rw [fromSecond secondBound] at bound
        cases bound
        exact secondReads name _ secondBound
    | none =>
        rw [lookups, secondBound, Option.or_none] at bound
        rw [secondFrame name secondBound]
        exact firstReads name value bound
  · intro name unbound
    rw [lookups, Option.or_eq_none_iff] at unbound
    rw [secondFrame name unbound.2, firstFrame name unbound.1]

/-- **A capture at an occurrence reproduces its reading**, under every comparison of repeated bodies that accepts
equal ones. -/
theorem simulates_captureWith? {compare : String → Pattern → Pattern → Bool}
    (reflexive : ∀ name body, compare name body body = true) {name : String} {path : List Nat} {depth : Nat}
    {value read : Pattern} (spine : BindingSpine rule spec name)
    (reads : declaredReading rule spec name path depth value = some read)
    (fits : value.isWellScopedAt (depth + ambient) = true) :
    Simulates rule spec ambient [(name, read)] fun assignment =>
      (captureWith? compare rule spec ambient depth .left path assignment name value).toList := by
  intro assignment start
  obtain ⟨readHasValue, captured⟩ := captureWith?_of_declaredReading compare assignment spine reads fits
  obtain ⟨contextual, contextualIs⟩ := Option.isSome_iff_exists.mp readHasValue
  have bound : Bindings.lookup [(name, read)] name = some read := bindings_lookup_singleton.mpr ⟨rfl, rfl⟩
  have unboundOther : ∀ {other : String}, Bindings.lookup [(name, read)] other = none → name ≠ other := by
    intro other unbound same
    subst same
    rw [bound] at unbound
    cases unbound
  rcases start name read bound with fresh | held
  · refine ⟨(name, contextual) :: assignment, ?_, ?_, ?_⟩
    · simp [captured, contextualIs, assignWith, fresh]
    · intro other value found
      obtain ⟨rfl, rfl⟩ := bindings_lookup_singleton.mp found
      simp [lookup, contextualIs]
    · intro other unbound
      simp [lookup, unboundOther unbound]
  · rw [contextualIs] at held
    refine ⟨assignment, ?_, ?_, fun _ _ => rfl⟩
    · simp [captured, contextualIs, assignWith, held, reflexive]
    · intro other value found
      obtain ⟨rfl, rfl⟩ := bindings_lookup_singleton.mp found
      rw [held, contextualIs]

/-! ## The reference match is a scoped match -/

mutual
/-- **A reference match is a scoped match**: at child address `path` under `depth` binders, against a term whose
collections carry no rest and that fits the ambient context, the scoped matcher reproduces every reference match of a
declared rule's pattern, when the rule's binding occurrences receive distinct local binders. -/
theorem simulates_matchPatternReading {compare : String → Pattern → Pattern → Bool}
    (reflexive : ∀ name body, compare name body body = true) (spine : ∀ name, BindingSpine rule spec name) :
    ∀ (pattern term : Pattern) (path : List Nat) (depth : Nat) (bindings : Bindings),
      bindings ∈ matchPatternReading (· == ·) (declaredReading rule spec) path depth pattern term →
      term.restFree = true → term.isWellScopedAt (depth + ambient) = true →
      Simulates rule spec ambient bindings fun assignment =>
        matchAtWith compare rule spec ambient .left path depth assignment pattern term
  | .fvar name, term, path, depth, bindings, matched, _, fits => by
      simp only [matchPatternReading, readBinding] at matched
      cases reads : declaredReading rule spec name path depth term with
      | none => simp [reads] at matched
      | some read =>
          simp only [reads, Option.map_some, Option.toList_some, List.mem_singleton] at matched
          subst matched
          exact (simulates_captureWith? reflexive (spine name) reads fits).mono fun _ _ member => by
            simpa only [matchAtWith] using member
  | .bvar expected, term, path, depth, bindings, matched, _, _ => by
      cases term
      case bvar actual =>
        simp [matchPatternReading] at matched
        obtain ⟨rfl, rfl⟩ := matched
        intro assignment _
        exact ⟨assignment, by simp [matchAtWith], by simp [Bindings.lookup], fun _ _ => rfl⟩
      all_goals simp [matchPatternReading] at matched
  | .apply label patterns, term, path, depth, bindings, matched, restFree, fits => by
      cases term
      case apply actualLabel targets =>
        simp [matchPatternReading] at matched
        obtain ⟨⟨rfl, -⟩, matched⟩ := matched
        simp only [Pattern.restFree, Pattern.restFreeList_iff] at restFree
        simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff] at fits
        exact (simulates_matchArgsReading reflexive spine patterns targets path depth 0 bindings matched restFree
          fits).mono fun _ _ member => by simpa [matchAtWith] using member
      all_goals simp [matchPatternReading] at matched
  | .lambda binder body, term, path, depth, bindings, matched, restFree, fits => by
      cases term
      case lambda actualBinder targetBody =>
        simp only [matchPatternReading] at matched
        simp only [Pattern.restFree] at restFree
        simp only [Pattern.isWellScopedAt] at fits
        exact (simulates_matchPatternReading reflexive spine body targetBody (path ++ [0]) (depth + 1) bindings
          matched restFree (by rwa [Nat.add_right_comm])).mono fun _ _ member => by
            simpa only [matchAtWith] using member
      all_goals simp [matchPatternReading] at matched
  | .multiLambda arity binders body, term, path, depth, bindings, matched, restFree, fits => by
      cases term
      case multiLambda actualArity actualBinders targetBody =>
        simp [matchPatternReading] at matched
        obtain ⟨rfl, matched⟩ := matched
        simp only [Pattern.restFree] at restFree
        simp only [Pattern.isWellScopedAt] at fits
        exact (simulates_matchPatternReading reflexive spine body targetBody (path ++ [0]) (depth + arity) bindings
          matched restFree (by rwa [Nat.add_right_comm])).mono fun _ _ member => by
            simpa [matchAtWith] using member
      all_goals simp [matchPatternReading] at matched
  | .subst body replacement, term, path, depth, bindings, matched, restFree, fits => by
      cases term
      case subst targetBody targetReplacement =>
        simp only [matchPatternReading, List.mem_flatMap, List.mem_filterMap] at matched
        obtain ⟨first, firstMatched, second, secondMatched, merged⟩ := matched
        simp only [Pattern.restFree, Bool.and_eq_true] at restFree
        simp only [Pattern.isWellScopedAt, Bool.and_eq_true] at fits
        exact (Simulates.seq merged
          (simulates_matchPatternReading reflexive spine body targetBody (path ++ [0]) (depth + 1) first
            firstMatched restFree.1 (by rw [Nat.add_right_comm]; exact fits.1))
          (simulates_matchPatternReading reflexive spine replacement targetReplacement (path ++ [1]) depth second
            secondMatched restFree.2 fits.2)).mono
          fun _ _ member => by simpa only [matchAtWith] using member
      all_goals simp [matchPatternReading] at matched
  | .collection kind patterns rest, term, path, depth, bindings, matched, restFree, fits => by
      cases term
      case collection actualKind targets actualRest =>
        simp only [Pattern.restFree, Bool.and_eq_true, Pattern.restFreeList_iff, Option.isNone_iff_eq_none]
          at restFree
        obtain ⟨rfl, elementsFree⟩ := restFree
        simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff] at fits
        by_cases vector : kind = .vec
        · subst vector
          cases rest with
          | none =>
              simp [matchPatternReading] at matched
              obtain ⟨rfl, matched⟩ := matched
              exact (simulates_matchArgsReading reflexive spine patterns targets path depth 0 bindings matched
                elementsFree fits).mono fun _ _ member => by simpa [matchAtWith] using member
          | some name =>
              simp [matchPatternReading] at matched
              obtain ⟨rfl, first, firstMatched, restMerged⟩ := matched
              obtain ⟨read, reads, merged⟩ := Option.bind_eq_some_iff.mp restMerged
              exact (Simulates.seq merged
                (simulates_matchArgsReading reflexive spine patterns (targets.take patterns.length) path depth 0
                  first firstMatched (fun target inside => elementsFree target (List.mem_of_mem_take inside))
                  fun target inside => fits target (List.mem_of_mem_take inside))
                (simulates_captureWith? reflexive (spine name) reads (by
                  simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff]
                  exact fun target inside => fits target (List.mem_of_mem_drop inside)))).mono
                fun _ _ member => by
                  simpa [matchAtWith, List.filterMap_eq_flatMap_toList, captureRestWith?] using member
        · have bagMatched : kind = actualKind ∧ bindings ∈ matchBagReading (· == ·) (declaredReading rule spec) path
              depth 0 patterns rest kind targets := by
            cases rest <;> simpa [matchPatternReading, vector] using matched
          obtain ⟨rfl, bagMatched⟩ := bagMatched
          exact (simulates_matchBagReading reflexive spine patterns rest kind targets path depth 0 bindings
            bagMatched elementsFree fits).mono fun _ _ member => by
              cases rest <;> simpa [matchAtWith, vector] using member
      all_goals simp [matchPatternReading] at matched
termination_by pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

/-- **A reference match of a row is a scoped match**, the `index`-th pattern at child address `index`. -/
theorem simulates_matchArgsReading {compare : String → Pattern → Pattern → Bool}
    (reflexive : ∀ name body, compare name body body = true) (spine : ∀ name, BindingSpine rule spec name) :
    ∀ (patterns terms : List Pattern) (path : List Nat) (depth index : Nat) (bindings : Bindings),
      bindings ∈ matchArgsReading (· == ·) (declaredReading rule spec) path depth index patterns terms →
      (∀ term ∈ terms, term.restFree = true) → (∀ term ∈ terms, term.isWellScopedAt (depth + ambient) = true) →
      Simulates rule spec ambient bindings fun assignment =>
        matchArgsAtWith compare rule spec ambient .left path depth assignment index patterns terms
  | [], [], path, depth, index, bindings, matched, _, _ => by
      simp only [matchArgsReading, List.mem_singleton] at matched
      subst matched
      intro assignment _
      exact ⟨assignment, by simp [matchArgsAtWith], by simp [Bindings.lookup], fun _ _ => rfl⟩
  | [], _ :: _, _, _, _, _, matched, _, _ => by simp [matchArgsReading] at matched
  | _ :: _, [], _, _, _, _, matched, _, _ => by simp [matchArgsReading] at matched
  | pattern :: patterns, term :: terms, path, depth, index, bindings, matched, restFree, fits => by
      simp only [matchArgsReading, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨first, firstMatched, second, secondMatched, merged⟩ := matched
      exact (Simulates.seq merged
        (simulates_matchPatternReading reflexive spine pattern term (path ++ [index]) depth first firstMatched
          (restFree term List.mem_cons_self) (fits term List.mem_cons_self))
        (simulates_matchArgsReading reflexive spine patterns terms path depth (index + 1) second secondMatched
          (fun other inside => restFree other (List.mem_cons_of_mem _ inside))
          fun other inside => fits other (List.mem_cons_of_mem _ inside))).mono
        fun _ _ member => by simpa only [matchArgsAtWith] using member
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec

/-- **A reference match of a bag is a scoped match**: both matchers choose the elements in one order, and bind the
remaining elements to the rest at the child address after the explicit elements. -/
theorem simulates_matchBagReading {compare : String → Pattern → Pattern → Bool}
    (reflexive : ∀ name body, compare name body body = true) (spine : ∀ name, BindingSpine rule spec name) :
    ∀ (patterns : List Pattern) (rest : Option String) (kind : CollType) (terms : List Pattern) (path : List Nat)
      (depth index : Nat) (bindings : Bindings),
      bindings ∈ matchBagReading (· == ·) (declaredReading rule spec) path depth index patterns rest kind terms →
      (∀ term ∈ terms, term.restFree = true) → (∀ term ∈ terms, term.isWellScopedAt (depth + ambient) = true) →
      Simulates rule spec ambient bindings fun assignment =>
        matchBagAtWith compare rule spec ambient .left path depth assignment index patterns rest kind terms
  | [], none, kind, terms, path, depth, index, bindings, matched, _, _ => by
      simp [matchBagReading] at matched
      obtain ⟨empty, rfl⟩ := matched
      intro assignment _
      exact ⟨assignment, by simp [matchBagAtWith, empty], by simp [Bindings.lookup], fun _ _ => rfl⟩
  | [], some name, kind, terms, path, depth, index, bindings, matched, _, fits => by
      simp only [matchBagReading, readBinding] at matched
      cases reads : declaredReading rule spec name (path ++ [index]) depth (.collection kind terms none) with
      | none => simp [reads] at matched
      | some read =>
          simp only [reads, Option.map_some, Option.toList_some, List.mem_singleton] at matched
          subst matched
          exact (simulates_captureWith? reflexive (spine name) reads (by
            simpa only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff] using fits)).mono
            fun _ _ member => by simpa [matchBagAtWith, captureRestWith?] using member
  | pattern :: patterns, rest, kind, terms, path, depth, index, bindings, matched, restFree, fits => by
      simp only [matchBagReading, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨⟨term, selected⟩, chosen, first, firstMatched, second, secondMatched, merged⟩ := matched
      exact (Simulates.seq merged
        (simulates_matchPatternReading reflexive spine pattern term (path ++ [index]) depth first firstMatched
          (restFree term (List.fst_mem_of_mem_zipIdx chosen)) (fits term (List.fst_mem_of_mem_zipIdx chosen)))
        (simulates_matchBagReading reflexive spine patterns rest kind (terms.eraseIdx selected) path depth
          (index + 1) second secondMatched (fun other inside => restFree other (List.mem_of_mem_eraseIdx inside))
          fun other inside => fits other (List.mem_of_mem_eraseIdx inside))).mono
        fun _ _ member => by
          simp only [matchBagAtWith]
          exact List.mem_flatMap.mpr ⟨(term, selected), chosen, member⟩
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec
end

end Simulation

/-- **Every value a reference match of a declared rule binds has a contextual value**, in every ambient context the
matched term fits. -/
theorem contextualValue?_isSome_of_matchRule {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat}
    {source : Pattern} {bindings : Bindings} (declared : rule.bindings = some spec)
    (matched : bindings ∈ ReferenceStep.matchRule rule source) (fits : source.isWellScopedAt ambient = true) :
    ∀ name value, bindings.lookup name = some value →
      (contextualValue? rule spec rule.left ambient name value).isSome := by
  rw [ReferenceStep.matchRule, ReferenceStep.ruleReading_of_declared declared] at matched
  intro name value bound
  obtain ⟨path, depth, met, metFits, reads⟩ := exists_occurrence_of_lookup (· == ·) (declaredReading rule spec)
    ambient rule.left source [] 0 bindings matched (by rwa [Nat.zero_add]) name value bound
  exact (captureWith?_of_declaredReading literalBodyComparison []
    (bindingSpine_of_matchPatternReading matched name) reads metFits).1

/-- **The reference match of a declared rule is a scoped rule match**: against a source whose collections carry no
rest and that fits the ambient context, the scoped rule matcher reaches an assignment giving each metavariable the
reference match binds the contextual value of its binding, and leaving every other name unassigned. -/
theorem matchRuleAt_of_matchRule {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat} {source : Pattern}
    {bindings : Bindings} (declared : rule.bindings = some spec)
    (matched : bindings ∈ ReferenceStep.matchRule rule source) (restFree : source.restFree = true)
    (fits : source.isWellScopedAt ambient = true) :
    ∃ captured ∈ matchRuleAt rule spec ambient source,
      ∀ name, lookup captured name = (bindings.lookup name).bind (contextualValue? rule spec rule.left ambient name) := by
  rw [ReferenceStep.matchRule, ReferenceStep.ruleReading_of_declared declared] at matched
  obtain ⟨captured, member, reads, frame⟩ := simulates_matchPatternReading (ambient := ambient)
    (compare := literalBodyComparison) (fun _ body => by simp [literalBodyComparison])
    (bindingSpine_of_matchPatternReading matched) rule.left source [] 0 bindings matched restFree
    (by rwa [Nat.zero_add]) [] fun _ _ _ => .inl rfl
  refine ⟨captured, member, fun name => ?_⟩
  cases bound : bindings.lookup name with
  | none => rw [frame name bound]; rfl
  | some value => exact reads name value bound

/-! ## Controls

A metavariable that depends on the binder above it is read through its declared argument, and the scoped matcher
captures the contextual value of what it reads. A metavariable occurring twice, with its two binders in order at its
binding occurrence and exchanged at the other, is matched by both matchers exactly where its two occurrences read one
value. Each hypothesis of the simulation is needed: the scoped matcher refuses a collection with a rest, a subterm
reaching past the ambient context, and, under a comparison refusing equal bodies, a repeated metavariable, where the
reference match accepts each. -/

namespace SimulationControls

open Mettapedia.OSLF.MeTTaIL.ReferenceStep (matchRule)

/-- A bag without a rest carries no rest. -/
theorem restFree_bag : (Pattern.collection .hashBag [.fvar "x", .apply "a" []] none).restFree = true := rfl

/-- A collection with a rest carries one. -/
theorem not_restFree_rest : (Pattern.collection .hashBag [.fvar "x"] (some "rest")).restFree = false := rfl

/-- A rule whose metavariable `body` occurs under a binder, declared by `spec`. -/
def binderRule (spec : RuleBindingSpec) : RewriteRule where
  name := "binder"
  typeContext := [("body", .base "T")]
  premises := []
  left := .lambda none (.apply "g" [.fvar "body"])
  right := .fvar "body"
  bindings := some spec

/-- `body` depends on one binder, which its occurrence supplies as the binder above it. -/
def dependentSpec : RuleBindingSpec where
  dependencies := [("body", [.base "T"])]
  occurrences := [{ name := "body", site := .left, path := [0, 0], arguments := [.bvar 0] }]

/-- `body` depends on no binder. -/
def closedSpec : RuleBindingSpec where
  dependencies := [("body", [])]

/-- `λ. g(h(#0))` -/
def binderSource : Pattern := .lambda none (.apply "g" [.apply "h" [.bvar 0]])

/-- **The reference match reads the value at its binding occurrence**: `h(#0)`, using the declared binder. -/
theorem binder_read : matchRule (binderRule dependentSpec) binderSource = [[("body", .apply "h" [.bvar 0])]] := by
  decide +kernel

/-- **The scoped matcher captures the contextual value of what the occurrence reads**, in the empty ambient
context. -/
theorem binder_captured (compare : String → Pattern → Pattern → Bool) :
    matchRuleWithAt compare (binderRule dependentSpec) dependentSpec 0 binderSource =
      [[("body", ⟨[.base "T"], 0, .apply "h" [.bvar 0]⟩)]] := by
  simp [matchRuleWithAt, binderRule, dependentSpec, binderSource, matchAtWith, matchArgsAtWith, captureWith?,
    dependencies?, arguments?, occurrenceDeclared, sitePattern?, occurrenceAt?, recoverValue?, variableSpine?,
    instantiateValue?, assignWith, lookup, ContextSubstitution.substitute, Pattern.isWellScopedAt,
    Pattern.isWellScopedListAt, recoveryAssignment, occurrenceAssignment]

/-- That captured value is the contextual value of the binding the reference match reads. -/
theorem binder_contextualValue :
    contextualValue? (binderRule dependentSpec) dependentSpec (binderRule dependentSpec).left 0 "body"
      (.apply "h" [.bvar 0]) = some ⟨[.base "T"], 0, .apply "h" [.bvar 0]⟩ := by
  decide +kernel

/-- **A value using a binder its occurrence does not declare is refused by both matchers**: it reads nothing. -/
theorem undeclared_binder_refused (compare : String → Pattern → Pattern → Bool) :
    matchRule (binderRule closedSpec) binderSource = [] ∧
      matchRuleWithAt compare (binderRule closedSpec) closedSpec 0 binderSource = [] := by
  refine ⟨by decide +kernel, ?_⟩
  simp [matchRuleWithAt, binderRule, closedSpec, binderSource, matchAtWith, matchArgsAtWith, captureWith?,
    dependencies?, arguments?, occurrenceDeclared, sitePattern?, occurrenceAt?, recoverValue?, variableSpine?,
    instantiateValue?, assignWith, lookup, ContextSubstitution.substitute, Pattern.isWellScopedAt,
    Pattern.isWellScopedListAt, recoveryAssignment]

/-- `λ. g(h(#1))`: the body uses the ambient variable `#0`. -/
def reachingSource : Pattern := .lambda none (.apply "g" [.apply "h" [.bvar 1]])

/-- **A subterm reaching past the ambient context is read by the reference match and refused by the scoped matcher
there**; one ambient binder more, the scoped matcher captures it. -/
theorem beyond_ambient_refused :
    matchRule (binderRule dependentSpec) reachingSource = [[("body", .apply "h" [.bvar 1])]] ∧
      matchRuleAt (binderRule dependentSpec) dependentSpec 0 reachingSource = [] ∧
      matchRuleAt (binderRule dependentSpec) dependentSpec 1 reachingSource =
        [[("body", ⟨[.base "T"], 1, .apply "h" [.bvar 1]⟩)]] := by
  decide +kernel

/-- **A collection with a rest is matched by the reference match and refused by the scoped matcher.** -/
theorem rest_refused (reading : OccurrenceReading) (compare : String → Pattern → Pattern → Bool)
    (rule : RewriteRule) (spec : RuleBindingSpec) (ambient : Nat) (site : RulePatternSite) :
    [] ∈ matchPatternReading (· == ·) reading [] 0 (.collection .vec [] none) (.collection .vec [] (some "rest")) ∧
      matchAtWith compare rule spec ambient site [] 0 [] (.collection .vec [] none)
        (.collection .vec [] (some "rest")) = [] := by
  simp [matchPatternReading, matchArgsReading, matchAtWith]

/-- `x` depends on no binder. -/
def repeatedSpec : RuleBindingSpec where
  dependencies := [("x", [])]

/-- A rule matching one metavariable twice. -/
def repeatedRule : RewriteRule where
  name := "repeated"
  typeContext := [("x", .base "T")]
  premises := []
  left := .apply "f" [.fvar "x", .fvar "x"]
  right := .fvar "x"
  bindings := some repeatedSpec

/-- The reference match merges the two readings of a repeated metavariable. -/
theorem repeated_read : matchRule repeatedRule (.apply "f" [.apply "a" [], .apply "a" []]) =
    [[("x", .apply "a" [])]] := by
  decide +kernel

/-- **A comparison refusing equal bodies refuses a repeated metavariable**, though both occurrences read one
contextual value. -/
theorem repeated_refused :
    matchRuleWithAt (fun _ _ _ => false) repeatedRule repeatedSpec 0
      (.apply "f" [.apply "a" [], .apply "a" []]) = [] := by
  simp [matchRuleWithAt, repeatedRule, repeatedSpec, matchAtWith, matchArgsAtWith, captureWith?, dependencies?,
    arguments?, occurrenceDeclared, sitePattern?, occurrenceAt?, recoverValue?, variableSpine?, instantiateValue?,
    assignWith, lookup, ContextSubstitution.substitute, Pattern.isWellScopedAt, Pattern.isWellScopedListAt]

/-! ### A non-linear left side -/

/-- `X` depends on two binders: read in order at its first occurrence on the left, exchanged at its second, and in
order on the right. -/
def twiceSpec : RuleBindingSpec where
  dependencies := [("X", [.base "T", .base "T"])]
  occurrences :=
    [{ name := "X", site := .left, path := [0, 0, 0], arguments := [.bvar 0, .bvar 1] },
     { name := "X", site := .left, path := [1, 0, 0], arguments := [.bvar 1, .bvar 0] },
     { name := "X", site := .right, path := [0, 0, 0], arguments := [.bvar 0, .bvar 1] }]

/-- `^x.^y. body` -/
def twoBinders (body : Pattern) : Pattern := .lambda none (.lambda none body)

/-- `H(#first, #second)` -/
def pair (first second : Nat) : Pattern := .apply "H" [.bvar first, .bvar second]

/-- `F(^x.^y. X, ^x.^y. X) ⇝ G(^x.^y. X)` under `twiceSpec`. -/
def twiceRule : RewriteRule where
  name := "twice"
  typeContext := [("X", .base "T")]
  premises := []
  left := .apply "F" [twoBinders (.fvar "X"), twoBinders (.fvar "X")]
  right := .apply "G" [twoBinders (.fvar "X")]
  bindings := some twiceSpec

/-- The left side repeats `X`. -/
theorem twice_not_linear : ¬ twiceRule.left.freeFvarNames.Nodup := by decide +kernel

/-- **The reference match reads one value at both occurrences**: `H(#0, #1)` in order at the first, and
`H(#1, #0)` exchanged at the second. -/
theorem twice_read :
    matchRule twiceRule (.apply "F" [twoBinders (pair 0 1), twoBinders (pair 1 0)]) = [[("X", pair 0 1)]] := by
  decide +kernel

/-- **The scoped matcher captures that value's contextual value at both occurrences.** -/
theorem twice_captured :
    matchRuleAt twiceRule twiceSpec 0 (.apply "F" [twoBinders (pair 0 1), twoBinders (pair 1 0)]) =
      [[("X", ⟨[.base "T", .base "T"], 0, pair 0 1⟩)]] := by
  decide +kernel

/-- **Equal subterms at the two occurrences read two values**: `H(#0, #1)` exchanged reads `H(#1, #0)`, so the
reference match refuses the term the plain matcher accepts. -/
theorem twice_refused :
    matchRule twiceRule (.apply "F" [twoBinders (pair 0 1), twoBinders (pair 0 1)]) = [] ∧
      matchPattern twiceRule.left (.apply "F" [twoBinders (pair 0 1), twoBinders (pair 0 1)]) =
        [[("X", pair 0 1)]] := by
  decide +kernel

end SimulationControls

end Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation

/-! ## Weakening the matched term under a declaration -/

namespace Mettapedia.OSLF.MeTTaIL.RuleBinding

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVars_injective liftBVars_eq_self_of_isWellScopedAt
  liftBVars_isWellScopedAt)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (shiftAssignment substitute_shiftAssignment)

/-- **A lift fits the lifted scope exactly when the pattern fits its own**, above a cutoff within that scope. -/
theorem isWellScopedAt_liftBVars_iff {pattern : Pattern} {cutoff scope : Nat} (below : cutoff ≤ scope)
    (shift : Nat) :
    (liftBVars cutoff shift pattern).isWellScopedAt (scope + shift) = pattern.isWellScopedAt scope := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨isWellScopedAt_of_liftBVars below, fun fits => ?_⟩
  have lifted := liftBVars_isWellScopedAt (ambient := scope - cutoff) (cutoff := cutoff) (shift := shift)
    (pattern := pattern) (by rwa [Nat.sub_add_cancel below])
  rwa [Nat.sub_add_cancel below] at lifted

/-- **Instantiating at local arguments commutes with weakening**: instantiating a body weakened past its
dependencies at an occurrence whose arguments are local weakens the instance past the occurrence's binders. -/
theorem substitute_occurrenceAssignment_liftBVars {dependencies depth : Nat} {arguments : List Pattern}
    (locals : arguments.all (fun argument => argument.isWellScopedAt depth) = true)
    (arity : arguments.length = dependencies) (shift : Nat) (body : Pattern) :
    substitute (occurrenceAssignment dependencies depth arguments) (liftBVars dependencies shift body) =
      liftBVars depth shift (substitute (occurrenceAssignment dependencies depth arguments) body) := by
  rw [← substitute_shiftAssignment body dependencies shift, ← substitute_shiftAssignment _ depth shift,
    substitute_comp, substitute_comp]
  congr 1
  funext index
  by_cases dependency : index < dependencies
  · have within : index < arguments.length := by omega
    have supplied : occurrenceAssignment dependencies depth arguments index = arguments[index] := by
      simp only [occurrenceAssignment, ite_eq_left dependency, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem within, Option.getD_some]
    have kept : shiftAssignment dependencies shift index = .bvar index := ite_eq_left dependency
    rw [kept, substitute, supplied, substitute_shiftAssignment,
      liftBVars_eq_self_of_isWellScopedAt (List.all_eq_true.mp locals _ (List.getElem_mem within))]
  · have moved : shiftAssignment dependencies shift index = .bvar (index + shift) := ite_eq_right dependency
    have ambient : occurrenceAssignment dependencies depth arguments index =
        .bvar (depth + (index - dependencies)) := ite_eq_right dependency
    rw [moved, substitute, ambient, substitute]
    simp only [occurrenceAssignment, shiftAssignment]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1
    omega

/-- **Recovering from a weakened subterm weakens the recovered body**: the substitution inverting a spine, in an
ambient context `shift` binders larger, takes the subterm weakened past the occurrence's binders to the body
weakened past its dependencies. -/
theorem substitute_recoveryAssignment_liftBVars {depth dependencies ambient : Nat} {indices : List Nat}
    (arity : indices.length = dependencies) (shift : Nat) (target : Pattern) :
    substitute (recoveryAssignment depth dependencies (ambient + shift) indices) (liftBVars depth shift target) =
      liftBVars dependencies shift (substitute (recoveryAssignment depth dependencies ambient indices) target) := by
  rw [← substitute_shiftAssignment target depth shift, ← substitute_shiftAssignment _ dependencies shift,
    substitute_comp, substitute_comp]
  congr 1
  funext index
  by_cases bound : index < depth
  · have kept : shiftAssignment depth shift index = .bvar index := ite_eq_left bound
    rw [kept, substitute]
    by_cases selected : index ∈ indices
    · have position : indices.idxOf index < dependencies := arity ▸ List.idxOf_lt_length_of_mem selected
      simp only [recoveryAssignment, ite_eq_left bound, ite_eq_left selected, substitute, shiftAssignment, ite_eq_left position]
    · simp only [recoveryAssignment, ite_eq_left bound, ite_eq_right selected, substitute, shiftAssignment]
      rw [ite_eq_right (by omega)]
      congr 1
      omega
  · have moved : shiftAssignment depth shift index = .bvar (index + shift) := ite_eq_right bound
    have recovered : recoveryAssignment depth dependencies ambient indices index =
        .bvar (dependencies + (index - depth)) := ite_eq_right bound
    have recoveredLifted : recoveryAssignment depth dependencies (ambient + shift) indices (index + shift) =
        .bvar (dependencies + (index + shift - depth)) := ite_eq_right (by omega)
    rw [moved, substitute, recoveredLifted, recovered, substitute]
    simp only [shiftAssignment]
    rw [ite_eq_right (by omega)]
    congr 1
    omega

/-- **Instantiation commutes with weakening at local arguments**: a body weakened past its dependencies, in an
ambient context `shift` binders larger, instantiates to the instance weakened past the occurrence's binders. -/
theorem instantiateValue?_liftBVars {dependencies : List TypeExpr} {ambient depth : Nat} {arguments : List Pattern}
    (locals : arguments.all (fun argument => argument.isWellScopedAt depth) = true) (shift : Nat) (body : Pattern) :
    instantiateValue? ⟨dependencies, ambient + shift, liftBVars dependencies.length shift body⟩ (ambient + shift)
        depth arguments =
      (instantiateValue? ⟨dependencies, ambient, body⟩ ambient depth arguments).map (liftBVars depth shift) := by
  by_cases lengths : arguments.length = dependencies.length
  · have argumentsAt : ∀ scope, depth ≤ scope →
        arguments.all (fun argument => argument.isWellScopedAt scope) = true :=
      fun _ deeper => List.all_eq_true.mpr fun argument member =>
        ScopedPattern.isWellScopedAt_mono (List.all_eq_true.mp locals argument member) deeper
    unfold instantiateValue?
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lengths, ← Nat.add_assoc,
      isWellScopedAt_liftBVars_iff (Nat.le_add_right dependencies.length ambient),
      argumentsAt (depth + ambient) (Nat.le_add_right _ _),
      argumentsAt (depth + ambient + shift) (by omega), Bool.not_true,
      substitute_occurrenceAssignment_liftBVars locals lengths,
      isWellScopedAt_liftBVars_iff (Nat.le_add_right depth ambient)]
    by_cases bodyScoped : body.isWellScopedAt (dependencies.length + ambient) = true
    · simp only [bodyScoped, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      generalize (substitute (occurrenceAssignment dependencies.length depth arguments) body).isWellScopedAt
        (depth + ambient) = fits
      cases fits <;> rfl
    · simp [bodyScoped]
  · unfold instantiateValue?
    simp [lengths]

/-- Comparing images under an injective map compares the originals. -/
private theorem map_beq_some_of_injective {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β}
    (injective : Function.Injective f) (first : Option α) (second : α) :
    (first.map f == some (f second)) = (first == some second) := by
  cases first <;> simp [injective.eq_iff]

/-- **Recovery commutes with weakening**: the subterm weakened past the occurrence's binders, in an ambient context
`shift` binders larger, recovers exactly when the subterm does, and its body is the body weakened past the
dependencies. -/
theorem recoverValue?_liftBVars (dependencies : List TypeExpr) (ambient depth shift : Nat)
    (arguments : List Pattern) (target : Pattern) :
    recoverValue? dependencies (ambient + shift) depth arguments (liftBVars depth shift target) =
      (recoverValue? dependencies ambient depth arguments target).map
        fun value => ⟨dependencies, ambient + shift, liftBVars dependencies.length shift value.body⟩ := by
  unfold recoverValue?
  rw [← Nat.add_assoc, isWellScopedAt_liftBVars_iff (Nat.le_add_right depth ambient)]
  by_cases fits : target.isWellScopedAt (depth + ambient) = true
  · simp only [fits, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
    cases spine : variableSpine? depth arguments with
    | none => rfl
    | some indices =>
        simp only [Option.bind_some]
        by_cases arity : indices.length = dependencies.length
        · obtain ⟨rfl, below, -⟩ := variableSpine?_arguments spine
          have locals : (indices.map Pattern.bvar).all (fun argument => argument.isWellScopedAt depth) = true := by
            simpa [Pattern.isWellScopedAt] using below
          simp only [arity, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            substitute_recoveryAssignment_liftBVars arity, instantiateValue?_liftBVars locals,
            map_beq_some_of_injective (liftBVars_injective depth shift)]
          split <;> rfl
        · simp [arity]
  · simp [fits]

/-- **A recovered body does not depend on the ambient context it is read in**: in two ambient contexts the subterm
fits, it recovers in both or in neither, with one body. -/
theorem recoverValue?_ambient {dependencies : List TypeExpr} {first second depth : Nat} {arguments : List Pattern}
    {target : Pattern} (firstFits : target.isWellScopedAt (depth + first) = true)
    (secondFits : target.isWellScopedAt (depth + second) = true) :
    recoverValue? dependencies second depth arguments target =
      (recoverValue? dependencies first depth arguments target).map
        fun value => ⟨dependencies, second, value.body⟩ := by
  cases recovered : recoverValue? dependencies first depth arguments target with
  | some value => exact recoverValue?_strengthen recovered secondFits
  | none =>
      cases back : recoverValue? dependencies second depth arguments target with
      | none => rfl
      | some value =>
          have forth := recoverValue?_strengthen back firstFits
          rw [recovered] at forth
          cases forth

end Mettapedia.OSLF.MeTTaIL.RuleBinding

namespace Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.RuleBinding

/-- **A metavariable's binding occurrence receives local arguments**: each argument it receives there is in scope
under its capture binders, so it names no ambient variable. -/
def BindingLocal (rule : RewriteRule) (spec : RuleBindingSpec) (name : String) : Prop :=
  ∀ binding, bindingArguments? rule spec ((captureDepth name 0 rule.left).getD 0) name = some binding →
    binding.all (fun argument => argument.isWellScopedAt ((captureDepth name 0 rule.left).getD 0)) = true

/-- Distinct local binders are local. -/
theorem BindingSpine.bindingLocal {rule : RewriteRule} {spec : RuleBindingSpec} {name : String}
    (spine : BindingSpine rule spec name) : BindingLocal rule spec name := by
  intro binding bound
  obtain ⟨indices, spineIs⟩ := Option.isSome_iff_exists.mp (spine binding bound)
  obtain ⟨rfl, below, -⟩ := variableSpine?_arguments spineIs
  simpa [Pattern.isWellScopedAt] using below

end Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVars_isWellScopedAt)
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (bindingArguments? BindingLocal BindingSpine
  bindingSpine_of_matchPatternReading)

/-- **The declared reading commutes with weakening** when the binding occurrence receives local arguments: a subterm
weakened past its occurrence's binders reads its value weakened past the binding occurrence's. -/
theorem declaredReading_liftBVars {rule : RewriteRule} {spec : RuleBindingSpec} {name : String}
    (bindingLocal : BindingLocal rule spec name) (shift : Nat) (path : List Nat) (depth : Nat) (value : Pattern) :
    declaredReading rule spec name path depth (liftBVars depth shift value) =
      (declaredReading rule spec name path depth value).map
        (liftBVars ((captureDepth name 0 rule.left).getD 0) shift) := by
  simp only [declaredReading, Option.bind_eq_bind]
  cases declared : dependencies? spec name with
  | none => rfl
  | some dependencies =>
  cases supplied : arguments? rule spec name .left path with
  | none => rfl
  | some arguments =>
  simp only [Option.bind_some]
  cases bound : bindingArguments? rule spec ((captureDepth name 0 rule.left).getD 0) name with
  | none => simp
  | some binding =>
  have locals := bindingLocal binding bound
  have fits : value.isWellScopedAt (depth + (value.looseBVarRange - depth)) = true :=
    (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)
  have liftedFits : (liftBVars depth shift value).isWellScopedAt (depth + ((value.looseBVarRange - depth) + shift)) =
      true := by
    rw [← Nat.add_assoc, isWellScopedAt_liftBVars_iff (Nat.le_add_right _ _)]
    exact fits
  have liftedOwn : (liftBVars depth shift value).isWellScopedAt
      (depth + ((liftBVars depth shift value).looseBVarRange - depth)) = true :=
    (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)
  have reaches : (liftBVars depth shift value).looseBVarRange - depth ≤ (value.looseBVarRange - depth) + shift := by
    have := (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mp liftedFits
    omega
  have recoveredLifted := recoverValue?_ambient (dependencies := dependencies) (arguments := arguments) liftedFits
    liftedOwn
  rw [recoverValue?_liftBVars] at recoveredLifted
  rw [recoveredLifted]
  cases recovered : recoverValue? dependencies (value.looseBVarRange - depth) depth arguments value with
  | none => rfl
  | some contextual =>
  obtain ⟨sameDependencies, sameAmbient⟩ := recoverValue?_context _ _ _ _ _ _ recovered
  obtain ⟨-, bodyScoped, -, -⟩ := recoverValue?_instance recovered
  rw [recovered] at recoveredLifted
  have liftedScoped := (recoverValue?_instance recoveredLifted).2.1
  obtain ⟨contextualDependencies, contextualAmbient, body⟩ := contextual
  dsimp only at sameDependencies sameAmbient liftedScoped bodyScoped ⊢
  subst sameDependencies sameAmbient
  simp only [Option.map_some, Option.bind_some]
  rw [← instantiateValue?_liftBVars locals]
  exact instantiateValue?_ambient liftedScoped locals (Nat.le_refl _) reaches

/-- **The reference match of a declared rule commutes with weakening the matched term**: the match of the weakened
term binds each metavariable to its value weakened past its binding occurrence's binders. -/
theorem matchRule_liftBVars_of_declared {rule : RewriteRule} {spec : RuleBindingSpec}
    (declared : rule.bindings = some spec) (inScope : rule.left.isWellScopedAt 0 = true) (shift : Nat)
    (source : Pattern) :
    matchRule rule (liftBVars 0 shift source) = (matchRule rule source).map (shiftBindings (leftCapture rule) shift) := by
  have commutes : (∀ name, BindingSpine rule spec name) →
      matchRule rule (liftBVars 0 shift source) =
        (matchRule rule source).map (shiftBindings (leftCapture rule) shift) := fun spine => by
    unfold matchRule
    rw [ruleReading_of_declared declared]
    exact matchPatternReading_lift _ (leftCapture rule) shift [] 0 rule.left source inScope
      fun entry _ value => declaredReading_liftBVars (spine _).bindingLocal shift _ _ value
  have spineOf : ∀ {term : Pattern} {bindings : Bindings}, bindings ∈ matchRule rule term →
      ∀ name, BindingSpine rule spec name := by
    intro term bindings matched name
    unfold matchRule at matched
    rw [ruleReading_of_declared declared] at matched
    exact bindingSpine_of_matchPatternReading matched name
  cases original : matchRule rule source with
  | cons bindings rest =>
      rw [← original]
      exact commutes (spineOf (term := source) (by rw [original]; exact List.mem_cons_self))
  | nil =>
      cases weakened : matchRule rule (liftBVars 0 shift source) with
      | nil => rfl
      | cons bindings rest =>
          rw [← weakened, ← original]
          exact commutes (spineOf (term := liftBVars 0 shift source) (by rw [weakened]; exact List.mem_cons_self))

/-- **The reference match of a rule commutes with weakening the matched term**, with a declaration or without: the
match of the weakened term binds each metavariable to its value weakened past its binding occurrence's binders. -/
theorem matchRule_liftBVars {rule : RewriteRule} (inScope : rule.left.isWellScopedAt 0 = true) (shift : Nat)
    (source : Pattern) :
    matchRule rule (liftBVars 0 shift source) = (matchRule rule source).map (shiftBindings (leftCapture rule) shift) := by
  cases declared : rule.bindings with
  | none =>
      unfold matchRule
      rw [ruleReading_of_undeclared declared]
      exact matchPatternReading_lift _ (leftCapture rule) shift [] 0 rule.left source inScope
        fun entry _ value => captureReading_liftBVars rule.left shift _ _ _ value
  | some spec => exact matchRule_liftBVars_of_declared declared inScope shift source

/-! ## Controls -/

namespace DeclaredWeakeningControls

open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.SimulationControls (twiceRule twoBinders)

/-- `F(^x.^y. K(#0, #1, #2), ^x.^y. K(#1, #0, #2))`: `#2` is the ambient variable at both occurrences of `X`, read
in order at the first and exchanged at the second. -/
def ambientSource : Pattern :=
  .apply "F" [twoBinders (.apply "K" [.bvar 0, .bvar 1, .bvar 2]),
    twoBinders (.apply "K" [.bvar 1, .bvar 0, .bvar 2])]

/-- **The match of the weakened term is the weakened match**: `X` reads `K(#0, #1, #2)`; one ambient binder more, it
reads `K(#0, #1, #3)`, the value weakened past its two capture binders. -/
theorem ambient_weakened :
    matchRule twiceRule ambientSource = [[("X", .apply "K" [.bvar 0, .bvar 1, .bvar 2])]] ∧
      matchRule twiceRule (liftBVars 0 1 ambientSource) = [[("X", .apply "K" [.bvar 0, .bvar 1, .bvar 3])]] ∧
      matchRule twiceRule (liftBVars 0 1 ambientSource) =
        (matchRule twiceRule ambientSource).map (shiftBindings (leftCapture twiceRule) 1) := by
  decide +kernel

/-- `body` depends on one binder: its binding occurrence supplies `#1`, the ambient variable there, and its second
occurrence the binder above it. -/
def nonlocalSpec : RuleBindingSpec where
  dependencies := [("body", [.base "T"])]
  occurrences :=
    [{ name := "body", site := .left, path := [0, 0], arguments := [.bvar 1] },
     { name := "body", site := .left, path := [1, 0], arguments := [.bvar 0] }]

/-- `F(λ. body, λ. body)` under `nonlocalSpec`. -/
def nonlocalRule : RewriteRule where
  name := "nonlocal"
  typeContext := [("body", .base "T")]
  premises := []
  left := .apply "F" [.lambda none (.fvar "body"), .lambda none (.fvar "body")]
  right := .fvar "body"
  bindings := some nonlocalSpec

/-- The binding occurrence of `body` receives an ambient variable. -/
theorem nonlocal_not_local : ¬ BindingLocal nonlocalRule nonlocalSpec "body" := fun bindingLocal => by
  have bound : bindingArguments? nonlocalRule nonlocalSpec ((captureDepth "body" 0 nonlocalRule.left).getD 0) "body" =
      some [.bvar 1] := by decide +kernel
  have := bindingLocal _ bound
  revert this
  decide +kernel

/-- **A non-local binding argument breaks the commutation of the reading**: at the second occurrence, `h(#0, #1)`
reads `h(#1, #1)`, whose weakening is `h(#2, #2)`, while its weakening `h(#0, #2)` reads `h(#1, #2)`: the argument
`#1` names the ambient variable and stays put. -/
theorem nonlocal_not_weakening :
    declaredReading nonlocalRule nonlocalSpec "body" [1, 0] 1 (.apply "h" [.bvar 0, .bvar 1]) =
        some (.apply "h" [.bvar 1, .bvar 1]) ∧
      declaredReading nonlocalRule nonlocalSpec "body" [1, 0] 1 (liftBVars 1 1 (.apply "h" [.bvar 0, .bvar 1])) =
        some (.apply "h" [.bvar 1, .bvar 2]) := by
  decide +kernel

/-- The match refuses every term there: its binding occurrence reads nothing, so the match commutes with weakening
regardless. -/
theorem nonlocal_refused :
    matchRule nonlocalRule (.apply "F" [.lambda none (.apply "h" [.bvar 0, .bvar 1]),
      .lambda none (.apply "h" [.bvar 0, .bvar 1])]) = [] := by
  decide +kernel

/-- A declared rule whose left side is the loose variable `#0`. -/
def looseRule : RewriteRule where
  name := "loose"
  typeContext := []
  premises := []
  left := .bvar 0
  right := .bvar 0
  bindings := some { dependencies := [] }

/-- **A left side out of scope breaks the commutation of the match**: `#0` matches `#0`, with no bindings to weaken,
and refuses its weakening `#1`. -/
theorem loose_not_weakening :
    looseRule.left.isWellScopedAt 0 = false ∧ matchRule looseRule (.bvar 0) = [[]] ∧
      matchRule looseRule (liftBVars 0 1 (.bvar 0)) = [] := by
  decide +kernel

end DeclaredWeakeningControls

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
