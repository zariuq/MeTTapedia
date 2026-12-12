module

public import Mettapedia.GSLT.Compilation.Uniform.MatchesAndInstances
public import Mettapedia.OSLF.MeTTaIL.ReferenceMatching

/-!
# Reference matching settles every collection rest

`ReferenceStep.matchRule` matches a rule's left side through `ruleReading rule` — either the capture
reading (`captureReading`, when `rule.bindings = none`) or the declared reading (`declaredReading`,
when `rule.bindings = some spec`). Both readings preserve closed collections of every kind:

* `captureReading` lowers bound variables elementwise (`lowerBVars?`) on `.collection kind elements none`,
  keeping `kind` and `none` (`captureReading_preservesClosedCollections`).
* `declaredReading` recovers a contextual value by `ContextSubstitution.substitute` and instantiates
  it at the binding occurrence by `ContextSubstitution.substitute` again; `substitute` maps
  `.collection kind elements none` elementwise, keeping `kind` and `none`
  (`declaredReading_preservesClosedCollections`).

Therefore, for **every** rule — declared or undeclared, with no capture-only restriction — every
binding list returned by `ReferenceStep.matchRule` covers all names of `rule.left`, binds every
vector rest to a closed vector (`Settled`), and binds every bag or set rest to a closed collection
of its own kind (`BagSettled`) (`matchRule_binds`). This is a drop-in replacement for
`MatchesAndInstances.match_binds` when migrating `StepPremises.splicesClose_of_within` from the
plain matcher to `ReferenceStep.matchRule`.

Controls:
* Positive: a vector-rest rule under a binder (capture convention) and a bag-rest rule with an
  explicit `RuleBindingSpec` both settle their rests (`capture_vectorRest_settled`,
  `declared_bagRest_settled`).
* Negative: an arbitrary `OccurrenceReading` that does not preserve closed collections can match a
  vector-rest pattern without settling its rest (`nonPreserving_reading_not_settled`), showing
  `PreservesClosedCollections` is genuinely needed.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.ReferenceRestMatching

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (BindingsExtends mergeBindings_subsumed_left mergeBindings_subsumed_right)
open Mettapedia.OSLF.MeTTaIL.Substitution (lowerBVars? lowerBVarsList?)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (instantiateValue? recoverValue?)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (captureReading declaredReading ruleReading matchRule)
open OrderedMatching (names namesList Covers covers_extends Settled)
open MatchesAndInstances (vectorRests vectorRestsList bagRests bagRestsList BagSettled single_bound)

/-! ## Readings that preserve closed collections -/

/-- A reading preserves closed collections when reading a closed collection `.collection kind elements none`
always yields a closed collection of the same `kind`. -/
def PreservesClosedCollections (reading : OccurrenceReading) : Prop :=
  ∀ (name : String) (path : List Nat) (depth : Nat) (kind : CollType) (elements : List Pattern) (read : Pattern),
    reading name path depth (.collection kind elements none) = some read →
      ∃ elements', read = .collection kind elements' none

theorem lowerBVars?_collection_none {cutoff shift : Nat} {kind : CollType} {elements : List Pattern} {read : Pattern}
    (lowered : lowerBVars? cutoff shift (.collection kind elements none) = some read) :
    ∃ elements', read = .collection kind elements' none := by
  simp only [lowerBVars?, Option.map_eq_some_iff] at lowered
  obtain ⟨elements', -, rfl⟩ := lowered
  exact ⟨elements', rfl⟩

theorem captureReading_preservesClosedCollections (sites : Pattern) :
    PreservesClosedCollections (captureReading sites) := by
  intro name path depth kind elements read h
  simp only [captureReading] at h
  split at h
  · exact lowerBVars?_collection_none h
  · cases h

theorem recoverValue?_collection_none {dependencies : List TypeExpr} {ambient depth : Nat}
    {arguments : List Pattern} {kind : CollType} {elements : List Pattern}
    {contextual : Mettapedia.OSLF.MeTTaIL.RuleBinding.ContextualValue}
    (recovered : recoverValue? dependencies ambient depth arguments (.collection kind elements none) = some contextual) :
    ∃ elements', contextual.body = .collection kind elements' none := by
  unfold recoverValue? at recovered
  split at recovered
  · cases recovered
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at recovered
    obtain ⟨indices, _, recovered⟩ := recovered
    split at recovered
    · cases recovered
    · split at recovered
      · cases recovered
        exact ⟨_, rfl⟩
      · cases recovered

theorem instantiateValue?_collection_none
    {contextual : Mettapedia.OSLF.MeTTaIL.RuleBinding.ContextualValue}
    {ambient depth : Nat} {arguments : List Pattern} {kind : CollType} {elements : List Pattern} {read : Pattern}
    (bodyCol : contextual.body = .collection kind elements none)
    (instantiated : instantiateValue? contextual ambient depth arguments = some read) :
    ∃ elements', read = .collection kind elements' none := by
  unfold instantiateValue? at instantiated
  split at instantiated
  · cases instantiated
  · split at instantiated
    · cases instantiated
    · split at instantiated
      · cases instantiated
      · split at instantiated
        · cases instantiated
        · dsimp only at instantiated
          split at instantiated
          · cases instantiated
            rw [bodyCol]
            exact ⟨_, rfl⟩
          · cases instantiated

theorem declaredReading_preservesClosedCollections (rule : RewriteRule) (spec : RuleBindingSpec) :
    PreservesClosedCollections (declaredReading rule spec) := by
  intro name path depth kind elements read h
  simp only [declaredReading, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨deps, -, arguments, -, contextual, recovered, binding, -, instantiated⟩ := h
  obtain ⟨elements', bodyCol⟩ := recoverValue?_collection_none recovered
  exact instantiateValue?_collection_none bodyCol instantiated

/-- **Every rule reading — capture or declared — preserves closed collections.** -/
theorem ruleReading_preservesClosedCollections (rule : RewriteRule) :
    PreservesClosedCollections (ruleReading rule) := by
  cases h : rule.bindings with
  | none =>
      simp only [ruleReading, h]
      exact captureReading_preservesClosedCollections rule.left
  | some spec =>
      simp only [ruleReading, h]
      exact declaredReading_preservesClosedCollections rule spec

/-! ## Reading-based matching covers names and settles every rest -/

private theorem mem_readBinding_iff {reading : OccurrenceReading} {name : String} {path : List Nat} {depth : Nat}
    {value : Pattern} {found : Bindings} :
    found ∈ readBinding reading name path depth value ↔
      ∃ read, reading name path depth value = some read ∧ found = [(name, read)] := by
  simp only [readBinding]
  cases h : reading name path depth value with
  | none => simp
  | some read => simp

mutual
  /-- **Matching through any closed-collection-preserving reading covers every name and settles every rest.** -/
  theorem matchPatternReading_binds {reading : OccurrenceReading} (preserves : PreservesClosedCollections reading) :
      ∀ (pattern : Pattern) {path : List Nat} {depth : Nat} {term : Pattern} {found : Bindings},
        found ∈ matchPatternReading (· == ·) reading path depth pattern term →
        Covers found (names pattern) ∧ Settled found (vectorRests pattern) ∧ BagSettled found (bagRests pattern)
    | .fvar name, path, depth, term, found, matched => by
        simp only [matchPatternReading, mem_readBinding_iff] at matched
        obtain ⟨read, -, rfl⟩ := matched
        refine ⟨fun other member => ?_, by simp [vectorRests, Settled], by simp [bagRests, BagSettled]⟩
        simp only [names, List.mem_singleton] at member
        subst member
        exact ⟨read, single_bound⟩
    | .bvar _, _, _, _, _, _ =>
        ⟨by simp [names, Covers], by simp [vectorRests, Settled], by simp [bagRests, BagSettled]⟩
    | .apply leftCtor leftArgs, path, depth, term, found, matched => by
        cases term with
        | apply rightCtor rightArgs =>
            simp only [matchPatternReading] at matched
            split at matched
            · simpa only [names, vectorRests, bagRests] using
                matchArgsReading_binds preserves leftArgs matched
            · simp at matched
        | _ => simp [matchPatternReading] at matched
    | .lambda _ leftBody, path, depth, term, found, matched => by
        cases term with
        | lambda _ rightBody =>
            simp only [matchPatternReading] at matched
            simpa only [names, vectorRests, bagRests] using
              matchPatternReading_binds preserves leftBody matched
        | _ => simp [matchPatternReading] at matched
    | .multiLambda leftArity _ leftBody, path, depth, term, found, matched => by
        cases term with
        | multiLambda rightArity _ rightBody =>
            simp only [matchPatternReading] at matched
            split at matched
            · simpa only [names, vectorRests, bagRests] using
                matchPatternReading_binds preserves leftBody matched
            · simp at matched
        | _ => simp [matchPatternReading] at matched
    | .subst leftBody leftRepl, path, depth, term, found, matched => by
        cases term with
        | subst rightBody rightRepl =>
            simp only [matchPatternReading, List.mem_flatMap, List.mem_filterMap] at matched
            obtain ⟨bodyBindings, bodyMatched, replBindings, replMatched, merged⟩ := matched
            rw [mergeBindingsWith_beq] at merged
            obtain ⟨bodyCovers, bodySettled, bodyBags⟩ := matchPatternReading_binds preserves leftBody bodyMatched
            obtain ⟨replCovers, replSettled, replBags⟩ := matchPatternReading_binds preserves leftRepl replMatched
            have extL : BindingsExtends bodyBindings found := fun x v h => mergeBindings_subsumed_left merged h
            have extR : BindingsExtends replBindings found := fun x v h => mergeBindings_subsumed_right merged h
            refine ⟨fun name member => ?_, fun rest member => ?_, fun pair member => ?_⟩
            · simp only [names, List.mem_append] at member
              rcases member with inBody | inRepl
              · exact covers_extends bodyCovers extL name inBody
              · exact covers_extends replCovers extR name inRepl
            · simp only [vectorRests, List.mem_append] at member
              rcases member with inBody | inRepl
              · exact bodySettled.extends_ extL rest inBody
              · exact replSettled.extends_ extR rest inRepl
            · simp only [bagRests, List.mem_append] at member
              rcases member with inBody | inRepl
              · exact bodyBags.extends_ extL pair inBody
              · exact replBags.extends_ extR pair inRepl
        | _ => simp [matchPatternReading] at matched
    | .collection .vec leftElements none, path, depth, term, found, matched => by
        cases term with
        | collection rightType rightElements _ =>
            simp only [matchPatternReading] at matched
            split at matched
            · simp only [beq_self_eq_true, ↓reduceIte] at matched
              simpa [names, vectorRests, bagRests] using matchArgsReading_binds preserves leftElements matched
            · simp at matched
        | _ => simp [matchPatternReading] at matched
    | .collection .vec leftElements (some rest), path, depth, term, found, matched => by
        cases term with
        | collection rightType rightElements _ =>
            simp only [matchPatternReading] at matched
            split at matched
            · simp only [beq_self_eq_true, ↓reduceIte, List.mem_filterMap,
                Option.bind_eq_some_iff] at matched
              obtain ⟨bindings, elemMatched, read, readEq, merged⟩ := matched
              rw [mergeBindingsWith_beq] at merged
              obtain ⟨covered, settled, bags⟩ := matchArgsReading_binds preserves leftElements elemMatched
              obtain ⟨tail, rfl⟩ := preserves rest (path ++ [leftElements.length]) depth .vec
                (rightElements.drop leftElements.length) read readEq
              have extL : BindingsExtends bindings found := fun x v h => mergeBindings_subsumed_left merged h
              have bound := mergeBindings_subsumed_right merged (x := rest) single_bound
              refine ⟨fun name member => ?_, fun name member => ?_, ?_⟩
              · simp only [names, Option.toList_some, List.mem_append, List.mem_singleton] at member
                rcases member with inElements | rfl
                · exact covers_extends covered extL name inElements
                · exact ⟨_, bound⟩
              · simp only [vectorRests, Option.toList_some, List.mem_append, List.mem_singleton] at member
                rcases member with inElements | rfl
                · exact settled.extends_ extL name inElements
                · exact ⟨_, bound⟩
              · simpa only [bagRests] using bags.extends_ extL
            · simp at matched
        | _ => simp [matchPatternReading] at matched
    | .collection .hashBag leftElements leftRest, path, depth, term, found, matched => by
        cases term with
        | collection rightType rightElements _ =>
            simp only [matchPatternReading] at matched
            split at matched
            · have hne : (CollType.hashBag == .vec) = false := rfl
              rw [hne] at matched
              simp only [Bool.false_eq_true, ↓reduceIte] at matched
              simpa only [names, vectorRests, bagRests] using
                matchBagReading_binds preserves leftElements (kind := .hashBag) matched
            · simp at matched
        | _ => simp [matchPatternReading] at matched
    | .collection .hashSet leftElements leftRest, path, depth, term, found, matched => by
        cases term with
        | collection rightType rightElements _ =>
            simp only [matchPatternReading] at matched
            split at matched
            · have hne : (CollType.hashSet == .vec) = false := rfl
              rw [hne] at matched
              simp only [Bool.false_eq_true, ↓reduceIte] at matched
              simpa only [names, vectorRests, bagRests] using
                matchBagReading_binds preserves leftElements (kind := .hashSet) matched
            · simp at matched
        | _ => simp [matchPatternReading] at matched

  theorem matchArgsReading_binds {reading : OccurrenceReading} (preserves : PreservesClosedCollections reading) :
      ∀ (patterns : List Pattern) {path : List Nat} {depth index : Nat} {terms : List Pattern} {found : Bindings},
        found ∈ matchArgsReading (· == ·) reading path depth index patterns terms →
        Covers found (namesList patterns) ∧ Settled found (vectorRestsList patterns) ∧
          BagSettled found (bagRestsList patterns)
    | [], _, _, _, terms, _, matched => by
        cases terms with
        | nil =>
            exact ⟨by simp [namesList, Covers], by simp [vectorRestsList, Settled],
              by simp [bagRestsList, BagSettled]⟩
        | cons _ _ => simp [matchArgsReading] at matched
    | pattern :: patterns, path, depth, index, terms, found, matched => by
        cases terms with
        | nil => simp [matchArgsReading] at matched
        | cons term terms =>
            simp only [matchArgsReading, List.mem_flatMap, List.mem_filterMap] at matched
            obtain ⟨headBindings, headMatched, tailBindings, tailMatched, merged⟩ := matched
            rw [mergeBindingsWith_beq] at merged
            obtain ⟨headCovers, headSettled, headBags⟩ := matchPatternReading_binds preserves pattern headMatched
            obtain ⟨tailCovers, tailSettled, tailBags⟩ := matchArgsReading_binds preserves patterns tailMatched
            have extL : BindingsExtends headBindings found := fun x v h => mergeBindings_subsumed_left merged h
            have extR : BindingsExtends tailBindings found := fun x v h => mergeBindings_subsumed_right merged h
            refine ⟨fun name member => ?_, fun rest member => ?_, fun pair member => ?_⟩
            · simp only [namesList, List.mem_append] at member
              rcases member with inHead | inTail
              · exact covers_extends headCovers extL name inHead
              · exact covers_extends tailCovers extR name inTail
            · simp only [vectorRestsList, List.mem_append] at member
              rcases member with inHead | inTail
              · exact headSettled.extends_ extL rest inHead
              · exact tailSettled.extends_ extR rest inTail
            · simp only [bagRestsList, List.mem_append] at member
              rcases member with inHead | inTail
              · exact headBags.extends_ extL pair inHead
              · exact tailBags.extends_ extR pair inTail

  theorem matchBagReading_binds {reading : OccurrenceReading} (preserves : PreservesClosedCollections reading) :
      ∀ (patterns : List Pattern) {path : List Nat} {depth index : Nat} {rest : Option String}
        {kind : CollType} {elements : List Pattern} {found : Bindings},
        found ∈ matchBagReading (· == ·) reading path depth index patterns rest kind elements →
        Covers found (namesList patterns ++ rest.toList) ∧ Settled found (vectorRestsList patterns) ∧
          BagSettled found (bagRestsList patterns ++ (rest.map (·, kind)).toList)
    | [], path, depth, index, none, kind, elements, _, _ =>
        ⟨by simp [namesList, Covers], by simp [vectorRestsList, Settled], by simp [bagRestsList, BagSettled]⟩
    | [], path, depth, index, some restName, kind, elements, found, matched => by
        simp only [matchBagReading, mem_readBinding_iff] at matched
        obtain ⟨read, readEq, rfl⟩ := matched
        obtain ⟨elements', rfl⟩ := preserves restName (path ++ [index]) depth kind elements read readEq
        refine ⟨fun name member => ?_, by simp [vectorRestsList, Settled], fun pair member => ?_⟩
        · simp only [namesList, List.nil_append, Option.toList_some, List.mem_singleton] at member
          subst member
          exact ⟨_, single_bound⟩
        · simp only [bagRestsList, List.nil_append, Option.map_some, Option.toList_some, List.mem_singleton] at member
          subst member
          exact ⟨elements', single_bound⟩
    | pattern :: patterns, path, depth, index, rest, kind, elements, found, matched => by
        simp only [matchBagReading, List.mem_flatMap, List.mem_filterMap] at matched
        obtain ⟨⟨termElement, selected⟩, -, headBindings, headMatched, tailBindings, tailMatched, merged⟩ := matched
        rw [mergeBindingsWith_beq] at merged
        obtain ⟨headCovers, headSettled, headBags⟩ := matchPatternReading_binds preserves pattern headMatched
        obtain ⟨tailCovers, tailSettled, tailBags⟩ :=
          matchBagReading_binds preserves patterns tailMatched
        have extL : BindingsExtends headBindings found := fun x v h => mergeBindings_subsumed_left merged h
        have extR : BindingsExtends tailBindings found := fun x v h => mergeBindings_subsumed_right merged h
        refine ⟨fun name member => ?_, fun r member => ?_, fun pair member => ?_⟩
        · simp only [namesList, List.append_assoc, List.mem_append] at member
          rcases member with inHead | inTail
          · exact covers_extends headCovers extL name inHead
          · exact covers_extends tailCovers extR name (List.mem_append.mpr inTail)
        · simp only [vectorRestsList, List.mem_append] at member
          rcases member with inHead | inTail
          · exact headSettled.extends_ extL r inHead
          · exact tailSettled.extends_ extR r inTail
        · simp only [bagRestsList, List.append_assoc, List.mem_append] at member
          rcases member with inHead | inTail
          · exact headBags.extends_ extL pair inHead
          · exact tailBags.extends_ extR pair (List.mem_append.mpr inTail)
end

/-! ## Headline theorem for `ReferenceStep.matchRule` -/

/-- **Every reference match binds every name and settles every vector, bag, and set rest of `rule.left`**,
for arbitrary rules (both capture convention and explicit `RuleBindingSpec`). -/
theorem matchRule_binds {rule : RewriteRule} {source : Pattern} {found : Bindings}
    (matched : found ∈ matchRule rule source) :
    Covers found (names rule.left) ∧ Settled found (vectorRests rule.left) ∧
      BagSettled found (bagRests rule.left) :=
  matchPatternReading_binds (ruleReading_preservesClosedCollections rule) rule.left matched

/-- Direct rest-settling projection for vector rests. -/
theorem matchRule_vectorRests_settled {rule : RewriteRule} {source : Pattern} {found : Bindings}
    (matched : found ∈ matchRule rule source) :
    Settled found (vectorRests rule.left) :=
  (matchRule_binds matched).2.1

/-- Direct rest-settling projection for bag and set rests. -/
theorem matchRule_bagRests_settled {rule : RewriteRule} {source : Pattern} {found : Bindings}
    (matched : found ∈ matchRule rule source) :
    BagSettled found (bagRests rule.left) :=
  (matchRule_binds matched).2.2

/-- Unified kinded-rest form matching `StepPremises.kindedRests` directly. -/
theorem matchRule_kindedRests_settled {rule : RewriteRule} {source : Pattern} {found : Bindings}
    (matched : found ∈ matchRule rule source) :
    BagSettled found ((vectorRests rule.left).map (·, .vec) ++ bagRests rule.left) := by
  obtain ⟨-, vecSettled, bagSettled⟩ := matchRule_binds matched
  intro pair member
  rcases List.mem_append.mp member with inVec | inBag
  · obtain ⟨name, inside, rfl⟩ := List.mem_map.mp inVec
    exact vecSettled name inside
  · exact bagSettled pair inBag

/-! ## Positive and negative controls -/

section Controls

def captureVecRule : RewriteRule :=
  { name := "captureVec"
    typeContext := []
    premises := []
    left := .lambda none (.collection .vec [.fvar "x"] (some "xs"))
    right := .fvar "xs"
    bindings := none }

/-- Positive control (capture reading under a binder): vector rest `"xs"` is settled to a closed vector. -/
theorem capture_vectorRest_settled :
    ∃ found ∈ matchRule captureVecRule (.lambda none (.collection .vec [.bvar 0, .apply "a" []] none)),
      Settled found (vectorRests captureVecRule.left) := by
  have h : [("xs", .collection .vec [.apply "a" []] none), ("x", .bvar 0)] ∈
      matchRule captureVecRule (.lambda none (.collection .vec [.bvar 0, .apply "a" []] none)) := by
    decide
  exact ⟨_, h, matchRule_vectorRests_settled h⟩

def declaredBagSpec : RuleBindingSpec :=
  { dependencies := [("rest", [.base "T"])]
    occurrences := [{ name := "rest", site := .left, path := [0, 0], arguments := [.bvar 0] }] }

def declaredBagRule : RewriteRule :=
  { name := "declaredBag"
    typeContext := []
    premises := []
    left := .lambda none (.collection .hashBag [] (some "rest"))
    right := .fvar "rest"
    bindings := some declaredBagSpec }

/-- Positive control (declared `RuleBindingSpec` under a binder): bag rest `"rest"` is settled to a closed bag. -/
theorem declared_bagRest_settled :
    ∃ found ∈ matchRule declaredBagRule (.lambda none (.collection .hashBag [.bvar 0] none)),
      BagSettled found (bagRests declaredBagRule.left) := by
  have h : [("rest", .collection .hashBag [.bvar 0] none)] ∈
      matchRule declaredBagRule (.lambda none (.collection .hashBag [.bvar 0] none)) := by
    decide
  exact ⟨_, h, matchRule_bagRests_settled h⟩

def adversarialReading : OccurrenceReading := fun _ _ _ _ => some (.apply "NotAVec" [])

/-- Negative control: without `PreservesClosedCollections`, `matchPatternReading` can return bindings that
do NOT settle a vector rest. -/
theorem nonPreserving_reading_not_settled :
    ∃ found ∈ matchPatternReading (· == ·) adversarialReading [] 0 (.collection .vec [] (some "xs"))
        (.collection .vec [] none),
      ¬ Settled found (vectorRests (.collection .vec [] (some "xs"))) := by
  refine ⟨[("xs", .apply "NotAVec" [])], by decide, ?_⟩
  intro settled
  obtain ⟨tail, eq⟩ := settled "xs" (by simp [vectorRests])
  simp at eq

end Controls

end Mettapedia.GSLT.Compilation.Uniform.ReferenceRestMatching
