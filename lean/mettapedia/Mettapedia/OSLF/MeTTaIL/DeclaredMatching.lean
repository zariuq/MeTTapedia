import Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation

/-!
# Plain matching of a linear side is scoped matching

The plain matcher (`Match.matchPattern`) binds each metavariable occurrence to the raw subterm it meets and merges the
bindings of the parts. The scoped matcher (`ScopedRuleMatching.matchAtWith`) reads, at each occurrence, the
contextual value that the occurrence's declared arguments recover from that subterm at its binder depth in the ambient
context (`occurrenceCapture`), and extends an assignment with it.

On a linear pattern, against a term whose collections carry no rest (`Pattern.restFree`), the scoped matcher reaches
every plain match whose bound occurrences all read a contextual value, with an assignment giving each occurrence the
value it reads and leaving every other name as it was (`simulates_matchPattern`, `matchAtWith_of_matchPattern`); at a
rule's left side it starts from the empty assignment (`matchRuleAt_of_matchPattern`). Both matchers choose bag
elements in one order and bind a collection's remaining elements to its rest at the child address after the explicit
elements, so the scoped matcher follows the plain match's choices. Linearity makes every merge of plain bindings and
every extension of the scoped assignment meet a fresh name, whatever the comparison of repeated bodies.
-/

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

/-- **The contextual value an occurrence reads from a value**: the occurrence's declared arguments recover it at its
binder depth in the ambient context. -/
def occurrenceCapture (rule : RewriteRule) (spec : RuleBindingSpec) (ambient : Nat) (site : RulePatternSite)
    (entry : SpineOccurrence) (value : Pattern) : Option ContextualValue := do
  let dependencies ← dependencies? spec entry.occurrence.name
  let arguments ← arguments? rule spec entry.occurrence.name site entry.occurrence.path
  recoverValue? dependencies ambient entry.depth arguments value

/-- A capture at an occurrence extends the assignment with the contextual value the occurrence reads. -/
theorem captureWith?_eq_bind_occurrenceCapture (compare : String → Pattern → Pattern → Bool) (rule : RewriteRule)
    (spec : RuleBindingSpec) (ambient : Nat) (site : RulePatternSite) (entry : SpineOccurrence)
    (assignment : Assignment) (value : Pattern) :
    captureWith? compare rule spec ambient entry.depth site entry.occurrence.path assignment entry.occurrence.name
        value =
      (occurrenceCapture rule spec ambient site entry value).bind
        (assignWith compare assignment entry.occurrence.name) := by
  simp only [captureWith?, occurrenceCapture, Option.bind_eq_bind, Option.bind_assoc]

/-! ## Merged bindings -/

/-- **A merge reads a name from its left bindings first**, and from its right bindings when the left leaves it
unbound. -/
theorem lookup_of_mergeBindings_eq_some : ∀ {left right merged : Bindings},
    mergeBindings left right = some merged →
      ∀ name, merged.lookup name = (left.lookup name).or (right.lookup name)
  | left, [], merged, mergedEq, name => by
      simp only [mergeBindings, List.foldlM_nil, Option.pure_def, Option.some.injEq] at mergedEq
      subst mergedEq
      simp [Bindings.lookup]
  | left, (key, value) :: right, merged, mergedEq, name => by
      simp only [mergeBindings, List.foldlM_cons] at mergedEq
      cases found : left.find? (fun entry => entry.1 == key) with
      | none =>
          rw [found] at mergedEq
          have later := lookup_of_mergeBindings_eq_some (left := (key, value) :: left) mergedEq name
          rw [later]
          by_cases same : key = name
          · subst same
            simp [Bindings.lookup, found]
          · simp [Bindings.lookup, same]
      | some prior =>
          rw [found] at mergedEq
          obtain ⟨priorKey, existing⟩ := prior
          by_cases agree : (existing == value) = true
          · simp only [agree, ite_true, Option.bind_eq_bind, Option.bind_some] at mergedEq
            have later := lookup_of_mergeBindings_eq_some (left := left) mergedEq name
            rw [later]
            by_cases same : key = name
            · subst same
              have present : left.lookup key = some existing := by simp [Bindings.lookup, found]
              simp [present]
            · simp [Bindings.lookup, same]
          · simp [agree] at mergedEq

/-- A merge keeps only entries of its two sides. -/
theorem mem_of_mergeBindings_eq_some : ∀ {left right merged : Bindings},
    mergeBindings left right = some merged → ∀ entry ∈ merged, entry ∈ left ∨ entry ∈ right
  | left, [], merged, mergedEq, entry, member => by
      simp only [mergeBindings, List.foldlM_nil, Option.pure_def, Option.some.injEq] at mergedEq
      subst mergedEq
      exact .inl member
  | left, (key, value) :: right, merged, mergedEq, entry, member => by
      simp only [mergeBindings, List.foldlM_cons] at mergedEq
      cases found : left.find? (fun entry => entry.1 == key) with
      | none =>
          rw [found] at mergedEq
          rcases mem_of_mergeBindings_eq_some (left := (key, value) :: left) mergedEq entry member with
            inLeft | inRight
          · rcases List.mem_cons.mp inLeft with rfl | inLeft
            · exact .inr List.mem_cons_self
            · exact .inl inLeft
          · exact .inr (List.mem_cons_of_mem _ inRight)
      | some prior =>
          rw [found] at mergedEq
          obtain ⟨priorKey, existing⟩ := prior
          by_cases agree : (existing == value) = true
          · simp only [agree, ite_true, Option.bind_eq_bind, Option.bind_some] at mergedEq
            rcases mem_of_mergeBindings_eq_some (left := left) mergedEq entry member with inLeft | inRight
            · exact .inl inLeft
            · exact .inr (List.mem_cons_of_mem _ inRight)
          · simp [agree] at mergedEq

/-- Bindings whose names all lie in `names` leave every other name unbound. -/
theorem lookup_eq_none_of_names {bindings : Bindings} {names : List String}
    (within : ∀ entry ∈ bindings, entry.1 ∈ names) {name : String} (outside : name ∉ names) :
    bindings.lookup name = none := by
  simp only [Bindings.lookup, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  intro entry member same
  exact outside (same ▸ within entry member)

/-! ## Names of occurrences and of plain bindings -/

mutual
/-- **Every occurrence of a pattern is of one of its metavariables.** -/
theorem mem_freeFvarNames_of_mem_spineOccurrences (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern),
      ∀ entry ∈ spineOccurrences capture site path depth pattern, entry.occurrence.name ∈ pattern.freeFvarNames
  | _, _, .bvar _, _, inside => by simp [spineOccurrences] at inside
  | _, _, .fvar _, entry, inside => by
      simp only [spineOccurrences, List.mem_singleton] at inside
      subst inside
      simp [Pattern.freeFvarNames]
  | path, depth, .apply _ arguments, entry, inside => by
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap]
      exact mem_freeFvarNames_of_mem_spineOccurrencesList capture site path depth 0 arguments entry
        (by simpa [spineOccurrences] using inside)
  | path, depth, .lambda _ body, entry, inside => by
      simp only [Pattern.freeFvarNames]
      exact mem_freeFvarNames_of_mem_spineOccurrences capture site (path ++ [0]) (depth + 1) body entry
        (by simpa [spineOccurrences] using inside)
  | path, depth, .multiLambda arity _ body, entry, inside => by
      simp only [Pattern.freeFvarNames]
      exact mem_freeFvarNames_of_mem_spineOccurrences capture site (path ++ [0]) (depth + arity) body entry
        (by simpa [spineOccurrences] using inside)
  | path, depth, .subst body replacement, entry, inside => by
      simp only [spineOccurrences, List.mem_append] at inside
      simp only [Pattern.freeFvarNames, List.mem_append]
      rcases inside with inBody | inReplacement
      · exact .inl (mem_freeFvarNames_of_mem_spineOccurrences capture site _ _ body entry inBody)
      · exact .inr (mem_freeFvarNames_of_mem_spineOccurrences capture site _ _ replacement entry inReplacement)
  | path, depth, .collection kind elements rest, entry, inside => by
      simp only [spineOccurrences, List.mem_append, List.mem_map, Option.mem_toList] at inside
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap, List.mem_append, Option.mem_toList]
      rcases inside with inElements | ⟨name, named, rfl⟩
      · exact .inl (mem_freeFvarNames_of_mem_spineOccurrencesList capture site path depth 0 elements entry inElements)
      · exact .inr named

/-- The occurrences of a list of patterns are of their metavariables. -/
theorem mem_freeFvarNames_of_mem_spineOccurrencesList (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth start : Nat) (patterns : List Pattern),
      ∀ entry ∈ spineOccurrencesList capture site path depth start patterns,
        entry.occurrence.name ∈ patterns.flatMap Pattern.freeFvarNames
  | _, _, _, [], _, inside => by simp [spineOccurrencesList] at inside
  | path, depth, start, pattern :: patterns, entry, inside => by
      simp only [spineOccurrencesList, List.mem_append] at inside
      simp only [List.flatMap_cons, List.mem_append]
      rcases inside with here | later
      · exact .inl (mem_freeFvarNames_of_mem_spineOccurrences capture site _ _ pattern entry here)
      · exact .inr (mem_freeFvarNames_of_mem_spineOccurrencesList capture site path depth (start + 1) patterns entry
          later)
end

mutual
/-- **Every name bound by a plain match of a pattern is one of its metavariables.** -/
theorem mem_freeFvarNames_of_mem_matchPattern :
    ∀ (pattern target : Pattern) (bindings : Bindings), bindings ∈ matchPattern pattern target →
      ∀ entry ∈ bindings, entry.1 ∈ pattern.freeFvarNames
  | .fvar name, target, bindings, matched => by
      simp only [matchPattern, List.mem_singleton] at matched
      subst matched
      simp [Pattern.freeFvarNames]
  | .bvar _, target, bindings, matched => by
      cases target <;> simp [matchPattern] at matched
      obtain ⟨-, rfl⟩ := matched
      simp
  | .apply _ patterns, target, bindings, matched => by
      cases target <;> simp [matchPattern] at matched
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap]
      exact mem_freeFvarNames_of_mem_matchArgs patterns _ bindings matched.2
  | .lambda _ body, target, bindings, matched => by
      cases target <;> simp [matchPattern] at matched
      exact mem_freeFvarNames_of_mem_matchPattern body _ bindings matched
  | .multiLambda _ _ body, target, bindings, matched => by
      cases target <;> simp [matchPattern] at matched
      exact mem_freeFvarNames_of_mem_matchPattern body _ bindings matched.2
  | .subst body replacement, target, bindings, matched => by
      cases target <;> simp [matchPattern] at matched
      obtain ⟨first, firstMatched, second, secondMatched, merged⟩ := matched
      intro entry member
      simp only [Pattern.freeFvarNames, List.mem_append]
      rcases mem_of_mergeBindings_eq_some merged entry member with inFirst | inSecond
      · exact .inl (mem_freeFvarNames_of_mem_matchPattern body _ first firstMatched entry inFirst)
      · exact .inr (mem_freeFvarNames_of_mem_matchPattern replacement _ second secondMatched entry inSecond)
  | .collection kind patterns rest, target, bindings, matched => by
      cases target
      case collection actualKind targets actualRest =>
        intro entry member
        simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap]
        by_cases vector : kind = .vec
        · subst vector
          cases rest with
          | none =>
              simp [matchPattern] at matched
              simpa using mem_freeFvarNames_of_mem_matchArgs patterns targets bindings matched.2 entry member
          | some name =>
              simp [matchPattern] at matched
              obtain ⟨-, first, firstMatched, merged⟩ := matched
              rcases mem_of_mergeBindings_eq_some merged entry member with inFirst | inRest
              · exact List.mem_append_left _
                  (mem_freeFvarNames_of_mem_matchArgs patterns _ first firstMatched entry inFirst)
              · simp only [List.mem_singleton] at inRest
                subst inRest
                simp
        · cases rest <;> simp [matchPattern, vector] at matched <;>
            exact mem_freeFvarNames_of_mem_matchBag patterns _ kind targets bindings matched.2 entry member
      all_goals simp [matchPattern] at matched
termination_by pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

/-- Every name bound by a plain match of a row is one of its metavariables. -/
theorem mem_freeFvarNames_of_mem_matchArgs :
    ∀ (patterns targets : List Pattern) (bindings : Bindings), bindings ∈ matchArgs patterns targets →
      ∀ entry ∈ bindings, entry.1 ∈ patterns.flatMap Pattern.freeFvarNames
  | [], [], bindings, matched => by
      simp only [matchArgs, List.mem_singleton] at matched
      subst matched
      simp
  | [], _ :: _, _, matched => by simp [matchArgs] at matched
  | _ :: _, [], _, matched => by simp [matchArgs] at matched
  | pattern :: patterns, target :: targets, bindings, matched => by
      simp only [matchArgs, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨first, firstMatched, second, secondMatched, merged⟩ := matched
      intro entry member
      simp only [List.flatMap_cons, List.mem_append]
      rcases mem_of_mergeBindings_eq_some merged entry member with inFirst | inSecond
      · exact .inl (mem_freeFvarNames_of_mem_matchPattern pattern target first firstMatched entry inFirst)
      · exact .inr (mem_freeFvarNames_of_mem_matchArgs patterns targets second secondMatched entry inSecond)
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec

/-- Every name bound by a plain match of a bag is one of its metavariables or its rest. -/
theorem mem_freeFvarNames_of_mem_matchBag :
    ∀ (patterns : List Pattern) (rest : Option String) (kind : CollType) (targets : List Pattern)
      (bindings : Bindings), bindings ∈ matchBag patterns rest kind targets →
        ∀ entry ∈ bindings, entry.1 ∈ patterns.flatMap Pattern.freeFvarNames ++ rest.toList
  | [], none, _, targets, bindings, matched => by
      simp [matchBag] at matched
      obtain ⟨-, rfl⟩ := matched
      simp
  | [], some name, kind, targets, bindings, matched => by
      simp only [matchBag, List.mem_singleton] at matched
      subst matched
      simp
  | pattern :: patterns, rest, kind, targets, bindings, matched => by
      simp only [matchBag, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨⟨target, selected⟩, -, first, firstMatched, second, secondMatched, merged⟩ := matched
      intro entry member
      simp only [List.flatMap_cons, List.mem_append, List.append_assoc]
      rcases mem_of_mergeBindings_eq_some merged entry member with inFirst | inSecond
      · exact .inl (mem_freeFvarNames_of_mem_matchPattern pattern target first firstMatched entry inFirst)
      · have later := mem_freeFvarNames_of_mem_matchBag patterns rest kind _ second secondMatched entry inSecond
        simpa only [List.mem_append] using Or.inr later
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec
end

/-! ## Scoped steps that reproduce plain bindings -/

/-- **A scoped matching step reproduces plain bindings at occurrences.** From every assignment leaving `names`
unassigned, when each occurrence of `entries` bound by `bindings` reads a contextual value from its binding, `step`
reaches an assignment that gives each such occurrence that contextual value and agrees with the start outside
`names`. -/
def Simulates (rule : RewriteRule) (spec : RuleBindingSpec) (ambient : Nat) (site : RulePatternSite)
    (names : List String) (entries : List SpineOccurrence) (bindings : Bindings)
    (step : Assignment → List Assignment) : Prop :=
  ∀ assignment : Assignment, (∀ name ∈ names, lookup assignment name = none) →
    (∀ entry ∈ entries, ∀ value, bindings.lookup entry.occurrence.name = some value →
      (occurrenceCapture rule spec ambient site entry value).isSome) →
    ∃ extended ∈ step assignment,
      (∀ entry ∈ entries, ∀ value, bindings.lookup entry.occurrence.name = some value →
        lookup extended entry.occurrence.name = occurrenceCapture rule spec ambient site entry value) ∧
      ∀ name, name ∉ names → lookup extended name = lookup assignment name

section Simulation

variable {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat} {site : RulePatternSite}

/-- A step with more results reproduces what a smaller one does. -/
theorem Simulates.mono {names : List String} {entries : List SpineOccurrence} {bindings : Bindings}
    {step larger : Assignment → List Assignment}
    (simulates : Simulates rule spec ambient site names entries bindings step)
    (within : ∀ assignment, ∀ extended ∈ step assignment, extended ∈ larger assignment) :
    Simulates rule spec ambient site names entries bindings larger := by
  intro assignment unassigned reads
  obtain ⟨extended, member, captures, frame⟩ := simulates assignment unassigned reads
  exact ⟨extended, within assignment extended member, captures, frame⟩

/-- **Steps on disjoint names compose**: running the second step from every result of the first reproduces the merge
of the bindings each reproduces. -/
theorem Simulates.seq {firstNames secondNames : List String} {firstEntries secondEntries : List SpineOccurrence}
    {first second bindings : Bindings} {firstStep secondStep : Assignment → List Assignment}
    (disjoint : firstNames.Disjoint secondNames)
    (firstOccurs : ∀ entry ∈ firstEntries, entry.occurrence.name ∈ firstNames)
    (secondOccurs : ∀ entry ∈ secondEntries, entry.occurrence.name ∈ secondNames)
    (firstBound : ∀ entry ∈ first, entry.1 ∈ firstNames)
    (secondBound : ∀ entry ∈ second, entry.1 ∈ secondNames)
    (merged : mergeBindings first second = some bindings)
    (firstSimulates : Simulates rule spec ambient site firstNames firstEntries first firstStep)
    (secondSimulates : Simulates rule spec ambient site secondNames secondEntries second secondStep) :
    Simulates rule spec ambient site (firstNames ++ secondNames) (firstEntries ++ secondEntries) bindings
      fun assignment => (firstStep assignment).flatMap secondStep := by
  intro assignment unassigned reads
  have lookups := lookup_of_mergeBindings_eq_some merged
  have firstOnly : ∀ name, name ∈ firstNames → bindings.lookup name = first.lookup name := by
    intro name inside
    rw [lookups, lookup_eq_none_of_names secondBound (disjoint inside), Option.or_none]
  have secondOnly : ∀ name, name ∈ secondNames → bindings.lookup name = second.lookup name := by
    intro name inside
    rw [lookups, lookup_eq_none_of_names firstBound fun inFirst => disjoint inFirst inside, Option.none_or]
  obtain ⟨found, foundMember, firstCaptures, firstFrame⟩ := firstSimulates assignment
    (fun name inside => unassigned name (List.mem_append_left _ inside))
    (fun entry inside value bound => reads entry (List.mem_append_left _ inside) value
      (by rw [firstOnly _ (firstOccurs entry inside), bound]))
  obtain ⟨extended, extendedMember, secondCaptures, secondFrame⟩ := secondSimulates found
    (fun name inside => by
      rw [firstFrame name fun inFirst => disjoint inFirst inside]
      exact unassigned name (List.mem_append_right _ inside))
    (fun entry inside value bound => reads entry (List.mem_append_right _ inside) value
      (by rw [secondOnly _ (secondOccurs entry inside), bound]))
  refine ⟨extended, List.mem_flatMap.mpr ⟨found, foundMember, extendedMember⟩, ?_, ?_⟩
  · intro entry inside value bound
    rcases List.mem_append.mp inside with inFirst | inSecond
    · have named := firstOccurs entry inFirst
      rw [secondFrame _ (disjoint named)]
      exact firstCaptures entry inFirst value (by rw [← firstOnly _ named, bound])
    · exact secondCaptures entry inSecond value (by rw [← secondOnly _ (secondOccurs entry inSecond), bound])
  · intro name outside
    rw [secondFrame name fun inSecond => outside (List.mem_append_right _ inSecond),
      firstFrame name fun inFirst => outside (List.mem_append_left _ inFirst)]

/-- **A capture at an occurrence reproduces its binding.** -/
theorem simulates_captureWith? (compare : String → Pattern → Pattern → Bool) (entry : SpineOccurrence)
    (value : Pattern) :
    Simulates rule spec ambient site [entry.occurrence.name] [entry] [(entry.occurrence.name, value)]
      fun assignment => (captureWith? compare rule spec ambient entry.depth site entry.occurrence.path assignment
        entry.occurrence.name value).toList := by
  intro assignment unassigned reads
  obtain ⟨contextual, captured⟩ := Option.isSome_iff_exists.mp
    (reads entry List.mem_cons_self value (by simp [Bindings.lookup]))
  have fresh := unassigned entry.occurrence.name List.mem_cons_self
  refine ⟨(entry.occurrence.name, contextual) :: assignment, ?_, ?_, ?_⟩
  · simp [captureWith?_eq_bind_occurrenceCapture, captured, assignWith, fresh]
  · intro other inside read bound
    rw [List.mem_singleton] at inside
    subst inside
    simp only [Bindings.lookup, List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at bound
    subst bound
    simp [lookup, captured]
  · intro name outside
    have differ : (entry.occurrence.name == name) = false :=
      beq_false_of_ne fun same => outside (List.mem_singleton.mpr same.symm)
    simp [lookup, differ]

/-! ## Plain matching of a linear pattern is scoped matching -/

mutual
/-- **A plain match of a linear pattern is a scoped match**: at child address `path` under `depth` binders, the scoped
matcher reproduces every plain match of a linear pattern against a term whose collections carry no rest. -/
theorem simulates_matchPattern (compare : String → Pattern → Pattern → Bool) (capture : String → Nat) :
    ∀ (pattern target : Pattern) (path : List Nat) (depth : Nat) (bindings : Bindings),
      bindings ∈ matchPattern pattern target → pattern.freeFvarNames.Nodup → target.restFree = true →
      Simulates rule spec ambient site pattern.freeFvarNames (spineOccurrences capture site path depth pattern)
        bindings fun assignment => matchAtWith compare rule spec ambient site path depth assignment pattern target
  | .fvar name, target, path, depth, bindings, matched, _, _ => by
      simp only [matchPattern, List.mem_singleton] at matched
      subst matched
      simp only [Pattern.freeFvarNames, spineOccurrences]
      exact (simulates_captureWith? compare ⟨⟨name, site, path, captureSpine (capture name) depth⟩, depth, none⟩
        target).mono fun _ _ member => by simpa only [matchAtWith] using member
  | .bvar expected, target, path, depth, bindings, matched, _, _ => by
      cases target
      case bvar actual =>
        simp [matchPattern] at matched
        obtain ⟨rfl, rfl⟩ := matched
        intro assignment _ _
        exact ⟨assignment, by simp [matchAtWith], by simp [spineOccurrences], fun _ _ => rfl⟩
      all_goals simp [matchPattern] at matched
  | .apply label patterns, target, path, depth, bindings, matched, linear, restFree => by
      cases target
      case apply actualLabel targets =>
        simp [matchPattern] at matched
        obtain ⟨⟨rfl, -⟩, matched⟩ := matched
        simp only [Pattern.restFree, Pattern.restFreeList_iff] at restFree
        simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap] at linear ⊢
        simp only [spineOccurrences]
        exact (simulates_matchArgs compare capture patterns targets path depth 0 bindings matched linear
          restFree).mono fun _ _ member => by simpa [matchAtWith] using member
      all_goals simp [matchPattern] at matched
  | .lambda binder body, target, path, depth, bindings, matched, linear, restFree => by
      cases target
      case lambda actualBinder targetBody =>
        simp only [matchPattern] at matched
        simp only [Pattern.restFree] at restFree
        simp only [Pattern.freeFvarNames] at linear ⊢
        simp only [spineOccurrences]
        exact (simulates_matchPattern compare capture body targetBody (path ++ [0]) (depth + 1) bindings matched
          linear restFree).mono fun _ _ member => by simpa only [matchAtWith] using member
      all_goals simp [matchPattern] at matched
  | .multiLambda arity binders body, target, path, depth, bindings, matched, linear, restFree => by
      cases target
      case multiLambda actualArity actualBinders targetBody =>
        simp [matchPattern] at matched
        obtain ⟨rfl, matched⟩ := matched
        simp only [Pattern.restFree] at restFree
        simp only [Pattern.freeFvarNames] at linear ⊢
        simp only [spineOccurrences]
        exact (simulates_matchPattern compare capture body targetBody (path ++ [0]) (depth + arity) bindings matched
          linear restFree).mono fun _ _ member => by simpa [matchAtWith] using member
      all_goals simp [matchPattern] at matched
  | .subst body replacement, target, path, depth, bindings, matched, linear, restFree => by
      cases target
      case subst targetBody targetReplacement =>
        simp only [matchPattern, List.mem_flatMap, List.mem_filterMap] at matched
        obtain ⟨first, firstMatched, second, secondMatched, merged⟩ := matched
        simp only [Pattern.restFree, Bool.and_eq_true] at restFree
        simp only [Pattern.freeFvarNames] at linear ⊢
        simp only [spineOccurrences]
        exact (Simulates.seq (List.disjoint_of_nodup_append linear)
          (mem_freeFvarNames_of_mem_spineOccurrences capture site _ _ body)
          (mem_freeFvarNames_of_mem_spineOccurrences capture site _ _ replacement)
          (mem_freeFvarNames_of_mem_matchPattern body targetBody first firstMatched)
          (mem_freeFvarNames_of_mem_matchPattern replacement targetReplacement second secondMatched) merged
          (simulates_matchPattern compare capture body targetBody (path ++ [0]) (depth + 1) first firstMatched
            (List.Nodup.of_append_left linear) restFree.1)
          (simulates_matchPattern compare capture replacement targetReplacement (path ++ [1]) depth second
            secondMatched (List.Nodup.of_append_right linear) restFree.2)).mono
          fun _ _ member => by simpa only [matchAtWith] using member
      all_goals simp [matchPattern] at matched
  | .collection kind patterns rest, target, path, depth, bindings, matched, linear, restFree => by
      cases target
      case collection actualKind targets actualRest =>
        simp only [Pattern.restFree, Bool.and_eq_true, Pattern.restFreeList_iff, Option.isNone_iff_eq_none]
          at restFree
        obtain ⟨rfl, elementsFree⟩ := restFree
        by_cases vector : kind = .vec
        · subst vector
          cases rest with
          | none =>
              simp [matchPattern] at matched
              obtain ⟨rfl, matched⟩ := matched
              simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap, Option.toList_none,
                List.append_nil] at linear ⊢
              simp only [spineOccurrences, Option.toList_none, List.map_nil, List.append_nil]
              exact (simulates_matchArgs compare capture patterns targets path depth 0 bindings matched linear
                elementsFree).mono fun _ _ member => by simpa [matchAtWith] using member
          | some name =>
              simp [matchPattern] at matched
              obtain ⟨rfl, first, firstMatched, merged⟩ := matched
              simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap, Option.toList_some] at linear ⊢
              simp only [spineOccurrences, Option.toList_some, List.map_cons, List.map_nil]
              exact (Simulates.seq (List.disjoint_of_nodup_append linear)
                (mem_freeFvarNames_of_mem_spineOccurrencesList capture site path depth 0 patterns)
                (fun entry inside => by
                  rw [List.mem_singleton] at inside
                  subst inside
                  exact List.mem_singleton_self _)
                (mem_freeFvarNames_of_mem_matchArgs patterns _ first firstMatched)
                (fun entry inside => by
                  rw [List.mem_singleton] at inside
                  subst inside
                  exact List.mem_singleton_self _)
                merged
                (simulates_matchArgs compare capture patterns (targets.take patterns.length) path depth 0 first
                  firstMatched (List.Nodup.of_append_left linear)
                  fun target inside => elementsFree target (List.mem_of_mem_take inside))
                (simulates_captureWith? compare
                  ⟨⟨name, site, path ++ [patterns.length], captureSpine (capture name) depth⟩, depth, some .vec⟩
                  (.collection .vec (targets.drop patterns.length) none))).mono
                fun _ _ member => by
                  simpa [matchAtWith, List.filterMap_eq_flatMap_toList, captureRestWith?] using member
        · have bagMatched : kind = actualKind ∧ bindings ∈ matchBag patterns rest kind targets := by
            cases rest <;> simpa [matchPattern, vector] using matched
          obtain ⟨rfl, bagMatched⟩ := bagMatched
          simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap] at linear ⊢
          have bag := simulates_matchBag compare capture patterns rest kind targets path depth 0 bindings bagMatched
            linear elementsFree
          simp only [Nat.zero_add] at bag
          simp only [spineOccurrences]
          exact bag.mono fun _ _ member => by cases rest <;> simpa [matchAtWith, vector] using member
      all_goals simp [matchPattern] at matched
termination_by pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

/-- **A plain match of a linear row is a scoped match**, the `index`-th pattern at child address `index`. -/
theorem simulates_matchArgs (compare : String → Pattern → Pattern → Bool) (capture : String → Nat) :
    ∀ (patterns targets : List Pattern) (path : List Nat) (depth index : Nat) (bindings : Bindings),
      bindings ∈ matchArgs patterns targets → (patterns.flatMap Pattern.freeFvarNames).Nodup →
      (∀ target ∈ targets, target.restFree = true) →
      Simulates rule spec ambient site (patterns.flatMap Pattern.freeFvarNames)
        (spineOccurrencesList capture site path depth index patterns) bindings
        fun assignment => matchArgsAtWith compare rule spec ambient site path depth assignment index patterns targets
  | [], [], path, depth, index, bindings, matched, _, _ => by
      simp only [matchArgs, List.mem_singleton] at matched
      subst matched
      intro assignment _ _
      exact ⟨assignment, by simp [matchArgsAtWith], by simp [spineOccurrencesList], fun _ _ => rfl⟩
  | [], _ :: _, _, _, _, _, matched, _, _ => by simp [matchArgs] at matched
  | _ :: _, [], _, _, _, _, matched, _, _ => by simp [matchArgs] at matched
  | pattern :: patterns, target :: targets, path, depth, index, bindings, matched, linear, restFree => by
      simp only [matchArgs, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨first, firstMatched, second, secondMatched, merged⟩ := matched
      simp only [List.flatMap_cons] at linear ⊢
      simp only [spineOccurrencesList]
      exact (Simulates.seq (List.disjoint_of_nodup_append linear)
        (mem_freeFvarNames_of_mem_spineOccurrences capture site _ _ pattern)
        (mem_freeFvarNames_of_mem_spineOccurrencesList capture site path depth (index + 1) patterns)
        (mem_freeFvarNames_of_mem_matchPattern pattern target first firstMatched)
        (mem_freeFvarNames_of_mem_matchArgs patterns targets second secondMatched) merged
        (simulates_matchPattern compare capture pattern target (path ++ [index]) depth first firstMatched
          (List.Nodup.of_append_left linear) (restFree target List.mem_cons_self))
        (simulates_matchArgs compare capture patterns targets path depth (index + 1) second secondMatched
          (List.Nodup.of_append_right linear) fun other inside => restFree other (List.mem_cons_of_mem _ inside))).mono
        fun _ _ member => by simpa only [matchArgsAtWith] using member
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec

/-- **A plain match of a linear bag is a scoped match**: both matchers choose the elements in one order, and bind the
remaining elements to the rest at the child address after the explicit elements. -/
theorem simulates_matchBag (compare : String → Pattern → Pattern → Bool) (capture : String → Nat) :
    ∀ (patterns : List Pattern) (rest : Option String) (kind : CollType) (targets : List Pattern) (path : List Nat)
      (depth index : Nat) (bindings : Bindings),
      bindings ∈ matchBag patterns rest kind targets →
      (patterns.flatMap Pattern.freeFvarNames ++ rest.toList).Nodup →
      (∀ target ∈ targets, target.restFree = true) →
      Simulates rule spec ambient site (patterns.flatMap Pattern.freeFvarNames ++ rest.toList)
        (spineOccurrencesList capture site path depth index patterns ++ rest.toList.map fun name =>
          ⟨⟨name, site, path ++ [index + patterns.length], captureSpine (capture name) depth⟩, depth,
            some kind⟩)
        bindings
        fun assignment =>
          matchBagAtWith compare rule spec ambient site path depth assignment index patterns rest kind targets
  | [], none, kind, targets, path, depth, index, bindings, matched, _, _ => by
      simp [matchBag] at matched
      obtain ⟨empty, rfl⟩ := matched
      intro assignment _ _
      exact ⟨assignment, by simp [matchBagAtWith, empty], by simp [spineOccurrencesList], fun _ _ => rfl⟩
  | [], some name, kind, targets, path, depth, index, bindings, matched, _, _ => by
      simp only [matchBag, List.mem_singleton] at matched
      subst matched
      simp only [List.flatMap_nil, List.nil_append, spineOccurrencesList, Option.toList_some, List.map_cons,
        List.map_nil, List.length_nil, Nat.add_zero]
      exact (simulates_captureWith? compare
        ⟨⟨name, site, path ++ [index], captureSpine (capture name) depth⟩, depth, some kind⟩
        (.collection kind targets none)).mono fun _ _ member => by
          simpa [matchBagAtWith, captureRestWith?] using member
  | pattern :: patterns, rest, kind, targets, path, depth, index, bindings, matched, linear, restFree => by
      simp only [matchBag, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨⟨target, selected⟩, chosen, first, firstMatched, second, secondMatched, merged⟩ := matched
      simp only [List.flatMap_cons, List.append_assoc] at linear ⊢
      simp only [spineOccurrencesList, List.append_assoc, List.length_cons,
        show index + (patterns.length + 1) = index + 1 + patterns.length by omega]
      exact (Simulates.seq (List.disjoint_of_nodup_append linear)
        (mem_freeFvarNames_of_mem_spineOccurrences capture site _ _ pattern)
        (fun entry inside => by
          rcases List.mem_append.mp inside with inside | inside
          · exact List.mem_append_left _
              (mem_freeFvarNames_of_mem_spineOccurrencesList capture site path depth (index + 1) patterns entry
                inside)
          · simp only [List.mem_map, Option.mem_toList] at inside
            obtain ⟨name, named, rfl⟩ := inside
            simp [named])
        (mem_freeFvarNames_of_mem_matchPattern pattern target first firstMatched)
        (mem_freeFvarNames_of_mem_matchBag patterns rest kind _ second secondMatched) merged
        (simulates_matchPattern compare capture pattern target (path ++ [index]) depth first firstMatched
          (List.Nodup.of_append_left linear) (restFree target (List.fst_mem_of_mem_zipIdx chosen)))
        (simulates_matchBag compare capture patterns rest kind (targets.eraseIdx selected) path depth (index + 1)
          second secondMatched (List.Nodup.of_append_right linear)
          fun other inside => restFree other (List.mem_of_mem_eraseIdx inside))).mono
        fun _ _ member => by
          simp only [matchBagAtWith]
          exact List.mem_flatMap.mpr ⟨(target, selected), chosen, member⟩
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec
end

end Simulation

/-- **A plain match of a linear pattern is a scoped match**: from an assignment leaving the pattern's metavariables
unassigned, against a term whose collections carry no rest, when every occurrence bound by the plain match reads a
contextual value, the scoped matcher reaches an assignment giving each such occurrence that value and agreeing with
the start on every other name. -/
theorem matchAtWith_of_matchPattern {compare : String → Pattern → Pattern → Bool} {rule : RewriteRule}
    {spec : RuleBindingSpec} {ambient : Nat} {site : RulePatternSite} {pattern target : Pattern} {path : List Nat}
    {depth : Nat} {assignment : Assignment} {bindings : Bindings}
    (matched : bindings ∈ matchPattern pattern target) (linear : pattern.freeFvarNames.Nodup)
    (unassigned : ∀ name ∈ pattern.freeFvarNames, lookup assignment name = none)
    (restFree : target.restFree = true)
    (reads : ∀ entry ∈ spineOccurrences (fun _ => 0) site path depth pattern, ∀ value,
      bindings.lookup entry.occurrence.name = some value →
        (occurrenceCapture rule spec ambient site entry value).isSome) :
    ∃ extended ∈ matchAtWith compare rule spec ambient site path depth assignment pattern target,
      (∀ entry ∈ spineOccurrences (fun _ => 0) site path depth pattern, ∀ value,
        bindings.lookup entry.occurrence.name = some value →
          lookup extended entry.occurrence.name = occurrenceCapture rule spec ambient site entry value) ∧
      ∀ name, name ∉ pattern.freeFvarNames → lookup extended name = lookup assignment name :=
  simulates_matchPattern compare (fun _ => 0) pattern target path depth bindings matched linear restFree assignment
    unassigned reads

/-- **A plain match of a rule's linear left side is a scoped rule match**: against a source whose collections carry
no rest, when every occurrence bound by the plain match reads a contextual value, the scoped rule matcher reaches an
assignment giving each such occurrence that value and leaving every other name unassigned. -/
theorem matchRuleAt_of_matchPattern {compare : String → Pattern → Pattern → Bool} {rule : RewriteRule}
    {spec : RuleBindingSpec} {ambient : Nat} {source : Pattern} {bindings : Bindings}
    (matched : bindings ∈ matchPattern rule.left source) (linear : rule.left.freeFvarNames.Nodup)
    (restFree : source.restFree = true)
    (reads : ∀ entry ∈ spineOccurrences (fun _ => 0) .left [] 0 rule.left, ∀ value,
      bindings.lookup entry.occurrence.name = some value →
        (occurrenceCapture rule spec ambient .left entry value).isSome) :
    ∃ captured ∈ matchRuleWithAt compare rule spec ambient source,
      (∀ entry ∈ spineOccurrences (fun _ => 0) .left [] 0 rule.left, ∀ value,
        bindings.lookup entry.occurrence.name = some value →
          lookup captured entry.occurrence.name = occurrenceCapture rule spec ambient .left entry value) ∧
      ∀ name, name ∉ rule.left.freeFvarNames → lookup captured name = none :=
  matchAtWith_of_matchPattern (compare := compare) (site := .left) (path := []) (depth := 0) (assignment := [])
    matched linear (fun _ _ => rfl) restFree reads

/-! ## Controls

A metavariable that depends on the binder above it is read through its declared argument, and the scoped matcher
captures the contextual value it reads. Each hypothesis of the simulation is needed: the scoped matcher refuses a
collection with a rest, may refuse a repeated metavariable that the plain matcher merges, and refuses a value that
uses a binder its occurrence does not declare, where the plain matcher accepts each. -/

namespace SimulationControls

/-- A bag without a rest carries no rest. -/
theorem restFree_bag : (Pattern.collection .hashBag [.fvar "x", .apply "a" []] none).restFree = true := rfl

/-- A collection with a rest carries one. -/
theorem not_restFree_rest : (Pattern.collection .hashBag [.fvar "x"] (some "rest")).restFree = false := rfl

/-- A rule whose metavariable `body` occurs under a binder. -/
def binderRule : RewriteRule where
  name := "binder"
  typeContext := [("body", .base "T")]
  premises := []
  left := .lambda none (.apply "g" [.fvar "body"])
  right := .fvar "body"

/-- `body` depends on one binder, which its occurrence supplies as the binder above it. -/
def dependentSpec : RuleBindingSpec where
  dependencies := [("body", [.base "T"])]
  occurrences := [{ name := "body", site := .left, path := [0, 0], arguments := [.bvar 0] }]

/-- `body` depends on no binder. -/
def closedSpec : RuleBindingSpec where
  dependencies := [("body", [])]

/-- A rule matching one metavariable twice. -/
def repeatedRule : RewriteRule where
  name := "repeated"
  typeContext := [("x", .base "T")]
  premises := []
  left := .apply "f" [.fvar "x", .fvar "x"]
  right := .fvar "x"

/-- `x` depends on no binder. -/
def repeatedSpec : RuleBindingSpec where
  dependencies := [("x", [])]

/-- The plain matcher binds `body` to the raw subterm under the binder. -/
theorem binder_matched_plainly :
    matchPattern binderRule.left (.lambda none (.apply "g" [.apply "h" [.bvar 0]])) =
      [[("body", .apply "h" [.bvar 0])]] := by
  simp [binderRule, matchPattern, matchArgs, mergeBindings]

/-- **The scoped matcher captures the contextual value the occurrence reads**: the body depends on the declared
binder, in the empty ambient context. -/
theorem binder_captured (compare : String → Pattern → Pattern → Bool) :
    matchRuleWithAt compare binderRule dependentSpec 0 (.lambda none (.apply "g" [.apply "h" [.bvar 0]])) =
      [[("body", ⟨[.base "T"], 0, .apply "h" [.bvar 0]⟩)]] := by
  simp [matchRuleWithAt, binderRule, dependentSpec, matchAtWith, matchArgsAtWith, captureWith?, dependencies?,
    arguments?, occurrenceDeclared, sitePattern?, occurrenceAt?, recoverValue?, variableSpine?, instantiateValue?,
    assignWith, lookup, ContextSubstitution.substitute, Pattern.isWellScopedAt, Pattern.isWellScopedListAt,
    recoveryAssignment, occurrenceAssignment]

/-- **A value using a binder its occurrence does not declare is refused**: it reads no contextual value. -/
theorem undeclared_binder_refused (compare : String → Pattern → Pattern → Bool) :
    matchRuleWithAt compare binderRule closedSpec 0 (.lambda none (.apply "g" [.apply "h" [.bvar 0]])) = [] := by
  simp [matchRuleWithAt, binderRule, closedSpec, matchAtWith, matchArgsAtWith, captureWith?, dependencies?,
    arguments?, occurrenceDeclared, sitePattern?, occurrenceAt?, recoverValue?, variableSpine?, instantiateValue?,
    assignWith, lookup, ContextSubstitution.substitute, Pattern.isWellScopedAt, Pattern.isWellScopedListAt,
    recoveryAssignment]

/-- **A collection with a rest is matched plainly and refused by the scoped matcher.** -/
theorem rest_refused (compare : String → Pattern → Pattern → Bool) (rule : RewriteRule) (spec : RuleBindingSpec)
    (ambient : Nat) (site : RulePatternSite) :
    [] ∈ matchPattern (.collection .vec [] none) (.collection .vec [] (some "rest")) ∧
      matchAtWith compare rule spec ambient site [] 0 [] (.collection .vec [] none)
        (.collection .vec [] (some "rest")) = [] := by
  simp [matchPattern, matchArgs, matchAtWith]

/-- The plain matcher merges the two bindings of a repeated metavariable. -/
theorem repeated_matched_plainly :
    [("x", .apply "a" [])] ∈ matchPattern repeatedRule.left (.apply "f" [.apply "a" [], .apply "a" []]) := by
  simp [repeatedRule, matchPattern, matchArgs, mergeBindings]

/-- **A comparison refusing every repeated body refuses a repeated metavariable**, though each occurrence reads a
contextual value. -/
theorem repeated_refused :
    matchRuleWithAt (fun _ _ _ => false) repeatedRule repeatedSpec 0
      (.apply "f" [.apply "a" [], .apply "a" []]) = [] := by
  simp [matchRuleWithAt, repeatedRule, repeatedSpec, matchAtWith, matchArgsAtWith, captureWith?, dependencies?,
    arguments?, occurrenceDeclared, sitePattern?, occurrenceAt?, recoverValue?, variableSpine?, instantiateValue?,
    assignWith, lookup, ContextSubstitution.substitute, Pattern.isWellScopedAt, Pattern.isWellScopedListAt]

end SimulationControls

end Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation
