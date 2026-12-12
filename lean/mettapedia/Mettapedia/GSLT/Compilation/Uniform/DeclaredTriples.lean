module

public import Mettapedia.GSLT.Compilation.Uniform.DemandRules
public import Mettapedia.GSLT.Compilation.Uniform.EquationSorts
public import Mettapedia.GSLT.Compilation.Uniform.RenamingClauses

/-!
# Triples under binding declarations

A binding declaration gives each occurrence of a metavariable the arguments its value's dependencies receive there
(`RuleBindingSpec`). Where the binding occurrence names every capture binder once and the other occurrences supply
bound variables of their context, the instance at an occurrence of a value's contextual value is a renaming of the
value (`DeclaredOccurrences.instantiateValue?_renaming`, `occurrenceRenaming?_value`). A triple read under such a
declaration instantiates its produced side by holding each occurrence's instance under a name of its own
(`rewriteOccurrences`): the produced side with those names read by the capture convention is the produced side's
scoped instantiation (`instantiateWith?_rewrite`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.DeclaredTriples

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst allNoExplicitSubst)
open Mettapedia.OSLF.MeTTaIL.Substitution (instantiateBVar)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (instantiateWith? instantiateArgsWith?)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (restNames restNamesList)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (arguments? arguments?_length)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (bindingArguments? assignment lookup_assignment)
open Mettapedia.GSLT.LanguageDef.ContextSubstitution (renameAmbientBVarsAt)
open Mettapedia.GSLT.LanguageDef.DeclaredOccurrences (occurrenceIndex length_of_perm_range contextualValue?_permutation
  instantiateValue?_renaming)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck (boundSpine? boundSpine?_eq_some)
open OrderedMatching (names namesList)
open MatchesAndInstances (vectorRests vectorRestsList bagRests bagRestsList)
open RenamingClauses (Renaming renamingRow)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (captureSitesOf)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (toTerm)
open DemandTransformation (Goal Clause)
open CollectionMatching (matchRow)
open Instantiation (buildRow)
open CollectionMatching (freshName freshName_not_mem freshName_injective)

/-! ## Holding each occurrence under a name of its own -/

/-- **An occurrence of a metavariable on a produced side**: the name its instance is held under, the metavariable, its
child address and the binders above it. -/
structure RenamedOccurrence where
  fresh : String
  name : String
  path : List Nat
  depth : Nat
  deriving DecidableEq, Repr

mutual
  /-- **A produced side with each occurrence of a metavariable of `bound` held under a name of its own**, numbered from
  `next` in the order of the side: the rewritten side, its occurrences, and the next free number. -/
  def rewriteOccurrences (avoid bound : List String) :
      List Nat → Nat → Nat → Pattern → Pattern × List RenamedOccurrence × Nat
    | _, _, next, .bvar index => (.bvar index, [], next)
    | path, depth, next, .fvar name =>
        if name ∈ bound then (.fvar (freshName avoid next), [⟨freshName avoid next, name, path, depth⟩], next + 1)
        else (.fvar name, [], next)
    | path, depth, next, .apply label arguments =>
        let rewritten := rewriteOccurrencesList avoid bound path depth next 0 arguments
        (.apply label rewritten.1, rewritten.2.1, rewritten.2.2)
    | path, depth, next, .lambda binder body =>
        let rewritten := rewriteOccurrences avoid bound (path ++ [0]) (depth + 1) next body
        (.lambda binder rewritten.1, rewritten.2.1, rewritten.2.2)
    | path, depth, next, .multiLambda arity binders body =>
        let rewritten := rewriteOccurrences avoid bound (path ++ [0]) (depth + arity) next body
        (.multiLambda arity binders rewritten.1, rewritten.2.1, rewritten.2.2)
    | path, depth, next, .subst body replacement =>
        let first := rewriteOccurrences avoid bound (path ++ [0]) (depth + 1) next body
        let second := rewriteOccurrences avoid bound (path ++ [1]) depth first.2.2 replacement
        (.subst first.1 second.1, first.2.1 ++ second.2.1, second.2.2)
    | path, depth, next, .collection kind elements rest =>
        let rewritten := rewriteOccurrencesList avoid bound path depth next 0 elements
        (.collection kind rewritten.1 rest, rewritten.2.1, rewritten.2.2)

  /-- A list of patterns rewritten, the `index`-th at child address `index`. -/
  def rewriteOccurrencesList (avoid bound : List String) :
      List Nat → Nat → Nat → Nat → List Pattern → List Pattern × List RenamedOccurrence × Nat
    | _, _, next, _, [] => ([], [], next)
    | path, depth, next, index, pattern :: patterns =>
        let head := rewriteOccurrences avoid bound (path ++ [index]) depth next pattern
        let tail := rewriteOccurrencesList avoid bound path depth head.2.2 (index + 1) patterns
        (head.1 :: tail.1, head.2.1 ++ tail.2.1, tail.2.2)
end

theorem range'_append_le {first middle last : ℕ} (low : first ≤ middle) (high : middle ≤ last) :
    List.range' first (middle - first) ++ List.range' middle (last - middle) = List.range' first (last - first) := by
  have joined := List.range'_append (s := first) (m := middle - first) (n := last - middle) (step := 1)
  rw [show first + 1 * (middle - first) = middle by omega,
    show middle - first + (last - middle) = last - first by omega] at joined
  exact joined

mutual
  /-- **The occurrences are numbered consecutively**: their names are the names of the numbers from `next` to the next
  free number. -/
  theorem rewriteOccurrences_fresh (avoid bound : List String) :
      ∀ (path : List Nat) (depth next : Nat) (pattern : Pattern),
        next ≤ (rewriteOccurrences avoid bound path depth next pattern).2.2 ∧
        (rewriteOccurrences avoid bound path depth next pattern).2.1.map RenamedOccurrence.fresh =
          (List.range' next ((rewriteOccurrences avoid bound path depth next pattern).2.2 - next)).map
            (freshName avoid)
    | _, _, next, .bvar _ => by simp [rewriteOccurrences]
    | path, depth, next, .fvar name => by
        by_cases inside : name ∈ bound
        · simp [rewriteOccurrences, inside, List.range'_one]
        · simp [rewriteOccurrences, inside]
    | path, depth, next, .apply _ arguments => by
        simpa only [rewriteOccurrences] using rewriteOccurrencesList_fresh avoid bound path depth next 0 arguments
    | path, depth, next, .lambda _ body => by
        simpa only [rewriteOccurrences] using rewriteOccurrences_fresh avoid bound (path ++ [0]) (depth + 1) next body
    | path, depth, next, .multiLambda arity _ body => by
        simpa only [rewriteOccurrences] using
          rewriteOccurrences_fresh avoid bound (path ++ [0]) (depth + arity) next body
    | path, depth, next, .subst body replacement => by
        obtain ⟨firstLe, firstNames⟩ := rewriteOccurrences_fresh avoid bound (path ++ [0]) (depth + 1) next body
        obtain ⟨secondLe, secondNames⟩ := rewriteOccurrences_fresh avoid bound (path ++ [1]) depth
          (rewriteOccurrences avoid bound (path ++ [0]) (depth + 1) next body).2.2 replacement
        simp only [rewriteOccurrences, List.map_append, firstNames, secondNames]
        exact ⟨le_trans firstLe secondLe, by rw [← List.map_append, range'_append_le firstLe secondLe]⟩
    | path, depth, next, .collection _ elements _ => by
        simpa only [rewriteOccurrences] using rewriteOccurrencesList_fresh avoid bound path depth next 0 elements

  theorem rewriteOccurrencesList_fresh (avoid bound : List String) :
      ∀ (path : List Nat) (depth next index : Nat) (patterns : List Pattern),
        next ≤ (rewriteOccurrencesList avoid bound path depth next index patterns).2.2 ∧
        (rewriteOccurrencesList avoid bound path depth next index patterns).2.1.map RenamedOccurrence.fresh =
          (List.range' next ((rewriteOccurrencesList avoid bound path depth next index patterns).2.2 - next)).map
            (freshName avoid)
    | _, _, next, _, [] => by simp [rewriteOccurrencesList]
    | path, depth, next, index, pattern :: patterns => by
        obtain ⟨headLe, headNames⟩ := rewriteOccurrences_fresh avoid bound (path ++ [index]) depth next pattern
        obtain ⟨tailLe, tailNames⟩ := rewriteOccurrencesList_fresh avoid bound path depth
          (rewriteOccurrences avoid bound (path ++ [index]) depth next pattern).2.2 (index + 1) patterns
        simp only [rewriteOccurrencesList, List.map_append, headNames, tailNames]
        exact ⟨le_trans headLe tailLe, by rw [← List.map_append, range'_append_le headLe tailLe]⟩
end

/-- **The occurrences have distinct names, none of which the triple holds.** -/
theorem rewriteOccurrences_nodup (avoid bound : List String) (path : List Nat) (depth next : Nat)
    (pattern : Pattern) :
    ((rewriteOccurrences avoid bound path depth next pattern).2.1.map RenamedOccurrence.fresh).Nodup := by
  rw [(rewriteOccurrences_fresh avoid bound path depth next pattern).2]
  exact List.Nodup.map (freshName_injective avoid) (List.nodup_range')

theorem rewriteOccurrences_fresh_not_mem (avoid bound : List String) (path : List Nat) (depth next : Nat)
    (pattern : Pattern) {occurrence : RenamedOccurrence}
    (member : occurrence ∈ (rewriteOccurrences avoid bound path depth next pattern).2.1) :
    occurrence.fresh ∉ avoid := by
  have named : occurrence.fresh ∈ (rewriteOccurrences avoid bound path depth next pattern).2.1.map
      RenamedOccurrence.fresh := List.mem_map_of_mem member
  rw [(rewriteOccurrences_fresh avoid bound path depth next pattern).2] at named
  obtain ⟨index, -, same⟩ := List.mem_map.mp named
  rw [← same]
  exact freshName_not_mem avoid index

/-! ## The rewritten side read by the capture convention -/

section Rewrite

variable {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern} {ambient : Nat}
  {assigned : Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.Assignment} {bindings fresh : Bindings}
  {avoid bound : List String}

/-- **An occurrence whose instance the fresh bindings hold under its name**: the scoped instantiation at an assignment
gives the occurrence that instance. -/
def OccurrenceHeld (rule : RewriteRule) (spec : RuleBindingSpec) (ambient : Nat)
    (assigned : Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.Assignment) (fresh : Bindings)
    (occurrence : RenamedOccurrence) : Prop :=
  ∃ instance', fresh.find? (·.1 == occurrence.fresh) = some (occurrence.fresh, instance') ∧
    instantiateWith? instantiateBVar rule spec ambient .right occurrence.path occurrence.depth assigned
      (.fvar occurrence.name) = some instance'

theorem find?_append_of_none {first second : Bindings} {name : String}
    (absent : first.find? (·.1 == name) = none) :
    (first ++ second).find? (·.1 == name) = second.find? (·.1 == name) := by
  rw [List.find?_append, absent, Option.none_or]

theorem find?_append_of_some {first second : Bindings} {name : String} {entry : String × Pattern}
    (found : first.find? (·.1 == name) = some entry) :
    (first ++ second).find? (·.1 == name) = some entry := by
  rw [List.find?_append, found, Option.some_or]

mutual
  /-- **The produced side's scoped instantiation is the rewritten side read by the capture convention**, its
  occurrences' names bound to their instances, when the side holds only metavariables held under names of their own,
  and those names are captured nowhere. -/
  theorem instantiateWith?_rewrite (uncaptured : ∀ index, captureDepth (freshName avoid index) 0 sites = none) :
      ∀ (path : List Nat) (depth next : Nat) (pattern : Pattern),
        noExplicitSubst pattern = true → restNames pattern = [] →
        (∀ name ∈ pattern.freeFvarNames, name ∈ bound) →
        (∀ occurrence ∈ (rewriteOccurrences avoid bound path depth next pattern).2.1,
          OccurrenceHeld rule spec ambient assigned fresh occurrence) →
        instantiateWith? instantiateBVar rule spec ambient .right path depth assigned pattern =
          some (applyBindingsScoped sites (fresh ++ bindings) depth
            (rewriteOccurrences avoid bound path depth next pattern).1)
    | _, _, _, .bvar _, _, _, _, _ => by simp [instantiateWith?, rewriteOccurrences]
    | path, depth, next, .fvar name, _, _, named, held => by
        have inside := named name (by simp [Pattern.freeFvarNames])
        obtain ⟨instance', freshFound, valued⟩ :=
          held ⟨freshName avoid next, name, path, depth⟩ (by simp [rewriteOccurrences, inside])
        simp only [rewriteOccurrences, inside, ite_true, applyBindingsScoped, find?_append_of_some freshFound,
          uncaptured next]
        exact valued
    | path, depth, next, .apply label arguments, plain, rests, named, held => by
        simp only [noExplicitSubst] at plain
        simp only [restNames] at rests
        have listed := instantiateArgsWith?_rewrite uncaptured path depth next 0 arguments plain rests
          (fun name inside => named name (by simpa only [Pattern.freeFvarNames] using inside))
          (fun occurrence inside => held occurrence (by simpa only [rewriteOccurrences] using inside))
        simp only [instantiateWith?, listed, Option.bind_eq_bind, Option.bind_some, rewriteOccurrences,
          applyBindingsScoped]
    | path, depth, next, .lambda binder body, plain, rests, named, held => by
        simp only [noExplicitSubst] at plain
        simp only [restNames] at rests
        have inner := instantiateWith?_rewrite uncaptured (path ++ [0]) (depth + 1) next body plain rests
          (fun name inside => named name (by simpa only [Pattern.freeFvarNames] using inside))
          (fun occurrence inside => held occurrence (by simpa only [rewriteOccurrences] using inside))
        simp only [instantiateWith?, inner, Option.bind_eq_bind, Option.bind_some, rewriteOccurrences,
          applyBindingsScoped]
    | path, depth, next, .multiLambda arity binders body, plain, rests, named, held => by
        simp only [noExplicitSubst] at plain
        simp only [restNames] at rests
        have inner := instantiateWith?_rewrite uncaptured (path ++ [0]) (depth + arity) next body plain rests
          (fun name inside => named name (by simpa only [Pattern.freeFvarNames] using inside))
          (fun occurrence inside => held occurrence (by simpa only [rewriteOccurrences] using inside))
        simp only [instantiateWith?, inner, Option.bind_eq_bind, Option.bind_some, rewriteOccurrences,
          applyBindingsScoped]
    | _, _, _, .subst _ _, plain, _, _, _ => by simp [noExplicitSubst] at plain
    | path, depth, next, .collection kind elements rest, plain, rests, named, held => by
        simp only [noExplicitSubst] at plain
        simp only [restNames, List.append_eq_nil_iff, Option.toList_eq_nil_iff] at rests
        obtain ⟨elementRests, rfl⟩ := rests
        have listed := instantiateArgsWith?_rewrite uncaptured path depth next 0 elements plain elementRests
          (fun name inside => named name (List.mem_append_left _ inside))
          (fun occurrence inside => held occurrence (by simpa only [rewriteOccurrences] using inside))
        simp only [instantiateWith?, listed, Option.bind_eq_bind, Option.bind_some, rewriteOccurrences,
          applyBindingsScoped, restSplice, List.append_nil]

  theorem instantiateArgsWith?_rewrite (uncaptured : ∀ index, captureDepth (freshName avoid index) 0 sites = none) :
      ∀ (path : List Nat) (depth next index : Nat) (patterns : List Pattern),
        allNoExplicitSubst patterns = true → restNamesList patterns = [] →
        (∀ name ∈ Pattern.freeFvarNamesList patterns, name ∈ bound) →
        (∀ occurrence ∈ (rewriteOccurrencesList avoid bound path depth next index patterns).2.1,
          OccurrenceHeld rule spec ambient assigned fresh occurrence) →
        instantiateArgsWith? instantiateBVar rule spec ambient .right path depth assigned index patterns =
          some (applyBindingsScopedList sites (fresh ++ bindings) depth
            (rewriteOccurrencesList avoid bound path depth next index patterns).1)
    | _, _, _, _, [], _, _, _, _ => by simp [instantiateArgsWith?, rewriteOccurrencesList]
    | path, depth, next, index, pattern :: patterns, plain, rests, named, held => by
        simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
        simp only [restNamesList, List.append_eq_nil_iff] at rests
        have head := instantiateWith?_rewrite uncaptured (path ++ [index]) depth next pattern plain.1 rests.1
          (fun name inside => named name (List.mem_append_left _ inside))
          (fun occurrence inside => held occurrence (by simp [rewriteOccurrencesList, inside]))
        have tail := instantiateArgsWith?_rewrite uncaptured path depth
          (rewriteOccurrences avoid bound (path ++ [index]) depth next pattern).2.2 (index + 1) patterns plain.2
          rests.2 (fun name inside => named name (List.mem_append_right _ inside))
          (fun occurrence inside => held occurrence (by simp [rewriteOccurrencesList, inside]))
        simp only [instantiateArgsWith?, head, tail, Option.bind_eq_bind, Option.bind_some, rewriteOccurrencesList,
          applyBindingsScopedList]
end

end Rewrite

/-! ## What the rewritten side keeps -/

mutual
  theorem rewriteOccurrences_restNames (avoid bound : List String) :
      ∀ (path : List Nat) (depth next : Nat) (pattern : Pattern),
        restNames (rewriteOccurrences avoid bound path depth next pattern).1 = restNames pattern
    | _, _, _, .bvar _ => rfl
    | path, depth, next, .fvar name => by
        by_cases inside : name ∈ bound <;> simp [rewriteOccurrences, inside, restNames]
    | path, depth, next, .apply _ arguments => by
        simpa only [rewriteOccurrences, restNames] using
          rewriteOccurrencesList_restNames avoid bound path depth next 0 arguments
    | path, depth, next, .lambda _ body => by
        simpa only [rewriteOccurrences, restNames] using
          rewriteOccurrences_restNames avoid bound (path ++ [0]) (depth + 1) next body
    | path, depth, next, .multiLambda arity _ body => by
        simpa only [rewriteOccurrences, restNames] using
          rewriteOccurrences_restNames avoid bound (path ++ [0]) (depth + arity) next body
    | path, depth, next, .subst body replacement => by
        simp only [rewriteOccurrences, restNames, rewriteOccurrences_restNames avoid bound (path ++ [0]) (depth + 1)
          next body, rewriteOccurrences_restNames avoid bound (path ++ [1]) depth _ replacement]
    | path, depth, next, .collection _ elements _ => by
        simp only [rewriteOccurrences, restNames, rewriteOccurrencesList_restNames avoid bound path depth next 0
          elements]

  theorem rewriteOccurrencesList_restNames (avoid bound : List String) :
      ∀ (path : List Nat) (depth next index : Nat) (patterns : List Pattern),
        restNamesList (rewriteOccurrencesList avoid bound path depth next index patterns).1 = restNamesList patterns
    | _, _, _, _, [] => rfl
    | path, depth, next, index, pattern :: patterns => by
        simp only [rewriteOccurrencesList, restNamesList,
          rewriteOccurrences_restNames avoid bound (path ++ [index]) depth next pattern,
          rewriteOccurrencesList_restNames avoid bound path depth _ (index + 1) patterns]
end

mutual
  theorem rewriteOccurrences_canonical (avoid bound : List String) :
      ∀ (path : List Nat) (depth next : Nat) (pattern : Pattern),
        (rewriteOccurrences avoid bound path depth next pattern).1.hasCanonicalBinderMetadata =
          pattern.hasCanonicalBinderMetadata
    | _, _, _, .bvar _ => rfl
    | path, depth, next, .fvar name => by
        by_cases inside : name ∈ bound <;> simp [rewriteOccurrences, inside, Pattern.hasCanonicalBinderMetadata]
    | path, depth, next, .apply _ arguments => by
        simpa only [rewriteOccurrences, Pattern.hasCanonicalBinderMetadata] using
          rewriteOccurrencesList_canonical avoid bound path depth next 0 arguments
    | path, depth, next, .lambda _ body => by
        simp only [rewriteOccurrences, Pattern.hasCanonicalBinderMetadata,
          rewriteOccurrences_canonical avoid bound (path ++ [0]) (depth + 1) next body]
    | path, depth, next, .multiLambda arity _ body => by
        simp only [rewriteOccurrences, Pattern.hasCanonicalBinderMetadata,
          rewriteOccurrences_canonical avoid bound (path ++ [0]) (depth + arity) next body]
    | path, depth, next, .subst body replacement => by
        simp only [rewriteOccurrences, Pattern.hasCanonicalBinderMetadata,
          rewriteOccurrences_canonical avoid bound (path ++ [0]) (depth + 1) next body,
          rewriteOccurrences_canonical avoid bound (path ++ [1]) depth _ replacement]
    | path, depth, next, .collection _ elements _ => by
        simpa only [rewriteOccurrences, Pattern.hasCanonicalBinderMetadata] using
          rewriteOccurrencesList_canonical avoid bound path depth next 0 elements

  theorem rewriteOccurrencesList_canonical (avoid bound : List String) :
      ∀ (path : List Nat) (depth next index : Nat) (patterns : List Pattern),
        Pattern.hasCanonicalBinderMetadataList (rewriteOccurrencesList avoid bound path depth next index patterns).1 =
          Pattern.hasCanonicalBinderMetadataList patterns
    | _, _, _, _, [] => rfl
    | path, depth, next, index, pattern :: patterns => by
        simp only [rewriteOccurrencesList, Pattern.hasCanonicalBinderMetadataList,
          rewriteOccurrences_canonical avoid bound (path ++ [index]) depth next pattern,
          rewriteOccurrencesList_canonical avoid bound path depth _ (index + 1) patterns]
end

mutual
  /-- **The names of the rewritten side** of a side without rests: the names of its occurrences, and names of the side
  outside `bound`. -/
  theorem rewriteOccurrences_names (avoid bound : List String) :
      ∀ (path : List Nat) (depth next : Nat) (pattern : Pattern), restNames pattern = [] →
        ∀ name ∈ names (rewriteOccurrences avoid bound path depth next pattern).1,
          (∃ occurrence ∈ (rewriteOccurrences avoid bound path depth next pattern).2.1, occurrence.fresh = name) ∨
            (name ∈ names pattern ∧ name ∉ bound)
    | _, _, _, .bvar _, _ => by simp [rewriteOccurrences, names]
    | path, depth, next, .fvar other, _ => by
        intro name inside
        by_cases bound' : other ∈ bound
        · simp only [rewriteOccurrences, bound', ite_true, names, List.mem_singleton] at inside ⊢
          exact .inl ⟨_, rfl, inside.symm⟩
        · simp only [rewriteOccurrences, bound', ite_false, names, List.mem_singleton] at inside ⊢
          subst inside
          exact .inr ⟨rfl, bound'⟩
    | path, depth, next, .apply _ arguments, rests => by
        simp only [restNames] at rests
        simpa only [rewriteOccurrences, names] using
          rewriteOccurrencesList_names avoid bound path depth next 0 arguments rests
    | path, depth, next, .lambda _ body, rests => by
        simp only [restNames] at rests
        simpa only [rewriteOccurrences, names] using
          rewriteOccurrences_names avoid bound (path ++ [0]) (depth + 1) next body rests
    | path, depth, next, .multiLambda arity _ body, rests => by
        simp only [restNames] at rests
        simpa only [rewriteOccurrences, names] using
          rewriteOccurrences_names avoid bound (path ++ [0]) (depth + arity) next body rests
    | path, depth, next, .subst body replacement, rests => by
        simp only [restNames, List.append_eq_nil_iff] at rests
        intro name inside
        simp only [rewriteOccurrences, names, List.mem_append] at inside ⊢
        rcases inside with inBody | inReplacement
        · rcases rewriteOccurrences_names avoid bound (path ++ [0]) (depth + 1) next body rests.1 name inBody with
            ⟨occurrence, member, named⟩ | ⟨named, outside⟩
          · exact .inl ⟨occurrence, .inl member, named⟩
          · exact .inr ⟨.inl named, outside⟩
        · rcases rewriteOccurrences_names avoid bound (path ++ [1]) depth _ replacement rests.2 name inReplacement with
            ⟨occurrence, member, named⟩ | ⟨named, outside⟩
          · exact .inl ⟨occurrence, .inr member, named⟩
          · exact .inr ⟨.inr named, outside⟩
    | path, depth, next, .collection _ elements rest, rests => by
        simp only [restNames, List.append_eq_nil_iff, Option.toList_eq_nil_iff] at rests
        obtain ⟨elementRests, rfl⟩ := rests
        intro name inside
        simp only [rewriteOccurrences, names, Option.toList_none, List.append_nil] at inside ⊢
        rcases rewriteOccurrencesList_names avoid bound path depth next 0 elements elementRests name inside with
          ⟨occurrence, member, named⟩ | ⟨named, outside⟩
        · exact .inl ⟨occurrence, member, named⟩
        · exact .inr ⟨named, outside⟩

  theorem rewriteOccurrencesList_names (avoid bound : List String) :
      ∀ (path : List Nat) (depth next index : Nat) (patterns : List Pattern), restNamesList patterns = [] →
        ∀ name ∈ namesList (rewriteOccurrencesList avoid bound path depth next index patterns).1,
          (∃ occurrence ∈ (rewriteOccurrencesList avoid bound path depth next index patterns).2.1,
            occurrence.fresh = name) ∨ (name ∈ namesList patterns ∧ name ∉ bound)
    | _, _, _, _, [], _ => by simp [rewriteOccurrencesList, namesList]
    | path, depth, next, index, pattern :: patterns, rests => by
        simp only [restNamesList, List.append_eq_nil_iff] at rests
        intro name inside
        simp only [rewriteOccurrencesList, namesList, List.mem_append] at inside ⊢
        rcases inside with inHead | inTail
        · rcases rewriteOccurrences_names avoid bound (path ++ [index]) depth next pattern rests.1 name inHead with
            ⟨occurrence, member, named⟩ | ⟨named, outside⟩
          · exact .inl ⟨occurrence, .inl member, named⟩
          · exact .inr ⟨.inl named, outside⟩
        · rcases rewriteOccurrencesList_names avoid bound path depth _ (index + 1) patterns rests.2 name inTail with
            ⟨occurrence, member, named⟩ | ⟨named, outside⟩
          · exact .inl ⟨occurrence, .inr member, named⟩
          · exact .inr ⟨.inr named, outside⟩
end

mutual
  /-- Every occurrence the rewriting records is of a metavariable of `bound` that the side holds. -/
  theorem rewriteOccurrences_occurrences (avoid bound : List String) :
      ∀ (path : List Nat) (depth next : Nat) (pattern : Pattern),
        ∀ occurrence ∈ (rewriteOccurrences avoid bound path depth next pattern).2.1,
          occurrence.name ∈ bound ∧ occurrence.name ∈ names pattern
    | _, _, _, .bvar _ => by simp [rewriteOccurrences]
    | path, depth, next, .fvar other => by
        intro occurrence member
        by_cases bound' : other ∈ bound
        · simp only [rewriteOccurrences, bound', ite_true, List.mem_singleton] at member
          subst member
          exact ⟨bound', by simp [names]⟩
        · simp [rewriteOccurrences, bound'] at member
    | path, depth, next, .apply _ arguments => by
        simpa only [rewriteOccurrences, names] using
          rewriteOccurrencesList_occurrences avoid bound path depth next 0 arguments
    | path, depth, next, .lambda _ body => by
        simpa only [rewriteOccurrences, names] using
          rewriteOccurrences_occurrences avoid bound (path ++ [0]) (depth + 1) next body
    | path, depth, next, .multiLambda arity _ body => by
        simpa only [rewriteOccurrences, names] using
          rewriteOccurrences_occurrences avoid bound (path ++ [0]) (depth + arity) next body
    | path, depth, next, .subst body replacement => by
        intro occurrence member
        simp only [rewriteOccurrences, List.mem_append] at member
        simp only [names, List.mem_append]
        rcases member with inBody | inReplacement
        · obtain ⟨inBound, inside⟩ :=
            rewriteOccurrences_occurrences avoid bound (path ++ [0]) (depth + 1) next body occurrence inBody
          exact ⟨inBound, .inl inside⟩
        · obtain ⟨inBound, inside⟩ :=
            rewriteOccurrences_occurrences avoid bound (path ++ [1]) depth _ replacement occurrence inReplacement
          exact ⟨inBound, .inr inside⟩
    | path, depth, next, .collection _ elements _ => by
        intro occurrence member
        simp only [rewriteOccurrences] at member
        obtain ⟨inBound, inside⟩ :=
          rewriteOccurrencesList_occurrences avoid bound path depth next 0 elements occurrence member
        exact ⟨inBound, by simp [names, inside]⟩

  theorem rewriteOccurrencesList_occurrences (avoid bound : List String) :
      ∀ (path : List Nat) (depth next index : Nat) (patterns : List Pattern),
        ∀ occurrence ∈ (rewriteOccurrencesList avoid bound path depth next index patterns).2.1,
          occurrence.name ∈ bound ∧ occurrence.name ∈ namesList patterns
    | _, _, _, _, [] => by simp [rewriteOccurrencesList]
    | path, depth, next, index, pattern :: patterns => by
        intro occurrence member
        simp only [rewriteOccurrencesList, List.mem_append] at member
        simp only [namesList, List.mem_append]
        rcases member with inHead | inTail
        · obtain ⟨inBound, inside⟩ :=
            rewriteOccurrences_occurrences avoid bound (path ++ [index]) depth next pattern occurrence inHead
          exact ⟨inBound, .inl inside⟩
        · obtain ⟨inBound, inside⟩ :=
            rewriteOccurrencesList_occurrences avoid bound path depth _ (index + 1) patterns occurrence inTail
          exact ⟨inBound, .inr inside⟩
end

mutual
  /-- The name of every occurrence the rewriting records is a name of the rewritten side. -/
  theorem rewriteOccurrences_fresh_mem (avoid bound : List String) :
      ∀ (path : List Nat) (depth next : Nat) (pattern : Pattern),
        ∀ occurrence ∈ (rewriteOccurrences avoid bound path depth next pattern).2.1,
          occurrence.fresh ∈ names (rewriteOccurrences avoid bound path depth next pattern).1
    | _, _, _, .bvar _ => by simp [rewriteOccurrences]
    | path, depth, next, .fvar other => by
        intro occurrence member
        by_cases bound' : other ∈ bound
        · simp only [rewriteOccurrences, bound', ite_true, List.mem_singleton] at member ⊢
          subst member
          simp [names]
        · simp [rewriteOccurrences, bound'] at member
    | path, depth, next, .apply _ arguments => by
        simpa only [rewriteOccurrences, names] using
          rewriteOccurrencesList_fresh_mem avoid bound path depth next 0 arguments
    | path, depth, next, .lambda _ body => by
        simpa only [rewriteOccurrences, names] using
          rewriteOccurrences_fresh_mem avoid bound (path ++ [0]) (depth + 1) next body
    | path, depth, next, .multiLambda arity _ body => by
        simpa only [rewriteOccurrences, names] using
          rewriteOccurrences_fresh_mem avoid bound (path ++ [0]) (depth + arity) next body
    | path, depth, next, .subst body replacement => by
        intro occurrence member
        simp only [rewriteOccurrences, List.mem_append] at member
        simp only [rewriteOccurrences, names, List.mem_append]
        rcases member with inBody | inReplacement
        · exact .inl (rewriteOccurrences_fresh_mem avoid bound (path ++ [0]) (depth + 1) next body occurrence inBody)
        · exact .inr (rewriteOccurrences_fresh_mem avoid bound (path ++ [1]) depth _ replacement occurrence
            inReplacement)
    | path, depth, next, .collection _ elements _ => by
        intro occurrence member
        simp only [rewriteOccurrences] at member
        simp only [rewriteOccurrences, names, List.mem_append]
        exact .inl (rewriteOccurrencesList_fresh_mem avoid bound path depth next 0 elements occurrence member)

  theorem rewriteOccurrencesList_fresh_mem (avoid bound : List String) :
      ∀ (path : List Nat) (depth next index : Nat) (patterns : List Pattern),
        ∀ occurrence ∈ (rewriteOccurrencesList avoid bound path depth next index patterns).2.1,
          occurrence.fresh ∈ namesList (rewriteOccurrencesList avoid bound path depth next index patterns).1
    | _, _, _, _, [] => by simp [rewriteOccurrencesList]
    | path, depth, next, index, pattern :: patterns => by
        intro occurrence member
        simp only [rewriteOccurrencesList, List.mem_append] at member
        simp only [rewriteOccurrencesList, namesList, List.mem_append]
        rcases member with inHead | inTail
        · exact .inl (rewriteOccurrences_fresh_mem avoid bound (path ++ [index]) depth next pattern occurrence inHead)
        · exact .inr (rewriteOccurrencesList_fresh_mem avoid bound path depth _ (index + 1) patterns occurrence
            inTail)
end

mutual
  /-- **Every name of `bound` a side without rests holds has an occurrence.** -/
  theorem rewriteOccurrences_covers (avoid bound : List String) :
      ∀ (path : List Nat) (depth next : Nat) (pattern : Pattern), restNames pattern = [] →
        ∀ name ∈ names pattern, name ∈ bound →
          ∃ occurrence ∈ (rewriteOccurrences avoid bound path depth next pattern).2.1, occurrence.name = name
    | _, _, _, .bvar _, _ => by simp [names]
    | path, depth, next, .fvar other, _ => by
        intro name inside inBound
        simp only [names, List.mem_singleton] at inside
        subst inside
        exact ⟨⟨freshName avoid next, name, path, depth⟩, by simp [rewriteOccurrences, inBound], rfl⟩
    | path, depth, next, .apply _ arguments, rests => by
        simp only [restNames] at rests
        simpa only [rewriteOccurrences, names] using
          rewriteOccurrencesList_covers avoid bound path depth next 0 arguments rests
    | path, depth, next, .lambda _ body, rests => by
        simp only [restNames] at rests
        simpa only [rewriteOccurrences, names] using
          rewriteOccurrences_covers avoid bound (path ++ [0]) (depth + 1) next body rests
    | path, depth, next, .multiLambda arity _ body, rests => by
        simp only [restNames] at rests
        simpa only [rewriteOccurrences, names] using
          rewriteOccurrences_covers avoid bound (path ++ [0]) (depth + arity) next body rests
    | path, depth, next, .subst body replacement, rests => by
        simp only [restNames, List.append_eq_nil_iff] at rests
        intro name inside inBound
        simp only [names, List.mem_append] at inside
        simp only [rewriteOccurrences, List.mem_append]
        rcases inside with inBody | inReplacement
        · obtain ⟨occurrence, member, named⟩ :=
            rewriteOccurrences_covers avoid bound (path ++ [0]) (depth + 1) next body rests.1 name inBody inBound
          exact ⟨occurrence, .inl member, named⟩
        · obtain ⟨occurrence, member, named⟩ := rewriteOccurrences_covers avoid bound (path ++ [1]) depth _
            replacement rests.2 name inReplacement inBound
          exact ⟨occurrence, .inr member, named⟩
    | path, depth, next, .collection _ elements rest, rests => by
        simp only [restNames, List.append_eq_nil_iff, Option.toList_eq_nil_iff] at rests
        obtain ⟨elementRests, rfl⟩ := rests
        intro name inside inBound
        simp only [names, Option.toList_none, List.append_nil] at inside
        simpa only [rewriteOccurrences] using
          rewriteOccurrencesList_covers avoid bound path depth next 0 elements elementRests name inside inBound

  theorem rewriteOccurrencesList_covers (avoid bound : List String) :
      ∀ (path : List Nat) (depth next index : Nat) (patterns : List Pattern), restNamesList patterns = [] →
        ∀ name ∈ namesList patterns, name ∈ bound →
          ∃ occurrence ∈ (rewriteOccurrencesList avoid bound path depth next index patterns).2.1,
            occurrence.name = name
    | _, _, _, _, [], _ => by simp [namesList]
    | path, depth, next, index, pattern :: patterns, rests => by
        simp only [restNamesList, List.append_eq_nil_iff] at rests
        intro name inside inBound
        simp only [namesList, List.mem_append] at inside
        simp only [rewriteOccurrencesList, List.mem_append]
        rcases inside with inHead | inTail
        · obtain ⟨occurrence, member, named⟩ := rewriteOccurrences_covers avoid bound (path ++ [index]) depth next
            pattern rests.1 name inHead inBound
          exact ⟨occurrence, .inl member, named⟩
        · obtain ⟨occurrence, member, named⟩ := rewriteOccurrencesList_covers avoid bound path depth _ (index + 1)
            patterns rests.2 name inTail inBound
          exact ⟨occurrence, .inr member, named⟩
end

/-! ## The renaming an occurrence applies -/

/-- **The renaming an occurrence applies under a declaration**, when it is one: its metavariable's binding
occurrence names every capture binder once, and the occurrence supplies one bound variable of its binders per
dependency. -/
def occurrenceRenaming? (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern)
    (occurrence : RenamedOccurrence) : Option Renaming := do
  let capture := (captureDepth occurrence.name 0 sites).getD 0
  let binding ← bindingArguments? rule spec capture occurrence.name
  let bindingSpine ← boundSpine? binding
  let use ← arguments? rule spec occurrence.name .right occurrence.path
  let useSpine ← boundSpine? use
  if bindingSpine.Perm (List.range capture) ∧ useSpine.length = bindingSpine.length ∧
      ∀ index ∈ useSpine, index < occurrence.depth then
    some ⟨(List.range capture).map (occurrenceIndex capture occurrence.depth bindingSpine useSpine),
      occurrence.depth⟩
  else none

/-- The renaming of an occurrence sends each index where the occurrence's index map does. -/
theorem renaming_apply_occurrenceIndex (capture depth : ℕ) (binding use : List ℕ) :
    (⟨(List.range capture).map (occurrenceIndex capture depth binding use), depth⟩ : Renaming).apply =
      occurrenceIndex capture depth binding use := by
  funext index
  simp only [Renaming.apply, List.length_map, List.length_range]
  by_cases below : index < capture
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range below]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp only [Option.getD_none, occurrenceIndex, below, ite_false]
    omega

/-- **An occurrence with a renaming instantiates the contextual value of a binding by renaming the value**, in every
ambient context the value's reach past its capture binders fits in. -/
theorem occurrenceRenaming?_value {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {occurrence : RenamedOccurrence} {ρ : Renaming} (renamed : occurrenceRenaming? rule spec sites occurrence = some ρ)
    {bindings : Bindings} {ambient : ℕ} {key : String} {value : Pattern}
    (found : bindings.find? (·.1 == occurrence.name) = some (key, value))
    (fits : value.looseBVarRange - (captureDepth occurrence.name 0 sites).getD 0 ≤ ambient) :
    instantiateWith? instantiateBVar rule spec ambient .right occurrence.path occurrence.depth
        (assignment rule spec sites ambient bindings) (.fvar occurrence.name) =
      some (renameAmbientBVarsAt ρ.apply 0 value) := by
  unfold occurrenceRenaming? at renamed
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at renamed
  obtain ⟨binding, bindingFound, bindingSpine, bindingSpineIs, use, useFound, useSpine, useSpineIs, decided⟩ :=
    renamed
  split at decided
  · rename_i conditions
    cases decided
    obtain ⟨permutation, lengths, inBinders⟩ := conditions
    rw [boundSpine?_eq_some bindingSpineIs] at bindingFound
    rw [boundSpine?_eq_some useSpineIs] at useFound
    obtain ⟨dependencies, declared, arity⟩ := arguments?_length useFound
    have arityCapture : dependencies.length = (captureDepth occurrence.name 0 sites).getD 0 := by
      rw [← arity, List.length_map, lengths, length_of_perm_range permutation]
    have inScope : value.isWellScopedAt ((captureDepth occurrence.name 0 sites).getD 0 + ambient) = true :=
      (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mpr (by omega)
    have inContext : ∀ index ∈ useSpine, index < occurrence.depth + ambient := fun index inside => by
      have := inBinders index inside
      omega
    simp only [instantiateWith?, lookup_assignment, found, Option.bind_eq_bind, Option.bind_some,
      contextualValue?_permutation rfl declared bindingFound permutation arityCapture fits, useFound]
    rw [instantiateValue?_renaming permutation lengths arityCapture inContext inScope, renaming_apply_occurrenceIndex]
  · cases decided

/-! ## The produced side of a declared triple -/

/-- The names of a rule's sides. -/
def sideNames (rule : RewriteRule) : List String := names rule.left ++ names rule.right

/-- The produced side of a rule with each occurrence of a metavariable its matched side binds held under a name of its
own, and those occurrences. -/
def producedOccurrences (rule : RewriteRule) : Pattern × List RenamedOccurrence × Nat :=
  rewriteOccurrences (sideNames rule) (names rule.left) [] 0 0 rule.right

/-- **The names a declared triple's rows hold**: its sides' names and the names of its occurrences. Its fresh lists
avoid them. -/
def declaredNames (rule : RewriteRule) : List String :=
  sideNames rule ++ (producedOccurrences rule).2.1.map RenamedOccurrence.fresh

/-- **The occurrences of a rule's produced side with the renamings they apply under a declaration**, when every
occurrence is a renaming. -/
def renamedOccurrences? (rule : RewriteRule) (spec : RuleBindingSpec) :
    Option (List (RenamedOccurrence × Renaming)) :=
  (producedOccurrences rule).2.1.mapM fun occurrence =>
    (occurrenceRenaming? rule spec (captureSitesOf rule.left []) occurrence).map (occurrence, ·)

theorem mapM_pairs {α β : Type} {f : α → Option β} :
    ∀ {items : List α} {pairs : List (α × β)}, items.mapM (fun item => (f item).map (item, ·)) = some pairs →
      pairs.map Prod.fst = items ∧ ∀ pair ∈ pairs, f pair.1 = some pair.2
  | [], pairs, computed => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at computed
      subst computed
      exact ⟨rfl, fun _ inside => absurd inside List.not_mem_nil⟩
  | item :: items, pairs, computed => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        Option.pure_def, Option.some.injEq] at computed
      obtain ⟨pair, ⟨value, found, rfl⟩, rest, restComputed, rfl⟩ := computed
      obtain ⟨restNames', restFound⟩ := mapM_pairs restComputed
      refine ⟨by simp [restNames'], fun other inside => ?_⟩
      rcases List.mem_cons.mp inside with rfl | later
      · exact found
      · exact restFound other later

theorem renamedOccurrences?_spec {rule : RewriteRule} {spec : RuleBindingSpec}
    {renamed : List (RenamedOccurrence × Renaming)} (computed : renamedOccurrences? rule spec = some renamed) :
    renamed.map Prod.fst = (producedOccurrences rule).2.1 ∧
      ∀ entry ∈ renamed, occurrenceRenaming? rule spec (captureSitesOf rule.left []) entry.1 = some entry.2 :=
  mapM_pairs computed

/-- **A rule its clauses under a declaration read**: premise-free, its sides free of rests and of explicit
substitutions and holding the same names, its produced side canonical, and each occurrence on its produced side of a
metavariable its matched side binds a renaming of the metavariable's value. -/
def declaredReads (rule : RewriteRule) (spec : RuleBindingSpec) : Bool :=
  rule.premises.isEmpty && (restNames rule.left).isEmpty && (restNames rule.right).isEmpty &&
    noExplicitSubst rule.left && noExplicitSubst rule.right && rule.right.hasCanonicalBinderMetadata &&
    (names rule.left).all (· ∈ names rule.right) && (names rule.right).all (· ∈ names rule.left) &&
    (renamedOccurrences? rule spec).isSome

/-! ## The clauses -/

/-- The goal holding an occurrence's instance under its name: the renaming of its metavariable's value. -/
def renamingGoal (entry : RenamedOccurrence × Renaming) : Goal :=
  .ask RenamingClauses.renameRelation
    (UnificationClauses.triple (RootRewritesOnTheStep.symTerm 0) (toTerm (renamingRow entry.2))
      (.var (RootRewritesOnTheStep.labelCode entry.1.name)))
    (.var (RootRewritesOnTheStep.labelCode entry.1.fresh))

/-- The goal reading a metavariable's value back from an occurrence's instance: a preimage under its renaming. -/
def preimageGoal (entry : RenamedOccurrence × Renaming) : Goal :=
  .ask RenamingClauses.preimageRelation
    (UnificationClauses.triple (RootRewritesOnTheStep.symTerm 0) (toTerm (renamingRow entry.2))
      (.var (RootRewritesOnTheStep.labelCode entry.1.fresh)))
    (.var (RootRewritesOnTheStep.labelCode entry.1.name))

/-- **The clause of a triple under a binding declaration**: its matched side matched, each occurrence's instance
held under its name by renaming its metavariable's value, and its produced side, with those names, instantiated by the
capture convention. -/
def declaredTriple (relation : ℕ) (rule : RewriteRule) (spec : RuleBindingSpec) : Option Clause :=
  (renamedOccurrences? rule spec).bind fun renamed =>
    (matchRow [] (declaredNames rule) 0 rule.left).bind fun matched =>
      (buildRow [] (declaredNames rule) (captureSitesOf rule.left []) 0 matched.2.2
          (producedOccurrences rule).1).map fun built =>
        { relation, input := matched.1, output := built.1,
          body := matched.2.1 ++ (renamed.map renamingGoal ++ built.2.1) }

/-- **The converse clause of a triple under a binding declaration**: an instance of its produced side read back,
each metavariable's value read back from its occurrences' instances as a preimage under their renamings, and its
matched side is the output. -/
def declaredConverse (relation : ℕ) (rule : RewriteRule) (spec : RuleBindingSpec) : Option Clause :=
  (renamedOccurrences? rule spec).bind fun renamed =>
    (buildRow [] (declaredNames rule) (captureSitesOf rule.left []) 0 0 (producedOccurrences rule).1).bind
      fun built => (Instantiation.buildConverses built.2.1).bind fun converses =>
        (matchRow [] (declaredNames rule) built.2.2 rule.left).map fun other =>
          { relation, input := built.1, output := other.1,
            body := converses ++ (renamed.map preimageGoal ++ CollectionMatching.invertGoals other.2.1) }

theorem declaredTriple_relation {relation : ℕ} {rule : RewriteRule} {spec : RuleBindingSpec} {c : Clause}
    (lowered : declaredTriple relation rule spec = some c) : c.relation = relation := by
  simp only [declaredTriple, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨_, _, _, _, _, _, rfl⟩ := lowered
  rfl

theorem declaredConverse_relation {relation : ℕ} {rule : RewriteRule} {spec : RuleBindingSpec} {c : Clause}
    (lowered : declaredConverse relation rule spec = some c) : c.relation = relation := by
  simp only [declaredConverse, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := lowered
  rfl

/-! ## Modes -/

open DemandTransformation (InputsBound goalInputs goalUnknowns Moded)
open RootRewritesOnTheStep (labelCode)
open RuleSyntax.Machines (unknowns)

theorem inputsBound_of_bound {bound : List ℕ} :
    ∀ {goals : List Goal}, (∀ g ∈ goals, ∀ x ∈ goalInputs g, x ∈ bound) → InputsBound bound goals
  | [], _ => .nil _
  | g :: _, inputs => .cons (inputs g List.mem_cons_self)
      (InputsBound.mono (fun _ inside => List.mem_append_left _ inside)
        (inputsBound_of_bound fun g' inside => inputs g' (List.mem_cons_of_mem _ inside)))

@[simp] theorem goalInputs_renamingGoal (entry : RenamedOccurrence × Renaming) :
    goalInputs (renamingGoal entry) = [labelCode entry.1.name] := by
  simp [renamingGoal, goalInputs, UnificationClauses.triple, Instantiation.unknowns_toTerm]

@[simp] theorem goalUnknowns_renamingGoal (entry : RenamedOccurrence × Renaming) :
    goalUnknowns (renamingGoal entry) = [labelCode entry.1.name, labelCode entry.1.fresh] := by
  simp [renamingGoal, goalUnknowns, UnificationClauses.triple, Instantiation.unknowns_toTerm]

@[simp] theorem goalInputs_preimageGoal (entry : RenamedOccurrence × Renaming) :
    goalInputs (preimageGoal entry) = [labelCode entry.1.fresh] := by
  simp [preimageGoal, goalInputs, UnificationClauses.triple, Instantiation.unknowns_toTerm]

@[simp] theorem goalUnknowns_preimageGoal (entry : RenamedOccurrence × Renaming) :
    goalUnknowns (preimageGoal entry) = [labelCode entry.1.fresh, labelCode entry.1.name] := by
  simp [preimageGoal, goalUnknowns, UnificationClauses.triple, Instantiation.unknowns_toTerm]

/-- The parts of a rule its clauses under a declaration read. -/
theorem declaredReads_parts {rule : RewriteRule} {spec : RuleBindingSpec} (reads : declaredReads rule spec = true) :
    rule.premises = [] ∧ restNames rule.left = [] ∧ restNames rule.right = [] ∧
      noExplicitSubst rule.left = true ∧ noExplicitSubst rule.right = true ∧
      rule.right.hasCanonicalBinderMetadata = true ∧
      (∀ name ∈ names rule.left, name ∈ names rule.right) ∧ (∀ name ∈ names rule.right, name ∈ names rule.left) ∧
      ∃ renamed, renamedOccurrences? rule spec = some renamed := by
  simp only [declaredReads, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq,
    Option.isSome_iff_exists] at reads
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨premises, leftRests⟩, rightRests⟩, leftPlain⟩, rightPlain⟩, canonical⟩, leftNames⟩, rightNames⟩,
    renamed⟩ := reads
  exact ⟨premises, leftRests, rightRests, leftPlain, rightPlain, canonical, leftNames, rightNames, renamed⟩

/-- **The names of a rule's rewritten produced side are the names of its occurrences** when its produced side holds
only names its matched side binds. -/
theorem produced_names {rule : RewriteRule} {spec : RuleBindingSpec} (reads : declaredReads rule spec = true)
    {name : String} (inside : name ∈ names (producedOccurrences rule).1) :
    ∃ occurrence ∈ (producedOccurrences rule).2.1, occurrence.fresh = name := by
  obtain ⟨-, -, rightRests, -, -, -, -, rightNames, -⟩ := declaredReads_parts reads
  rcases rewriteOccurrences_names (sideNames rule) (names rule.left) [] 0 0 rule.right rightRests name inside with
    found | ⟨inRight, outside⟩
  · exact found
  · exact absurd (rightNames name inRight) outside

/-- **The clause of a triple under a declaration is moded.** -/
theorem declaredTriple_moded {relation : ℕ} {rule : RewriteRule} {spec : RuleBindingSpec}
    (reads : declaredReads rule spec = true) {c : Clause} (lowered : declaredTriple relation rule spec = some c) :
    Moded c := by
  simp only [declaredTriple, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨renamed, renamedFound, ⟨inputRow, matchGoals, next⟩, inputLowered, ⟨outputRow, buildGoals, last⟩,
    outputLowered, rfl⟩ := lowered
  dsimp only at outputLowered ⊢
  obtain ⟨occurrencesAre, -⟩ := renamedOccurrences?_spec renamedFound
  obtain ⟨matchFlows, leftNamed⟩ :=
    CollectionMatching.matchRow_moded rule.left inputLowered (bound := unknowns inputRow) fun _ inside => inside
  have renamingFlows : InputsBound (unknowns inputRow ++ matchGoals.flatMap goalUnknowns)
      (renamed.map renamingGoal) := by
    refine inputsBound_of_bound fun g inside x inX => ?_
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inside
    rw [goalInputs_renamingGoal, List.mem_singleton] at inX
    subst inX
    have occurrence : entry.1 ∈ (producedOccurrences rule).2.1 := by
      rw [← occurrencesAre]
      exact List.mem_map_of_mem member
    exact leftNamed _ (rewriteOccurrences_occurrences _ _ _ _ _ _ _ occurrence).1
  obtain ⟨buildFlows, outputBound⟩ := Instantiation.buildRow_moded (producedOccurrences rule).1 outputLowered
    (bound := unknowns inputRow ++ matchGoals.flatMap goalUnknowns ++
      (renamed.map renamingGoal).flatMap goalUnknowns)
    fun name inside => by
      obtain ⟨occurrence, member, rfl⟩ := produced_names reads inside
      rw [← occurrencesAre] at member
      obtain ⟨entry, entryIn, rfl⟩ := List.mem_map.mp member
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨renamingGoal entry, List.mem_map_of_mem entryIn, ?_⟩)
      simp
  refine DemandTransformation.moded_of_inputsBound (matchFlows.append (renamingFlows.append ?_))
    fun x inside => ?_
  · simpa only [List.append_assoc] using buildFlows
  · have here := outputBound x inside
    simp only [List.flatMap_append, List.mem_append] at here ⊢
    tauto

/-- **The converse clause of a triple under a declaration is moded.** -/
theorem declaredConverse_moded {relation : ℕ} {rule : RewriteRule} {spec : RuleBindingSpec}
    (reads : declaredReads rule spec = true) {c : Clause} (lowered : declaredConverse relation rule spec = some c) :
    Moded c := by
  simp only [declaredConverse, Option.bind_eq_some_iff, Option.map_eq_some_iff] at lowered
  obtain ⟨renamed, renamedFound, ⟨inputRow, buildGoals, next⟩, inputLowered, inverse, inverseFound,
    ⟨outputRow, leftGoals, last⟩, outputLowered, rfl⟩ := lowered
  dsimp only at outputLowered ⊢
  obtain ⟨occurrencesAre, -⟩ := renamedOccurrences?_spec renamedFound
  obtain ⟨-, -, rightRests, -, -, -, leftNames, -, -⟩ := declaredReads_parts reads
  obtain ⟨inverseFlows, producedNamed⟩ := Instantiation.buildRow_converses (producedOccurrences rule).1 inputLowered
    inverseFound (bound := unknowns inputRow) fun _ inside => inside
  have preimageFlows : InputsBound (unknowns inputRow ++ inverse.flatMap goalUnknowns)
      (renamed.map preimageGoal) := by
    refine inputsBound_of_bound fun g inside x inX => ?_
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inside
    rw [goalInputs_preimageGoal, List.mem_singleton] at inX
    subst inX
    have occurrence : entry.1 ∈ (producedOccurrences rule).2.1 := by
      rw [← occurrencesAre]
      exact List.mem_map_of_mem member
    exact producedNamed _ (rewriteOccurrences_fresh_mem _ _ _ _ _ _ _ occurrence)
  obtain ⟨leftFlows, outputBound⟩ := CollectionMatching.matchRow_readBack rule.left outputLowered
    (bound := unknowns inputRow ++ inverse.flatMap goalUnknowns ++ (renamed.map preimageGoal).flatMap goalUnknowns)
    fun name inside => by
      obtain ⟨occurrence, member, rfl⟩ := rewriteOccurrences_covers (sideNames rule) (names rule.left) [] 0 0
        rule.right rightRests name (leftNames name inside) inside
      change occurrence ∈ (producedOccurrences rule).2.1 at member
      rw [← occurrencesAre] at member
      obtain ⟨entry, entryIn, rfl⟩ := List.mem_map.mp member
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨preimageGoal entry, List.mem_map_of_mem entryIn, ?_⟩)
      simp
  refine DemandTransformation.moded_of_inputsBound (inverseFlows.append (preimageFlows.append ?_))
    fun x inside => ?_
  · simpa only [List.append_assoc] using leftFlows
  · have here := outputBound x inside
    simp only [List.flatMap_append, List.mem_append, CollectionMatching.mem_invertGoals_unknowns] at here ⊢
    tauto

end Mettapedia.GSLT.Compilation.Uniform.DeclaredTriples
