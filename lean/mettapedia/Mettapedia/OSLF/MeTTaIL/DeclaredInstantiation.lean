import Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

/-!
# Instantiation under a binding declaration

A rule is a second-order schema: each metavariable has an arity, the sorts of the binders its value may depend on,
and each of its occurrences supplies one argument per dependency (`RuleBindingSpec`). Matching captures a value at a
metavariable's binding occurrence, under the binders above it there. Instantiating a pattern under the declaration
replaces each occurrence by the value's body with the occurrence's arguments for its dependencies:

- the body is read through the arguments at the binding occurrence (`bodyAt?`): they are distinct capture binders,
  and a value that uses a capture binder none of them names has no body, since it is no instance of the occurrence;
- at another occurrence, `depth` binders deep, the dependencies receive that occurrence's arguments and the ambient
  variables move under the occurrence's binders (`valueAt?`);
- a collection rest is a metavariable whose value is a collection: its instance is spliced in.

`instantiate?` instantiates a pattern so. A metavariable bound by a premise depends on all its capture binders, in
order. The capture convention is one declaration (`CaptureBindingSpec.captureBindingSpec`), and under it the
instantiation is the scope-correct applier (`instantiate?_captureBindingSpec`): a value is lifted across the binders
its use adds. A declaration whose arguments permute or select binders is instantiated as it states.
-/

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (captureSpine captureSpine_length)
open Mettapedia.OSLF.MeTTaIL.Substitution (instantiateBVar liftBVars)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute)

/-! ## The binding occurrence -/

mutual
/-- **The child address of the first occurrence of a metavariable** in a pattern, in the order `captureDepth` reads
occurrences: constructor arguments and collection elements in order, a binder's body, a substitution's body before
its replacement, and a collection's rest after its elements. -/
def firstOccurrence? (name : String) : Pattern → Option (List Nat)
  | .bvar _ => none
  | .fvar other => if other == name then some [] else none
  | .apply _ arguments => firstOccurrenceList? name 0 arguments
  | .lambda _ body => (firstOccurrence? name body).map (0 :: ·)
  | .multiLambda _ _ body => (firstOccurrence? name body).map (0 :: ·)
  | .subst body replacement =>
      match firstOccurrence? name body with
      | some path => some (0 :: path)
      | none => (firstOccurrence? name replacement).map (1 :: ·)
  | .collection _ elements rest =>
      match firstOccurrenceList? name 0 elements with
      | some path => some path
      | none =>
          match rest with
          | some other => if other == name then some [elements.length] else none
          | none => none
termination_by structural pattern => pattern

/-- The first occurrence in a list of patterns, the `index`-th at child address `index`. -/
def firstOccurrenceList? (name : String) : Nat → List Pattern → Option (List Nat)
  | _, [] => none
  | index, pattern :: patterns =>
      match firstOccurrence? name pattern with
      | some path => some (index :: path)
      | none => firstOccurrenceList? name (index + 1) patterns
termination_by structural _ patterns => patterns
end

/-! ## A value at an occurrence -/

/-- **The body of a value at its binding occurrence**, captured under `capture` binders where it receives
`arguments`: the arguments are distinct capture binders, the value is read with the `i`-th of them as dependency `i`
and its ambient variables after the dependencies, and instantiating the body with the arguments again gives the
value back. A value that uses a capture binder no argument names has no body. -/
def bodyAt? (capture : Nat) (arguments : List Pattern) (value : Pattern) : Option Pattern := do
  let indices ← variableSpine? capture arguments
  let body := substitute (recoveryAssignment capture arguments.length 0 indices) value
  if substitute (occurrenceAssignment arguments.length capture arguments) body = value then some body else none

/-- **A value at an occurrence** `depth` binders deep that receives `use`: its body read at the binding occurrence,
which receives `binding`, with the `i`-th of `use` for dependency `i` and its ambient variables under the occurrence's
binders. The two occurrences supply one argument per dependency. -/
def valueAt? (capture : Nat) (binding use : List Pattern) (depth : Nat) (value : Pattern) : Option Pattern := do
  let body ← bodyAt? capture binding value
  if use.length = binding.length then some (substitute (occurrenceAssignment binding.length depth use) body)
  else none

/-- **The arguments a metavariable receives at its binding occurrence**: the declared ones at its first occurrence on
the rule's matched side; a metavariable a premise binds receives all its capture binders, in order. -/
def bindingArguments? (rule : RewriteRule) (spec : RuleBindingSpec) (capture : Nat) (name : String) :
    Option (List Pattern) :=
  match firstOccurrence? name rule.left with
  | some path => arguments? rule spec name .left path
  | none => some (captureSpine capture capture)

/-- **The value of a metavariable at an occurrence**, the value captured at its binding site in `sites` under the
binders there. -/
def occurrenceValue? (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern) (site : RulePatternSite)
    (name : String) (path : List Nat) (depth : Nat) (value : Pattern) : Option Pattern := do
  let capture := (captureDepth name 0 sites).getD 0
  let binding ← bindingArguments? rule spec capture name
  let use ← arguments? rule spec name site path
  valueAt? capture binding use depth value

/-! ## Instantiating a pattern -/

/-- The members a collection rest splices, from its instance: a closed collection gives its members after the
explicit ones; any other instance gives none. -/
def spliceMembers? (kind : CollType) (explicit : List Pattern) : Pattern → Option Pattern
  | .collection _ more none => some (.collection kind (explicit ++ more) none)
  | _ => none

/-- **A collection rest spliced from its value**: a closed collection of the rest's kind is read at the rest's
occurrence (`instance?`) and its members spliced after the explicit ones; any other value leaves the rest. -/
def splice? (instance? : Pattern → Option Pattern) (kind : CollType) (name : String) (explicit : List Pattern) :
    Pattern → Option Pattern
  | .collection bound residual none =>
      if bound == kind then (instance? (.collection bound residual none)).bind (spliceMembers? kind explicit)
      else some (.collection kind explicit (some name))
  | _ => some (.collection kind explicit (some name))

mutual
/-- **A pattern instantiated under a binding declaration**, at child address `path` of `site`, `depth` binders deep:
each occurrence of a bound metavariable is its value there (`occurrenceValue?`), an explicit substitution is the
substitution of its instantiated replacement into its instantiated body, and a collection rest bound to a closed
collection of its kind is spliced in. A metavariable the bindings do not bind, or a rest bound to no collection of
its kind, stays. It recurses structurally, so it evaluates by `decide` on concrete patterns. -/
def instantiate? (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern) (bindings : Bindings)
    (site : RulePatternSite) : List Nat → Nat → Pattern → Option Pattern
  | _, _, .bvar index => some (.bvar index)
  | path, depth, .fvar name =>
      match bindings.find? (·.1 == name) with
      | some (_, value) => occurrenceValue? rule spec sites site name path depth value
      | none => some (.fvar name)
  | path, depth, .apply label arguments =>
      (instantiateList? rule spec sites bindings site path depth 0 arguments).map (.apply label)
  | path, depth, .lambda binder body =>
      (instantiate? rule spec sites bindings site (path ++ [0]) (depth + 1) body).map (.lambda binder)
  | path, depth, .multiLambda arity binders body =>
      (instantiate? rule spec sites bindings site (path ++ [0]) (depth + arity) body).map
        (.multiLambda arity binders)
  | path, depth, .subst body replacement => do
      let body' ← instantiate? rule spec sites bindings site (path ++ [0]) (depth + 1) body
      let replacement' ← instantiate? rule spec sites bindings site (path ++ [1]) depth replacement
      some (instantiateBVar replacement' body')
  | path, depth, .collection kind elements rest => do
      let explicit ← instantiateList? rule spec sites bindings site path depth 0 elements
      match rest with
      | none => some (.collection kind explicit none)
      | some name =>
          match bindings.find? (·.1 == name) with
          | some entry =>
              splice? (occurrenceValue? rule spec sites site name (path ++ [elements.length]) depth) kind name
                explicit entry.2
          | none => some (.collection kind explicit (some name))
termination_by structural _ _ pattern => pattern

/-- `instantiate?` at a list of patterns, the `index`-th at child address `index`. -/
def instantiateList? (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern) (bindings : Bindings)
    (site : RulePatternSite) : List Nat → Nat → Nat → List Pattern → Option (List Pattern)
  | _, _, _, [] => some []
  | path, depth, index, pattern :: patterns => do
      let head ← instantiate? rule spec sites bindings site (path ++ [index]) depth pattern
      let tail ← instantiateList? rule spec sites bindings site path depth (index + 1) patterns
      some (head :: tail)
termination_by structural _ _ _ patterns => patterns
end

/-! ## What the instantiation reads of a rule

The instantiation of a right side reads a rule's sides, through the occurrences they declare, and nothing else of
it: rules with the same sides instantiate alike. -/

/-- The arguments a declaration gives at an occurrence read the rule only at the occurrence's site. -/
theorem arguments?_congr {rule other : RewriteRule} {site : RulePatternSite}
    (same : sitePattern? rule site = sitePattern? other site) (spec : RuleBindingSpec) (name : String)
    (path : List Nat) : arguments? rule spec name site path = arguments? other spec name site path := by
  have declared : ∀ row : MetavariableOccurrence, row.site = site →
      occurrenceDeclared rule row = occurrenceDeclared other row := by
    intro row atSite
    simp only [occurrenceDeclared, atSite, same]
  unfold arguments?
  rw [declared ⟨name, site, path, []⟩ rfl]
  cases filtered : spec.occurrences.filter (fun row => row.name == name && row.site == site && row.path == path) with
  | nil => rfl
  | cons row rest =>
      cases rest with
      | nil =>
          have inside : row ∈ spec.occurrences.filter
              (fun row => row.name == name && row.site == site && row.path == path) := by
            rw [filtered]; exact List.mem_singleton_self row
          have atSite : row.site = site := by
            simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at inside
            exact inside.2.1.2
          simp only [declared row atSite]
      | cons _ _ => rfl

/-- **The instantiation of a right side reads a rule's sides only**: rules with the same sides give each
metavariable occurrence on the right side the same value. -/
theorem occurrenceValue?_congr {rule other : RewriteRule} (left : rule.left = other.left)
    (right : rule.right = other.right) (spec : RuleBindingSpec) (sites : Pattern) :
    occurrenceValue? rule spec sites .right = occurrenceValue? other spec sites .right := by
  have atLeft := arguments?_congr (rule := rule) (other := other) (site := .left)
    (by simp only [sitePattern?, left]) spec
  have atRight := arguments?_congr (rule := rule) (other := other) (site := .right)
    (by simp only [sitePattern?, right]) spec
  funext name path depth value
  simp only [occurrenceValue?, bindingArguments?, atLeft, atRight, left]

mutual
theorem instantiate?_congr {rule other : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern} {bindings : Bindings}
    {site : RulePatternSite} (same : occurrenceValue? rule spec sites site = occurrenceValue? other spec sites site) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern),
      instantiate? rule spec sites bindings site path depth pattern =
        instantiate? other spec sites bindings site path depth pattern
  | _, _, .bvar _ => rfl
  | _, _, .fvar _ => by simp only [instantiate?, same]
  | path, depth, .apply _ arguments => by
      simp only [instantiate?, instantiateList?_congr same path depth 0 arguments]
  | path, depth, .lambda _ body => by
      simp only [instantiate?, instantiate?_congr same (path ++ [0]) (depth + 1) body]
  | path, depth, .multiLambda arity _ body => by
      simp only [instantiate?, instantiate?_congr same (path ++ [0]) (depth + arity) body]
  | path, depth, .subst body replacement => by
      simp only [instantiate?, instantiate?_congr same (path ++ [0]) (depth + 1) body,
        instantiate?_congr same (path ++ [1]) depth replacement]
  | path, depth, .collection _ elements _ => by
      simp only [instantiate?, instantiateList?_congr same path depth 0 elements, same]

theorem instantiateList?_congr {rule other : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {bindings : Bindings} {site : RulePatternSite}
    (same : occurrenceValue? rule spec sites site = occurrenceValue? other spec sites site) :
    ∀ (path : List Nat) (depth index : Nat) (patterns : List Pattern),
      instantiateList? rule spec sites bindings site path depth index patterns =
        instantiateList? other spec sites bindings site path depth index patterns
  | _, _, _, [] => rfl
  | path, depth, index, pattern :: patterns => by
      simp only [instantiateList?, instantiate?_congr same (path ++ [index]) depth pattern,
        instantiateList?_congr same path depth (index + 1) patterns]
end

/-! ## The first occurrence is the one `captureDepth` reads -/

mutual
theorem captureDepth_of_firstOccurrence?_none (name : String) :
    ∀ (depth : Nat) (pattern : Pattern), firstOccurrence? name pattern = none → captureDepth name depth pattern = none
  | _, .bvar _, _ => rfl
  | depth, .fvar other, absent => by
      simp only [firstOccurrence?] at absent
      simp only [captureDepth]
      split at absent <;> simp_all
  | depth, .apply _ arguments, absent => by
      simp only [firstOccurrence?] at absent
      simp only [captureDepth]
      exact captureDepthList_of_firstOccurrenceList?_none name depth 0 arguments absent
  | depth, .lambda _ body, absent => by
      simp only [firstOccurrence?, Option.map_eq_none_iff] at absent
      simp only [captureDepth]
      exact captureDepth_of_firstOccurrence?_none name (depth + 1) body absent
  | depth, .multiLambda arity _ body, absent => by
      simp only [firstOccurrence?, Option.map_eq_none_iff] at absent
      simp only [captureDepth]
      exact captureDepth_of_firstOccurrence?_none name (depth + arity) body absent
  | depth, .subst body replacement, absent => by
      simp only [firstOccurrence?] at absent
      split at absent
      · cases absent
      · rename_i bodyAbsent
        simp only [Option.map_eq_none_iff] at absent
        simp only [captureDepth, captureDepth_of_firstOccurrence?_none name (depth + 1) body bodyAbsent,
          captureDepth_of_firstOccurrence?_none name depth replacement absent]
  | depth, .collection _ elements rest, absent => by
      simp only [firstOccurrence?] at absent
      split at absent
      · cases absent
      · rename_i elementsAbsent
        simp only [captureDepth, captureDepthList_of_firstOccurrenceList?_none name depth 0 elements elementsAbsent]
        cases rest with
        | none => rfl
        | some other =>
            simp only at absent ⊢
            split at absent <;> simp_all

theorem captureDepthList_of_firstOccurrenceList?_none (name : String) :
    ∀ (depth start : Nat) (patterns : List Pattern), firstOccurrenceList? name start patterns = none →
      captureDepthList name depth patterns = none
  | _, _, [], _ => rfl
  | depth, start, pattern :: patterns, absent => by
      simp only [firstOccurrenceList?] at absent
      split at absent
      · cases absent
      · rename_i patternAbsent
        simp only [captureDepthList, captureDepth_of_firstOccurrence?_none name depth pattern patternAbsent]
        exact captureDepthList_of_firstOccurrenceList?_none name depth (start + 1) patterns absent
end

mutual
/-- **The first occurrence is an occurrence of the capture declaration's side**, at its address, captured at its
depth. -/
theorem firstOccurrence?_entry (capture : String → Nat) (site : RulePatternSite) (name : String) :
    ∀ (base : List Nat) (depth : Nat) (pattern : Pattern) {path : List Nat},
      firstOccurrence? name pattern = some path →
        ∃ entry ∈ CaptureBindingSpec.spineOccurrences capture site base depth pattern,
          entry.occurrence.name = name ∧ entry.occurrence.path = base ++ path ∧
            captureDepth name depth pattern = some entry.depth
  | _, _, .bvar _, _, found => by simp [firstOccurrence?] at found
  | base, depth, .fvar other, path, found => by
      simp only [firstOccurrence?] at found
      split at found
      · rename_i same
        cases found
        have named : other = name := beq_iff_eq.mp same
        exact ⟨⟨⟨other, site, base, captureSpine (capture other) depth⟩, depth, none⟩,
          by simp [CaptureBindingSpec.spineOccurrences], named, by simp, by simp [captureDepth, same]⟩
      · cases found
  | base, depth, .apply _ arguments, path, found => by
      simp only [firstOccurrence?] at found
      obtain ⟨entry, inside, named, address, captured⟩ :=
        firstOccurrenceList?_entry capture site name base depth 0 arguments found
      exact ⟨entry, by simpa [CaptureBindingSpec.spineOccurrences] using inside, named, address,
        by simpa [captureDepth] using captured⟩
  | base, depth, .lambda _ body, path, found => by
      simp only [firstOccurrence?, Option.map_eq_some_iff] at found
      obtain ⟨inner, innerFound, rfl⟩ := found
      obtain ⟨entry, inside, named, address, captured⟩ :=
        firstOccurrence?_entry capture site name (base ++ [0]) (depth + 1) body innerFound
      exact ⟨entry, by simpa [CaptureBindingSpec.spineOccurrences] using inside, named, by simpa using address,
        by simpa [captureDepth] using captured⟩
  | base, depth, .multiLambda arity _ body, path, found => by
      simp only [firstOccurrence?, Option.map_eq_some_iff] at found
      obtain ⟨inner, innerFound, rfl⟩ := found
      obtain ⟨entry, inside, named, address, captured⟩ :=
        firstOccurrence?_entry capture site name (base ++ [0]) (depth + arity) body innerFound
      exact ⟨entry, by simpa [CaptureBindingSpec.spineOccurrences] using inside, named, by simpa using address,
        by simpa [captureDepth] using captured⟩
  | base, depth, .subst body replacement, path, found => by
      simp only [firstOccurrence?] at found
      split at found
      · rename_i inner innerFound
        cases found
        obtain ⟨entry, inside, named, address, captured⟩ :=
          firstOccurrence?_entry capture site name (base ++ [0]) (depth + 1) body innerFound
        exact ⟨entry, by simp [CaptureBindingSpec.spineOccurrences, inside], named, by simpa using address,
          by simp [captureDepth, captured]⟩
      · rename_i bodyAbsent
        simp only [Option.map_eq_some_iff] at found
        obtain ⟨inner, innerFound, rfl⟩ := found
        obtain ⟨entry, inside, named, address, captured⟩ :=
          firstOccurrence?_entry capture site name (base ++ [1]) depth replacement innerFound
        exact ⟨entry, by simp [CaptureBindingSpec.spineOccurrences, inside], named, by simpa using address,
          by simp [captureDepth, captureDepth_of_firstOccurrence?_none name (depth + 1) body bodyAbsent, captured]⟩
  | base, depth, .collection kind elements rest, path, found => by
      simp only [firstOccurrence?] at found
      split at found
      · rename_i inner innerFound
        cases found
        obtain ⟨entry, inside, named, address, captured⟩ :=
          firstOccurrenceList?_entry capture site name base depth 0 elements innerFound
        exact ⟨entry, by simp [CaptureBindingSpec.spineOccurrences, inside], named, address,
          by simp [captureDepth, captured]⟩
      · rename_i elementsAbsent
        cases rest with
        | none => cases found
        | some other =>
            simp only at found
            split at found
            · rename_i same
              cases found
              have named : other = name := beq_iff_eq.mp same
              refine ⟨⟨⟨other, site, base ++ [elements.length], captureSpine (capture other) depth⟩, depth, some kind⟩,
                by simp [CaptureBindingSpec.spineOccurrences], named, rfl, ?_⟩
              simp [captureDepth, captureDepthList_of_firstOccurrenceList?_none name depth 0 elements elementsAbsent,
                same]
            · cases found

theorem firstOccurrenceList?_entry (capture : String → Nat) (site : RulePatternSite) (name : String) :
    ∀ (base : List Nat) (depth start : Nat) (patterns : List Pattern) {path : List Nat},
      firstOccurrenceList? name start patterns = some path →
        ∃ entry ∈ CaptureBindingSpec.spineOccurrencesList capture site base depth start patterns,
          entry.occurrence.name = name ∧ entry.occurrence.path = base ++ path ∧
            captureDepthList name depth patterns = some entry.depth
  | _, _, _, [], _, found => by simp [firstOccurrenceList?] at found
  | base, depth, start, pattern :: patterns, path, found => by
      simp only [firstOccurrenceList?] at found
      split at found
      · rename_i inner innerFound
        cases found
        obtain ⟨entry, inside, named, address, captured⟩ :=
          firstOccurrence?_entry capture site name (base ++ [start]) depth pattern innerFound
        exact ⟨entry, by simp [CaptureBindingSpec.spineOccurrencesList, inside], named, by simpa using address,
          by simp [captureDepthList, captured]⟩
      · rename_i patternAbsent
        obtain ⟨entry, inside, named, address, captured⟩ :=
          firstOccurrenceList?_entry capture site name base depth (start + 1) patterns found
        exact ⟨entry, by simp [CaptureBindingSpec.spineOccurrencesList, inside], named, address,
          by simp [captureDepthList, captureDepth_of_firstOccurrence?_none name depth pattern patternAbsent, captured]⟩
end

/-- A metavariable with a first occurrence is captured. -/
theorem captureDepth_of_firstOccurrence? {name : String} {depth : Nat} {pattern : Pattern} {path : List Nat}
    (found : firstOccurrence? name pattern = some path) : (captureDepth name depth pattern).isSome := by
  obtain ⟨_, _, _, _, captured⟩ := firstOccurrence?_entry (fun _ => 0) .left name [] depth pattern found
  simp [captured]

/-! ## Under the capture convention -/

/-- A traversal that reads each bound variable below a bound as itself reads a list of them back. -/
theorem mapM_bvar {capture : Nat} {read : Pattern → Option Nat}
    (reads : ∀ index, index < capture → read (.bvar index) = some index) :
    ∀ indices : List Nat, (∀ index ∈ indices, index < capture) → (indices.map Pattern.bvar).mapM read = some indices
  | [], _ => rfl
  | index :: indices, below => by
      simp [reads index (below index List.mem_cons_self),
        mapM_bvar reads indices fun other inside => below other (List.mem_cons_of_mem _ inside)]

/-- The capture spine of a capture at its own depth names the capture binders in order. -/
theorem variableSpine?_captureSpine (capture : Nat) :
    variableSpine? capture (captureSpine capture capture) = some (List.range capture) := by
  have spine : captureSpine capture capture = (List.range capture).map Pattern.bvar := by
    simp [captureSpine]
  rw [spine, variableSpine?, mapM_bvar (capture := capture) ?reads (List.range capture)
    fun index inside => List.mem_range.mp inside]
  · simp [List.nodup_range]
  · intro index below
    simp [below]

/-- Recovering through all the capture binders in order is the identity. -/
theorem recoveryAssignment_range (capture : Nat) :
    recoveryAssignment capture capture 0 (List.range capture) = Pattern.bvar := by
  funext index
  simp only [recoveryAssignment]
  by_cases below : index < capture
  · have position : (List.range capture).idxOf index = index := by
      have := List.Nodup.idxOf_getElem (List.nodup_range) index (by simpa using below)
      simpa [List.getElem_range] using this
    simp [below, List.mem_range.mpr below, position]
  · simp only [below, ↓reduceIte]
    congr 1
    omega

/-- **A value read through all its capture binders in order is its own body.** -/
theorem bodyAt?_captureSpine (capture : Nat) (value : Pattern) :
    bodyAt? capture (captureSpine capture capture) value = some value := by
  unfold bodyAt?
  rw [variableSpine?_captureSpine]
  simp only [Option.bind_eq_bind, Option.bind_some, captureSpine_length, recoveryAssignment_range,
    ContextSubstitution.substitute_id, CaptureBindingSpec.occurrenceAssignment_captureSpine (Nat.le_refl capture),
    CaptureBindingSpec.substitute_shiftAssignment, Nat.sub_self, Substitution.liftBVars_zero, ↓reduceIte]

/-- **Under the capture convention a value is lifted across the binders its use adds.** -/
theorem valueAt?_captureSpine {capture depth : Nat} (fits : capture ≤ depth) (value : Pattern) :
    valueAt? capture (captureSpine capture capture) (captureSpine capture depth) depth value =
      some (liftBVars 0 (depth - capture) value) := by
  unfold valueAt?
  rw [bodyAt?_captureSpine]
  simp only [Option.bind_eq_bind, Option.bind_some, captureSpine_length, ↓reduceIte,
    CaptureBindingSpec.occurrenceAssignment_captureSpine fits, CaptureBindingSpec.substitute_shiftAssignment]

/-- **The capture declaration gives a metavariable its capture binders, in order, at its binding occurrence.** -/
theorem bindingArguments?_captureBindingSpec {rule : RewriteRule} {sorts : String → List TypeExpr}
    (distinct : (rule.typeContext.map Prod.fst).Nodup) {name : String}
    (declared : name ∈ rule.typeContext.map Prod.fst)
    (atCapture : ∀ path, firstOccurrence? name rule.left = some path →
      captureDepth name 0 rule.left = some (sorts name).length) :
    bindingArguments? rule (CaptureBindingSpec.captureBindingSpec rule sorts) (sorts name).length name =
      some (captureSpine (sorts name).length (sorts name).length) := by
  unfold bindingArguments?
  cases found : firstOccurrence? name rule.left with
  | none => rfl
  | some path =>
      obtain ⟨entry, inside, named, address, captured⟩ :=
        firstOccurrence?_entry (fun name => (sorts name).length) .left name [] 0 rule.left found
      have arguments := CaptureBindingSpec.arguments?_captureBindingSpec distinct (.inl ⟨rfl, rfl⟩) inside
        (named ▸ declared)
      rw [named, address, List.nil_append] at arguments
      have depth : entry.depth = (sorts name).length := by
        have := atCapture path found
        rw [captured] at this
        exact Option.some.inj this
      simpa [depth] using arguments

/-- **An occurrence the declaration reads as the scope-correct applier does**: it receives the capture spine of its
capture, its metavariable receives all its capture binders in order at its binding occurrence, is captured in
`sites` under them, and is used under at least as many binders. -/
structure ReadsAsCapture (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern) (capture : String → Nat)
    (entry : CaptureBindingSpec.SpineOccurrence) : Prop where
  arguments : arguments? rule spec entry.occurrence.name .right entry.occurrence.path =
    some (captureSpine (capture entry.occurrence.name) entry.depth)
  binding : bindingArguments? rule spec (capture entry.occurrence.name) entry.occurrence.name =
    some (captureSpine (capture entry.occurrence.name) (capture entry.occurrence.name))
  captured : captureDepth entry.occurrence.name 0 sites = some (capture entry.occurrence.name)
  fits : capture entry.occurrence.name ≤ entry.depth

theorem ReadsAsCapture.value {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {capture : String → Nat} {entry : CaptureBindingSpec.SpineOccurrence}
    (reads : ReadsAsCapture rule spec sites capture entry) (value : Pattern) :
    occurrenceValue? rule spec sites .right entry.occurrence.name entry.occurrence.path entry.depth value =
      some (liftBVars 0 (entry.depth - capture entry.occurrence.name) value) := by
  unfold occurrenceValue?
  simp only [reads.captured, Option.getD_some, Option.bind_eq_bind, reads.binding, Option.bind_some,
    reads.arguments]
  exact valueAt?_captureSpine reads.fits value

mutual
/-- **Where every bound occurrence reads as the applier, instantiation under the declaration is the scope-correct
applier.** -/
theorem instantiate?_eq_applyBindingsScoped {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {bindings : Bindings} {capture : String → Nat} :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern),
      (∀ entry ∈ CaptureBindingSpec.spineOccurrences capture .right path depth pattern,
        (bindings.find? (·.1 == entry.occurrence.name)).isSome →
          ReadsAsCapture rule spec sites capture entry) →
      instantiate? rule spec sites bindings .right path depth pattern =
        some (applyBindingsScoped sites bindings depth pattern)
  | _, _, .bvar index, _ => by simp only [instantiate?, applyBindingsScoped]
  | path, depth, .fvar name, reads => by
      simp only [instantiate?, applyBindingsScoped]
      cases found : bindings.find? (·.1 == name) with
      | none => rfl
      | some pair =>
          obtain ⟨key, value⟩ := pair
          have here := reads _ (List.mem_singleton_self _) (by simp [found])
          simp only
          rw [here.value value]
          simp only [here.captured]
  | path, depth, .apply label arguments, reads => by
      simp only [instantiate?]
      rw [instantiateList?_eq_applyBindingsScoped path depth 0 arguments
        (by simpa [CaptureBindingSpec.spineOccurrences] using reads)]
      simp only [Option.map_some, applyBindingsScoped_apply]
  | path, depth, .lambda binder body, reads => by
      simp only [instantiate?]
      rw [instantiate?_eq_applyBindingsScoped (path ++ [0]) (depth + 1) body
        (by simpa [CaptureBindingSpec.spineOccurrences] using reads)]
      simp only [Option.map_some, applyBindingsScoped]
  | path, depth, .multiLambda arity binders body, reads => by
      simp only [instantiate?]
      rw [instantiate?_eq_applyBindingsScoped (path ++ [0]) (depth + arity) body
        (by simpa [CaptureBindingSpec.spineOccurrences] using reads)]
      simp only [Option.map_some, applyBindingsScoped]
  | path, depth, .subst body replacement, reads => by
      simp only [CaptureBindingSpec.spineOccurrences, List.mem_append] at reads
      simp only [instantiate?, Option.bind_eq_bind]
      rw [instantiate?_eq_applyBindingsScoped (path ++ [0]) (depth + 1) body
          (fun entry inside => reads entry (.inl inside)),
        instantiate?_eq_applyBindingsScoped (path ++ [1]) depth replacement
          (fun entry inside => reads entry (.inr inside))]
      simp only [Option.bind_some, applyBindingsScoped]
  | path, depth, .collection kind elements rest, reads => by
      simp only [CaptureBindingSpec.spineOccurrences, List.mem_append] at reads
      simp only [instantiate?, Option.bind_eq_bind]
      rw [instantiateList?_eq_applyBindingsScoped path depth 0 elements
        (fun entry inside => reads entry (.inl inside))]
      simp only [Option.bind_some]
      cases rest with
      | none => simp [applyBindingsScoped, restSplice]
      | some name =>
          simp only [applyBindingsScoped, applyBindingsScopedList_eq_map, restSplice]
          cases found : bindings.find? (·.1 == name) with
          | none => simp
          | some pair =>
              obtain ⟨key, value⟩ := pair
              cases value with
              | collection bound residual tail =>
                  cases tail with
                  | none =>
                      by_cases same : bound = kind
                      · subst same
                        have here := reads ⟨⟨name, .right, path ++ [elements.length],
                          captureSpine (capture name) depth⟩, depth, some bound⟩ (.inr (by simp)) (by simp [found])
                        simp only [splice?, beq_self_eq_true, ↓reduceIte]
                        rw [here.value]
                        simp [spliceMembers?, here.captured, Substitution.liftBVars, Substitution.liftBVarsList_eq_map]
                      · simp [splice?, same]
                  | some _ => simp [splice?]
              | bvar _ => simp [splice?]
              | fvar _ => simp [splice?]
              | apply _ _ => simp [splice?]
              | lambda _ _ => simp [splice?]
              | multiLambda _ _ _ => simp [splice?]
              | subst _ _ => simp [splice?]

/-- The ordered companion. -/
theorem instantiateList?_eq_applyBindingsScoped {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {bindings : Bindings} {capture : String → Nat} :
    ∀ (path : List Nat) (depth start : Nat) (patterns : List Pattern),
      (∀ entry ∈ CaptureBindingSpec.spineOccurrencesList capture .right path depth start patterns,
        (bindings.find? (·.1 == entry.occurrence.name)).isSome →
          ReadsAsCapture rule spec sites capture entry) →
      instantiateList? rule spec sites bindings .right path depth start patterns =
        some (patterns.map (applyBindingsScoped sites bindings depth))
  | _, _, _, [], _ => by simp only [instantiateList?, List.map_nil]
  | path, depth, start, pattern :: patterns, reads => by
      simp only [CaptureBindingSpec.spineOccurrencesList, List.mem_append] at reads
      simp only [instantiateList?, Option.bind_eq_bind]
      rw [instantiate?_eq_applyBindingsScoped (path ++ [start]) depth pattern
          (fun entry inside => reads entry (.inl inside)),
        instantiateList?_eq_applyBindingsScoped path depth (start + 1) patterns
          (fun entry inside => reads entry (.inr inside))]
      simp only [Option.bind_some, List.map_cons]
end

/-- **Under the capture declaration, instantiating the right side is the scope-correct applier.** For a rule whose
metavariable names are distinct, with binding sites `sites` that read each metavariable of the left side at its first
occurrence there, every bound metavariable of the right side declared, captured in `sites` under as many binders as
its sorts give it, and used under at least as many, instantiating the right side under
`captureBindingSpec rule sorts` is `applyBindingsScoped sites bindings 0 rule.right`. -/
theorem instantiate?_captureBindingSpec {rule : RewriteRule} {sorts : String → List TypeExpr} {sites : Pattern}
    {bindings : Bindings} (distinct : (rule.typeContext.map Prod.fst).Nodup)
    (leftFirst : ∀ name path, firstOccurrence? name rule.left = some path →
      captureDepth name 0 sites = captureDepth name 0 rule.left)
    (reads : ∀ entry ∈ CaptureBindingSpec.spineOccurrences (fun name => (sorts name).length) .right [] 0 rule.right,
      (bindings.find? (·.1 == entry.occurrence.name)).isSome →
        entry.occurrence.name ∈ rule.typeContext.map Prod.fst ∧
        captureDepth entry.occurrence.name 0 sites = some (sorts entry.occurrence.name).length ∧
        (sorts entry.occurrence.name).length ≤ entry.depth) :
    instantiate? rule (CaptureBindingSpec.captureBindingSpec rule sorts) sites bindings .right [] 0 rule.right =
      some (applyBindingsScoped sites bindings 0 rule.right) := by
  refine instantiate?_eq_applyBindingsScoped (capture := fun name => (sorts name).length) [] 0 rule.right
    fun entry inside bound => ?_
  obtain ⟨declared, captured, fits⟩ := reads entry inside bound
  refine ⟨CaptureBindingSpec.arguments?_captureBindingSpec distinct (.inr ⟨rfl, rfl⟩) inside declared,
    bindingArguments?_captureBindingSpec distinct declared fun path found => ?_, captured, fits⟩
  rw [← leftFirst _ path found]
  exact captured

end Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation
