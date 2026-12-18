module

public import Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching

/-!
# The capture convention as a binding declaration

A binding declaration (`RuleBindingSpec`) states, for each metavariable of a rule, the sorts of the binders its
value may depend on, and, at each occurrence, the terms that supply them. The scope-correct applier
(`Match.applyBindingsScoped`) follows one convention instead: a metavariable depends on the binders above its
capture, and an occurrence supplies them in order, the outermost binders of the capture being the outermost
binders of the use (`captureSpine`). That convention is one binding declaration, determined by the capture
contexts (`captureBindingSpec`): its dependencies are the capture binders' sorts and its occurrence arguments the
capture spines.

The core reading of a rule's right side under that declaration (`ScopedRuleMatching.reduct?`) is the
scope-correct applier (`reduct?_captureBindingSpec`), at every right side whose metavariables are used under at
least their capture binders and whose rests are spliced. A declaration whose occurrence arguments permute or
select the capture binders is the general case, and the convention cannot express it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute substituteList lift)

/-! ## The capture spine -/

/-- **The capture spine** of a metavariable captured under `capture` binders at an occurrence `depth` binders
deep: its argument for capture binder `i`, innermost first, is the occurrence's binder `depth - capture + i`. -/
def captureSpine (capture depth : Nat) : List Pattern :=
  (List.range capture).map fun i => .bvar (depth - capture + i)

@[simp] theorem captureSpine_length (capture depth : Nat) : (captureSpine capture depth).length = capture := by
  simp [captureSpine]

/-- A shift of the indices at or above a cutoff, as an assignment. -/
def shiftAssignment (cutoff shift : Nat) : ContextSubstitution.Assignment :=
  fun index => if index < cutoff then .bvar index else .bvar (index + shift)

theorem lift_shiftAssignment (cutoff shift arity : Nat) :
    lift arity (shiftAssignment cutoff shift) = shiftAssignment (cutoff + arity) shift := by
  funext index
  simp only [lift, shiftAssignment]
  by_cases local' : index < arity
  · rw [ite_eq_left local', ite_eq_left (by omega)]
  · rw [ite_eq_right local']
    by_cases low : index - arity < cutoff
    · rw [ite_eq_left low, ite_eq_left (by omega)]
      simp only [liftBVars, ge_iff_le, Nat.zero_le, ↓reduceIte]
      congr 1
      omega
    · rw [ite_eq_right low, ite_eq_right (by omega)]
      simp only [liftBVars, ge_iff_le, Nat.zero_le, ↓reduceIte]
      congr 1
      omega

/-- **Substituting a shift is lifting.** -/
theorem substitute_shiftAssignment (pattern : Pattern) :
    ∀ (cutoff shift : Nat), substitute (shiftAssignment cutoff shift) pattern = liftBVars cutoff shift pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
      intro cutoff shift
      simp only [substitute, shiftAssignment, liftBVars, ge_iff_le]
      by_cases below : index < cutoff
      · rw [ite_eq_left below, ite_eq_right (by omega)]
      · rw [ite_eq_right below, ite_eq_left (by omega)]
  | hfvar _ => intro _ _; rfl
  | happly label arguments recurse =>
      intro cutoff shift
      simp only [substitute, ContextSubstitution.substituteList_eq_map, liftBVars, liftBVarsList_eq_map]
      exact congrArg (Pattern.apply label) (List.map_congr_left fun p inside => recurse p inside cutoff shift)
  | hlambda name body recurse =>
      intro cutoff shift
      simp only [substitute, liftBVars, lift_shiftAssignment, recurse]
  | hmultiLambda arity names body recurse =>
      intro cutoff shift
      simp only [substitute, liftBVars, lift_shiftAssignment, recurse]
  | hsubst body replacement recurseBody recurseReplacement =>
      intro cutoff shift
      simp only [substitute, liftBVars, lift_shiftAssignment, recurseBody, recurseReplacement]
  | hcollection kind elements rest recurse =>
      intro cutoff shift
      simp only [substitute, ContextSubstitution.substituteList_eq_map, liftBVars, liftBVarsList_eq_map]
      exact congrArg (fun xs => Pattern.collection kind xs rest)
        (List.map_congr_left fun p inside => recurse p inside cutoff shift)

/-- The capture spine, as an occurrence substitution, is the shift by the binders the use adds. -/
theorem occurrenceAssignment_captureSpine {capture depth : Nat} (fits : capture ≤ depth) :
    occurrenceAssignment capture depth (captureSpine capture depth) = shiftAssignment 0 (depth - capture) := by
  funext index
  simp only [occurrenceAssignment, shiftAssignment, Nat.not_lt_zero, ↓reduceIte]
  by_cases dependency : index < capture
  · rw [ite_eq_left dependency, List.getD_eq_getElem?_getD]
    simp only [captureSpine, List.getElem?_map, List.getElem?_range dependency, Option.map_some,
      Option.getD_some]
    congr 1
    omega
  · rw [ite_eq_right dependency]
    congr 1
    omega

/-- **A value instantiated with its capture spine is the value lifted** across the binders the use adds. -/
theorem instantiateValue?_captureSpine (value : ContextualValue) (ambient depth : Nat)
    (sameAmbient : value.ambient = ambient) (fits : value.dependencies.length ≤ depth)
    (bodyScoped : value.body.isWellScopedAt (value.dependencies.length + ambient) = true) :
    instantiateValue? value ambient depth (captureSpine value.dependencies.length depth) =
      some (liftBVars 0 (depth - value.dependencies.length) value.body) := by
  have argumentsScoped : (captureSpine value.dependencies.length depth).all
      (fun argument => argument.isWellScopedAt (depth + ambient)) = true := by
    simp only [captureSpine, List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply,
      Pattern.isWellScopedAt, decide_eq_true_eq]
    intro i inside
    omega
  have lifted : (liftBVars 0 (depth - value.dependencies.length) value.body).isWellScopedAt (depth + ambient) =
      true := by
    have shifted := Substitution.liftBVars_isWellScopedAt (ambient := value.dependencies.length + ambient)
      (cutoff := 0) (shift := depth - value.dependencies.length) (pattern := value.body)
      (by simpa only [Nat.add_zero] using bodyScoped)
    have same : value.dependencies.length + ambient + 0 + (depth - value.dependencies.length) =
        depth + ambient := by omega
    rw [same] at shifted
    exact shifted
  unfold instantiateValue?
  rw [ite_eq_right (by simp [sameAmbient]), ite_eq_right (by simp), ite_eq_right (by simp [bodyScoped]),
    ite_eq_right (by simp [argumentsScoped])]
  dsimp only
  rw [occurrenceAssignment_captureSpine fits, substitute_shiftAssignment, ite_eq_left lifted]

/-! ## Occurrences and the declaration -/

/-- An occurrence of a metavariable on a side, with its binder depth, and the kind of the collection whose rest
it is when it is a rest. -/
structure SpineOccurrence where
  occurrence : MetavariableOccurrence
  depth : Nat
  restKind : Option CollType

mutual
/-- **The occurrences of a pattern at a site**, each at its child address below `path`, under its binders below
`depth`, receiving the capture spine its metavariable's capture gives it. A collection rest occurs at the address
after the collection's elements. -/
def spineOccurrences (capture : String → Nat) (site : RulePatternSite) :
    List Nat → Nat → Pattern → List SpineOccurrence
  | _, _, .bvar _ => []
  | path, depth, .fvar name => [⟨⟨name, site, path, captureSpine (capture name) depth⟩, depth, none⟩]
  | path, depth, .apply _ arguments => spineOccurrencesList capture site path depth 0 arguments
  | path, depth, .lambda _ body => spineOccurrences capture site (path ++ [0]) (depth + 1) body
  | path, depth, .multiLambda arity _ body => spineOccurrences capture site (path ++ [0]) (depth + arity) body
  | path, depth, .subst body replacement =>
      spineOccurrences capture site (path ++ [0]) (depth + 1) body ++ spineOccurrences capture site (path ++ [1]) depth replacement
  | path, depth, .collection kind elements rest =>
      spineOccurrencesList capture site path depth 0 elements ++
        rest.toList.map fun name =>
          ⟨⟨name, site, path ++ [elements.length], captureSpine (capture name) depth⟩, depth, some kind⟩

/-- The occurrences of a list of patterns, the `index`-th at child address `index`. -/
def spineOccurrencesList (capture : String → Nat) (site : RulePatternSite) :
    List Nat → Nat → Nat → List Pattern → List SpineOccurrence
  | _, _, _, [] => []
  | path, depth, index, pattern :: patterns =>
      spineOccurrences capture site (path ++ [index]) depth pattern ++
        spineOccurrencesList capture site path depth (index + 1) patterns
end

mutual
/-- The occurrences of a pattern read the capture of each metavariable occurring in it, and nothing else of it. -/
theorem spineOccurrences_congr {first second : String → Nat} (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern),
      (∀ entry ∈ spineOccurrences second site path depth pattern,
        first entry.occurrence.name = second entry.occurrence.name) →
      spineOccurrences first site path depth pattern = spineOccurrences second site path depth pattern
  | _, _, .bvar _, _ => rfl
  | path, depth, .fvar name, agree => by
      simp only [spineOccurrences, agree _ (List.mem_singleton_self _)]
  | path, depth, .apply _ arguments, agree => by
      simp only [spineOccurrences] at agree ⊢
      exact spineOccurrencesList_congr site path depth 0 arguments agree
  | path, depth, .lambda _ body, agree => by
      simp only [spineOccurrences] at agree ⊢
      exact spineOccurrences_congr site (path ++ [0]) (depth + 1) body agree
  | path, depth, .multiLambda arity _ body, agree => by
      simp only [spineOccurrences] at agree ⊢
      exact spineOccurrences_congr site (path ++ [0]) (depth + arity) body agree
  | path, depth, .subst body replacement, agree => by
      simp only [spineOccurrences, List.mem_append] at agree ⊢
      rw [spineOccurrences_congr site (path ++ [0]) (depth + 1) body fun entry inside => agree entry (.inl inside),
        spineOccurrences_congr site (path ++ [1]) depth replacement fun entry inside => agree entry (.inr inside)]
  | path, depth, .collection kind elements rest, agree => by
      simp only [spineOccurrences, List.mem_append] at agree ⊢
      rw [spineOccurrencesList_congr site path depth 0 elements fun entry inside => agree entry (.inl inside)]
      congr 1
      cases rest with
      | none => rfl
      | some name =>
          have here := agree ⟨⟨name, site, path ++ [elements.length], captureSpine (second name) depth⟩, depth,
            some kind⟩ (.inr (by simp))
          simp only at here
          simp [here]

/-- The ordered companion. -/
theorem spineOccurrencesList_congr {first second : String → Nat} (site : RulePatternSite) :
    ∀ (path : List Nat) (depth index : Nat) (patterns : List Pattern),
      (∀ entry ∈ spineOccurrencesList second site path depth index patterns,
        first entry.occurrence.name = second entry.occurrence.name) →
      spineOccurrencesList first site path depth index patterns =
        spineOccurrencesList second site path depth index patterns
  | _, _, _, [], _ => rfl
  | path, depth, index, pattern :: patterns, agree => by
      simp only [spineOccurrencesList, List.mem_append] at agree ⊢
      rw [spineOccurrences_congr site (path ++ [index]) depth pattern fun entry inside => agree entry (.inl inside),
        spineOccurrencesList_congr site path depth (index + 1) patterns fun entry inside => agree entry (.inr inside)]
end

mutual
/-- **The scope-correct applier reads bindings only at the occurrences of a pattern**: bindings that give each
metavariable occurring in it the same value apply alike. -/
theorem applyBindingsScoped_congr {sites : Pattern} {first second : Bindings} (capture : String → Nat)
    (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern),
      (∀ entry ∈ spineOccurrences capture site path depth pattern,
        (first.find? (·.1 == entry.occurrence.name)).map (·.2) =
          (second.find? (·.1 == entry.occurrence.name)).map (·.2)) →
      applyBindingsScoped sites first depth pattern = applyBindingsScoped sites second depth pattern
  | _, _, .bvar _, _ => rfl
  | path, depth, .fvar name, agree => by
      have same := agree _ (List.mem_singleton_self _)
      simp only at same
      simp only [applyBindingsScoped]
      cases foundFirst : first.find? (·.1 == name) <;> cases foundSecond : second.find? (·.1 == name) <;>
        simp only [foundFirst, foundSecond, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq]
          at same ⊢
      rename_i firstEntry secondEntry
      obtain ⟨_, firstValue⟩ := firstEntry
      obtain ⟨_, secondValue⟩ := secondEntry
      simp only at same ⊢
      rw [same]
  | path, depth, .apply label arguments, agree => by
      simp only [spineOccurrences] at agree
      simp only [applyBindingsScoped_apply]
      rw [applyBindingsScopedList_congr capture site path depth 0 arguments agree]
  | path, depth, .lambda _ body, agree => by
      simp only [spineOccurrences] at agree
      simp only [applyBindingsScoped]
      rw [applyBindingsScoped_congr capture site (path ++ [0]) (depth + 1) body agree]
  | path, depth, .multiLambda arity _ body, agree => by
      simp only [spineOccurrences] at agree
      simp only [applyBindingsScoped]
      rw [applyBindingsScoped_congr capture site (path ++ [0]) (depth + arity) body agree]
  | path, depth, .subst body replacement, agree => by
      simp only [spineOccurrences, List.mem_append] at agree
      simp only [applyBindingsScoped]
      rw [applyBindingsScoped_congr capture site (path ++ [0]) (depth + 1) body fun entry inside =>
          agree entry (.inl inside),
        applyBindingsScoped_congr capture site (path ++ [1]) depth replacement fun entry inside =>
          agree entry (.inr inside)]
  | path, depth, .collection kind elements rest, agree => by
      simp only [spineOccurrences, List.mem_append] at agree
      have elementsSame := applyBindingsScopedList_congr (sites := sites) capture site path depth 0 elements
        fun entry inside => agree entry (.inl inside)
      have restSame : restSplice sites first depth kind rest = restSplice sites second depth kind rest := by
        cases rest with
        | none => rfl
        | some name =>
            have same := agree ⟨⟨name, site, path ++ [elements.length], captureSpine (capture name) depth⟩, depth,
              some kind⟩ (.inr (by simp))
            simp only at same
            simp only [restSplice]
            cases foundFirst : first.find? (·.1 == name) <;> cases foundSecond : second.find? (·.1 == name) <;>
              simp only [foundFirst, foundSecond, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq]
                at same ⊢
            rename_i firstEntry secondEntry
            obtain ⟨_, firstValue⟩ := firstEntry
            obtain ⟨_, secondValue⟩ := secondEntry
            simp only at same
            subst same
            cases firstValue with
            | collection boundKind members tail => cases tail <;> rfl
            | _ => rfl
      simp only [applyBindingsScoped, applyBindingsScopedList_eq_map, elementsSame, restSame]

/-- The ordered companion. -/
theorem applyBindingsScopedList_congr {sites : Pattern} {first second : Bindings} (capture : String → Nat)
    (site : RulePatternSite) :
    ∀ (path : List Nat) (depth index : Nat) (patterns : List Pattern),
      (∀ entry ∈ spineOccurrencesList capture site path depth index patterns,
        (first.find? (·.1 == entry.occurrence.name)).map (·.2) =
          (second.find? (·.1 == entry.occurrence.name)).map (·.2)) →
      patterns.map (applyBindingsScoped sites first depth) = patterns.map (applyBindingsScoped sites second depth)
  | _, _, _, [], _ => rfl
  | path, depth, index, pattern :: patterns, agree => by
      simp only [spineOccurrencesList, List.mem_append] at agree
      simp only [List.map_cons]
      rw [applyBindingsScoped_congr capture site (path ++ [index]) depth pattern fun entry inside =>
          agree entry (.inl inside),
        applyBindingsScopedList_congr capture site path depth (index + 1) patterns fun entry inside =>
          agree entry (.inr inside)]
end

/-- **The binding declaration of the capture convention**: each declared metavariable depends on binders of the
sorts `sorts` gives it, and each of its occurrences on the two sides receives its capture spine. -/
def captureBindingSpec (rule : RewriteRule) (sorts : String → List TypeExpr) : RuleBindingSpec where
  dependencies := rule.typeContext.map fun entry => (entry.1, sorts entry.1)
  occurrences :=
    (spineOccurrences (fun name => (sorts name).length) .left [] 0 rule.left ++
      spineOccurrences (fun name => (sorts name).length) .right [] 0 rule.right).map SpineOccurrence.occurrence

mutual
theorem spineOccurrences_spine (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern), ∀ entry ∈ spineOccurrences capture site path depth pattern,
      entry.occurrence.arguments = captureSpine (capture entry.occurrence.name) entry.depth
  | _, _, .bvar _, _, inside => by simp [spineOccurrences] at inside
  | _, _, .fvar _, entry, inside => by
      simp only [spineOccurrences, List.mem_singleton] at inside
      subst inside
      rfl
  | path, depth, .apply _ arguments, entry, inside =>
      spineOccurrencesList_spine capture site path depth 0 arguments entry (by simpa [spineOccurrences] using inside)
  | path, depth, .lambda _ body, entry, inside =>
      spineOccurrences_spine capture site (path ++ [0]) (depth + 1) body entry (by simpa [spineOccurrences] using inside)
  | path, depth, .multiLambda arity _ body, entry, inside =>
      spineOccurrences_spine capture site (path ++ [0]) (depth + arity) body entry (by simpa [spineOccurrences] using inside)
  | path, depth, .subst body replacement, entry, inside => by
      simp only [spineOccurrences, List.mem_append] at inside
      rcases inside with inBody | inReplacement
      · exact spineOccurrences_spine capture site _ _ body entry inBody
      · exact spineOccurrences_spine capture site _ _ replacement entry inReplacement
  | path, depth, .collection kind elements rest, entry, inside => by
      simp only [spineOccurrences, List.mem_append, List.mem_map, Option.mem_toList] at inside
      rcases inside with inElements | ⟨name, _, rfl⟩
      · exact spineOccurrencesList_spine capture site path depth 0 elements entry inElements
      · rfl

theorem spineOccurrencesList_spine (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth start : Nat) (patterns : List Pattern),
      ∀ entry ∈ spineOccurrencesList capture site path depth start patterns,
        entry.occurrence.arguments = captureSpine (capture entry.occurrence.name) entry.depth
  | _, _, _, [], _, inside => by simp [spineOccurrencesList] at inside
  | path, depth, start, pattern :: patterns, entry, inside => by
      simp only [spineOccurrencesList, List.mem_append] at inside
      rcases inside with here | later
      · exact spineOccurrences_spine capture site _ _ pattern entry here
      · exact spineOccurrencesList_spine capture site path depth (start + 1) patterns entry later
end

/-! ## The addresses of the occurrences -/

mutual
theorem spineOccurrences_address (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern), ∀ entry ∈ spineOccurrences capture site path depth pattern,
      entry.occurrence.site = site ∧ ∃ relative, entry.occurrence.path = path ++ relative ∧
        occurrenceAt? pattern relative = some entry.occurrence.name
  | _, _, .bvar _, _, inside => by simp [spineOccurrences] at inside
  | path, depth, .fvar name, entry, inside => by
      simp only [spineOccurrences, List.mem_singleton] at inside
      subst inside
      exact ⟨rfl, [], by simp, rfl⟩
  | path, depth, .apply label arguments, entry, inside => by
      obtain ⟨sameSite, index, relative, address, argument, selected, -, found⟩ :=
        spineOccurrencesList_address capture site path depth 0 arguments entry (by simpa [spineOccurrences] using inside)
      rw [Nat.sub_zero] at selected
      refine ⟨sameSite, index :: relative, by simpa using address, ?_⟩
      simp only [occurrenceAt?, selected, Option.bind_some]
      exact found
  | path, depth, .lambda _ body, entry, inside => by
      obtain ⟨sameSite, relative, address, found⟩ :=
        spineOccurrences_address capture site (path ++ [0]) (depth + 1) body entry (by simpa [spineOccurrences] using inside)
      exact ⟨sameSite, 0 :: relative, by simpa using address, found⟩
  | path, depth, .multiLambda arity _ body, entry, inside => by
      obtain ⟨sameSite, relative, address, found⟩ :=
        spineOccurrences_address capture site (path ++ [0]) (depth + arity) body entry (by simpa [spineOccurrences] using inside)
      exact ⟨sameSite, 0 :: relative, by simpa using address, found⟩
  | path, depth, .subst body replacement, entry, inside => by
      simp only [spineOccurrences, List.mem_append] at inside
      rcases inside with inBody | inReplacement
      · obtain ⟨sameSite, relative, address, found⟩ :=
          spineOccurrences_address capture site (path ++ [0]) (depth + 1) body entry inBody
        exact ⟨sameSite, 0 :: relative, by simpa using address, found⟩
      · obtain ⟨sameSite, relative, address, found⟩ :=
          spineOccurrences_address capture site (path ++ [1]) depth replacement entry inReplacement
        exact ⟨sameSite, 1 :: relative, by simpa using address, found⟩
  | path, depth, .collection kind elements rest, entry, inside => by
      simp only [spineOccurrences, List.mem_append, List.mem_map, Option.mem_toList] at inside
      rcases inside with inElements | ⟨name, named, rfl⟩
      · obtain ⟨sameSite, index, relative, address, argument, selected, -, found⟩ :=
          spineOccurrencesList_address capture site path depth 0 elements entry inElements
        rw [Nat.sub_zero] at selected
        have within : index < elements.length := (List.getElem?_eq_some_iff.mp selected).1
        refine ⟨sameSite, index :: relative, by simpa using address, ?_⟩
        simp only [occurrenceAt?, ite_eq_left within, selected, Option.bind_some]
        exact found
      · refine ⟨rfl, [elements.length], rfl, ?_⟩
        simp [occurrenceAt?, named]

theorem spineOccurrencesList_address (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth start : Nat) (patterns : List Pattern),
      ∀ entry ∈ spineOccurrencesList capture site path depth start patterns,
        entry.occurrence.site = site ∧ ∃ index relative, entry.occurrence.path = path ++ index :: relative ∧
          ∃ pattern, patterns[index - start]? = some pattern ∧ start ≤ index ∧
            occurrenceAt? pattern relative = some entry.occurrence.name
  | _, _, _, [], _, inside => by simp [spineOccurrencesList] at inside
  | path, depth, start, pattern :: patterns, entry, inside => by
      simp only [spineOccurrencesList, List.mem_append] at inside
      rcases inside with here | later
      · obtain ⟨sameSite, relative, address, found⟩ :=
          spineOccurrences_address capture site (path ++ [start]) depth pattern entry here
        exact ⟨sameSite, start, relative, by simpa using address, pattern, by simp, le_rfl, found⟩
      · obtain ⟨sameSite, index, relative, address, other, selected, after, found⟩ :=
          spineOccurrencesList_address capture site path depth (start + 1) patterns entry later
        refine ⟨sameSite, index, relative, address, other, ?_, by omega, found⟩
        rw [show index - start = (index - (start + 1)) + 1 by omega]
        simpa using selected
end

theorem append_cons_ne {path first second : List Nat} {i j : Nat} (different : i ≠ j) :
    path ++ i :: first ≠ path ++ j :: second := by
  intro same
  exact different (List.cons.inj (List.append_cancel_left same)).1

mutual
/-- **Distinct occurrences have distinct addresses.** -/
theorem spineOccurrences_nodup (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern),
      ((spineOccurrences capture site path depth pattern).map (·.occurrence.path)).Nodup
  | _, _, .bvar _ => by simp [spineOccurrences]
  | _, _, .fvar _ => by simp [spineOccurrences]
  | path, depth, .apply _ arguments => by
      simpa [spineOccurrences] using spineOccurrencesList_nodup capture site path depth 0 arguments
  | path, depth, .lambda _ body => by
      simpa [spineOccurrences] using spineOccurrences_nodup capture site (path ++ [0]) (depth + 1) body
  | path, depth, .multiLambda arity _ body => by
      simpa [spineOccurrences] using spineOccurrences_nodup capture site (path ++ [0]) (depth + arity) body
  | path, depth, .subst body replacement => by
      simp only [spineOccurrences, List.map_append]
      refine List.nodup_append.mpr ⟨spineOccurrences_nodup capture site _ _ body,
        spineOccurrences_nodup capture site _ _ replacement, ?_⟩
      intro first inFirst second inSecond same
      obtain ⟨entry, entryInside, rfl⟩ := List.mem_map.mp inFirst
      obtain ⟨other, otherInside, rfl⟩ := List.mem_map.mp inSecond
      obtain ⟨-, relative, address, -⟩ := spineOccurrences_address capture site _ _ body entry entryInside
      obtain ⟨-, relative', address', -⟩ := spineOccurrences_address capture site _ _ replacement other otherInside
      rw [address, address', List.append_assoc, List.append_assoc] at same
      exact append_cons_ne (by decide) same
  | path, depth, .collection kind elements rest => by
      simp only [spineOccurrences, List.map_append]
      refine List.nodup_append.mpr ⟨spineOccurrencesList_nodup capture site path depth 0 elements, ?_, ?_⟩
      · cases rest <;> simp
      · intro first inFirst second inSecond same
        obtain ⟨entry, entryInside, rfl⟩ := List.mem_map.mp inFirst
        obtain ⟨-, index, relative, address, pattern, selected, -, -⟩ :=
          spineOccurrencesList_address capture site path depth 0 elements entry entryInside
        rw [Nat.sub_zero] at selected
        have within : index < elements.length := (List.getElem?_eq_some_iff.mp selected).1
        simp only [List.map_map, List.mem_map, Option.mem_toList, Function.comp_apply] at inSecond
        obtain ⟨name, -, rfl⟩ := inSecond
        rw [address] at same
        exact append_cons_ne (show index ≠ elements.length by omega) same

theorem spineOccurrencesList_nodup (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth start : Nat) (patterns : List Pattern),
      ((spineOccurrencesList capture site path depth start patterns).map (·.occurrence.path)).Nodup
  | _, _, _, [] => by simp [spineOccurrencesList]
  | path, depth, start, pattern :: patterns => by
      simp only [spineOccurrencesList, List.map_append]
      refine List.nodup_append.mpr ⟨spineOccurrences_nodup capture site _ _ pattern,
        spineOccurrencesList_nodup capture site path depth (start + 1) patterns, ?_⟩
      intro first inFirst second inSecond same
      obtain ⟨entry, entryInside, rfl⟩ := List.mem_map.mp inFirst
      obtain ⟨other, otherInside, rfl⟩ := List.mem_map.mp inSecond
      obtain ⟨-, relative, address, -⟩ := spineOccurrences_address capture site _ _ pattern entry entryInside
      obtain ⟨-, index, relative', address', -, -, after, -⟩ :=
        spineOccurrencesList_address capture site path depth (start + 1) patterns other otherInside
      rw [address, address', List.append_assoc] at same
      exact append_cons_ne (show start ≠ index by omega) same
end

/-! ## The declaration supplies the capture spines -/

theorem filter_eq_singleton {α β : Type} {key : α → β} {keep : α → Bool} :
    ∀ {items : List α}, (items.map key).Nodup → ∀ {item : α}, item ∈ items → keep item = true →
      (∀ other ∈ items, keep other = true → key other = key item) → items.filter keep = [item]
  | [], _, _, inside, _, _ => absurd inside List.not_mem_nil
  | first :: rest, distinct, item, inside, kept, unique => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at distinct
      obtain ⟨fresh, distinctRest⟩ := distinct
      rcases List.mem_cons.mp inside with rfl | later
      · have none : rest.filter keep = [] := List.filter_eq_nil_iff.mpr fun other inRest kept' =>
          fresh ⟨other, inRest, unique other (List.mem_cons_of_mem _ inRest) (by simpa using kept')⟩
        simp [kept, none]
      · have dropped : keep first = false := by
          cases firstKept : keep first with
          | false => rfl
          | true => exact absurd ⟨item, later, (unique first List.mem_cons_self firstKept).symm⟩ fresh
        rw [List.filter_cons, dropped]
        exact filter_eq_singleton distinctRest later kept fun other inRest => unique other (List.mem_cons_of_mem _ inRest)

theorem dependencies?_captureBindingSpec {rule : RewriteRule} {sorts : String → List TypeExpr}
    (distinct : (rule.typeContext.map Prod.fst).Nodup) {name : String}
    (declared : name ∈ rule.typeContext.map Prod.fst) :
    dependencies? (captureBindingSpec rule sorts) name = some (sorts name) := by
  have rows : (captureBindingSpec rule sorts).dependencies =
      (rule.typeContext.map Prod.fst).map fun key => (key, sorts key) := by
    simp [captureBindingSpec, List.map_map, Function.comp_def]
  have selected : ((rule.typeContext.map Prod.fst).map fun key => (key, sorts key)).filter
      (fun entry => entry.1 == name) = [(name, sorts name)] := by
    rw [List.filter_map]
    have names : (rule.typeContext.map Prod.fst).filter ((fun entry : String × List TypeExpr => entry.1 == name) ∘
        fun key => (key, sorts key)) = [name] := by
      change (rule.typeContext.map Prod.fst).filter (· == name) = [name]
      rw [List.filter_beq, List.count_eq_one_of_mem distinct declared]
      rfl
    rw [names]
    rfl
  simp only [dependencies?, rows, selected]

/-- The rows of one side of the capture declaration select no occurrence of the other side. -/
theorem filter_rows_other_side {sorts : String → List TypeExpr} {side other : RulePatternSite} {pattern : Pattern}
    (differ : side ≠ other) (name : String) (path : List Nat) :
    ((spineOccurrences (fun name => (sorts name).length) side [] 0 pattern).map SpineOccurrence.occurrence).filter
        (fun row => row.name == name && row.site == other && row.path == path) = [] := by
  refine List.filter_eq_nil_iff.mpr fun row inRows kept => ?_
  obtain ⟨entry, entryInside, rfl⟩ := List.mem_map.mp inRows
  have sameSite := (spineOccurrences_address _ side [] 0 pattern entry entryInside).1
  simp only [sameSite, Bool.and_eq_true, beq_iff_eq] at kept
  exact differ kept.1.2

/-- **The capture declaration supplies, at each occurrence of a declared metavariable on either side, the capture
spine of its capture under the occurrence's binders.** -/
theorem arguments?_captureBindingSpec {rule : RewriteRule} {sorts : String → List TypeExpr}
    (distinct : (rule.typeContext.map Prod.fst).Nodup) {side : RulePatternSite} {pattern : Pattern}
    (sided : (side = .left ∧ pattern = rule.left) ∨ (side = .right ∧ pattern = rule.right))
    {entry : SpineOccurrence}
    (inside : entry ∈ spineOccurrences (fun name => (sorts name).length) side [] 0 pattern)
    (declared : entry.occurrence.name ∈ rule.typeContext.map Prod.fst) :
    arguments? rule (captureBindingSpec rule sorts) entry.occurrence.name side entry.occurrence.path =
      some (captureSpine (sorts entry.occurrence.name).length entry.depth) := by
  obtain ⟨sameSite, relative, address, found⟩ := spineOccurrences_address _ side [] 0 pattern entry inside
  simp only [List.nil_append] at address
  have onSide : sitePattern? rule side = some pattern := by
    rcases sided with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have occurs : occurrenceAt? pattern entry.occurrence.path = some entry.occurrence.name := by
    rw [address]
    exact found
  have spine : entry.occurrence.arguments = captureSpine (sorts entry.occurrence.name).length entry.depth :=
    spineOccurrences_spine (fun name => (sorts name).length) side [] 0 pattern entry inside
  have declaredAt : ∀ (row : MetavariableOccurrence), row.site = side → row.path = entry.occurrence.path →
      row.name = entry.occurrence.name → occurrenceDeclared rule row = true := by
    intro row site path name
    simp [occurrenceDeclared, site, path, name, onSide, occurs]
  have selected : (captureBindingSpec rule sorts).occurrences.filter (fun row =>
      row.name == entry.occurrence.name && row.site == side && row.path == entry.occurrence.path) =
      [entry.occurrence] := by
    have own : ((spineOccurrences (fun name => (sorts name).length) side [] 0 pattern).map
        SpineOccurrence.occurrence).filter (fun row => row.name == entry.occurrence.name && row.site == side &&
          row.path == entry.occurrence.path) = [entry.occurrence] := by
      refine filter_eq_singleton (key := MetavariableOccurrence.path) ?_ (List.mem_map_of_mem inside) ?_ ?_
      · simpa [List.map_map, Function.comp_def] using spineOccurrences_nodup (fun name => (sorts name).length) side
          [] 0 pattern
      · simp [sameSite]
      · intro other _ kept
        simp only [Bool.and_eq_true, beq_iff_eq] at kept
        exact kept.2
    simp only [captureBindingSpec, List.map_append, List.filter_append]
    rcases sided with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [own, filter_rows_other_side (by decide) _ _, List.append_nil]
    · rw [own, filter_rows_other_side (by decide) _ _, List.nil_append]
  have declaredHere : occurrenceDeclared rule ⟨entry.occurrence.name, side, entry.occurrence.path, []⟩ = true :=
    declaredAt _ rfl rfl rfl
  have declaredRow : occurrenceDeclared rule entry.occurrence = true := declaredAt entry.occurrence sameSite rfl rfl
  rw [arguments?, dependencies?_captureBindingSpec distinct declared]
  simp only [Option.bind_eq_bind, Option.bind_some, declaredHere, guard, ↓reduceIte, Option.pure_def, selected,
    declaredRow, spine, captureSpine_length, beq_self_eq_true, Bool.and_self]

/-! ## The canonical form of a declaration

A rule without a declaration is read by the capture convention (`ReferenceStep.ruleReduct?_captureBindingSpec`): the
value of a metavariable may use the binders above its left occurrences, and every use of it supplies them. So a
declaration that is the capture convention says what no declaration says, and its canonical form is none. -/

/-- A call may supply contextual arguments which are absent from both
endpoints. Erasing such a declaration loses the premise's meaning. -/
def endpointsOnly (spec : RuleBindingSpec) : Bool :=
  spec.occurrences.all fun o => match o.site with
    | .premise .. => false
    | _ => true

/-- **A declaration that is the capture convention of a rule**: each occurrence of a metavariable on either side
receives the capture spine of its declared dependencies at its depth, an occurrence on the left side stands under as
many binders as its metavariable depends on, and one on the right side under at least as many. A metavariable that may
not use a binder above its left occurrence, as `F` may not use `x` in `λx. F x = F`, has a declaration that says more
than the convention. -/
def isCaptureConvention (rule : RewriteRule) (spec : RuleBindingSpec) : Bool :=
  let capture := fun name => ((dependencies? spec name).getD []).length
  endpointsOnly spec &&
  (((spineOccurrences capture .left [] 0 rule.left).all fun entry =>
      arguments? rule spec entry.occurrence.name entry.occurrence.site entry.occurrence.path ==
          some entry.occurrence.arguments &&
        entry.depth == capture entry.occurrence.name) &&
    (spineOccurrences capture .right [] 0 rule.right).all fun entry =>
      arguments? rule spec entry.occurrence.name entry.occurrence.site entry.occurrence.path ==
          some entry.occurrence.arguments &&
        decide (capture entry.occurrence.name ≤ entry.depth))

/-- **The canonical form of a rule's declaration**: none when it is the capture convention, the declaration
otherwise. An equation's is that of its forward rule. -/
def canonicalDeclaration (rule : RewriteRule) : Option RuleBindingSpec :=
  match rule.bindings with
  | some spec => if isCaptureConvention rule spec then none else some spec
  | none => none

theorem retain_premise {r : RewriteRule} {s : RuleBindingSpec} (present : r.bindings = some s)
    {o : MetavariableOccurrence} (known : o ∈ s.occurrences)
    {i depth port : Nat} (location : o.site = .premise i depth port) :
    canonicalDeclaration r = some s := by
  have required : endpointsOnly s = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    have h := List.all_eq_true.mp ok o known
    rw [location] at h
    contradiction
  simp [canonicalDeclaration,present,isCaptureConvention,required]

/-- A declaration supplies the occurrences at a site as the site reads them. -/
theorem arguments?_congr {first second : RewriteRule} {site : RulePatternSite}
    (same : sitePattern? first site = sitePattern? second site) (spec : RuleBindingSpec) (name : String)
    (path : List Nat) : arguments? first spec name site path = arguments? second spec name site path := by
  have declared : ∀ row : MetavariableOccurrence, row.site = site →
      occurrenceDeclared first row = occurrenceDeclared second row := by
    intro row onSite
    simp only [occurrenceDeclared, onSite, same]
  unfold arguments?
  cases dependencies? spec name with
  | none => rfl
  | some dependencies =>
      simp only [Option.bind_eq_bind, Option.bind_some, declared ⟨name, site, path, []⟩ rfl]
      cases selected : spec.occurrences.filter
          (fun row => row.name == name && row.site == site && row.path == path) with
      | nil => rfl
      | cons row rest =>
          cases rest with
          | nil =>
              have member : row ∈ spec.occurrences.filter
                  (fun row => row.name == name && row.site == site && row.path == path) := by
                rw [selected]
                exact List.mem_singleton_self row
              have onSite : row.site = site := by
                simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at member
                exact member.2.1.2
              simp only [declared row onSite]
          | cons _ _ => rfl

/-- **Whether a declaration is the capture convention reads only the rule's sides.** -/
theorem isCaptureConvention_congr {first second : RewriteRule} (left : first.left = second.left)
    (right : first.right = second.right) (spec : RuleBindingSpec) :
    isCaptureConvention first spec = isCaptureConvention second spec := by
  have onSite : ∀ {site : RulePatternSite} {pattern : Pattern} (capture : String → Nat),
      sitePattern? first site = sitePattern? second site → ∀ entry ∈ spineOccurrences capture site [] 0 pattern,
        arguments? first spec entry.occurrence.name entry.occurrence.site entry.occurrence.path =
          arguments? second spec entry.occurrence.name entry.occurrence.site entry.occurrence.path := by
    intro site pattern capture same entry member
    rw [(spineOccurrences_address _ site [] 0 pattern entry member).1, arguments?_congr same]
  unfold isCaptureConvention
  rw [left, right]
  apply congrArg (and (endpointsOnly spec))
  refine congrArg₂ and (Bool.eq_iff_iff.mpr ?_) (Bool.eq_iff_iff.mpr ?_) <;> simp only [List.all_eq_true] <;>
    refine forall₂_congr fun entry member => ?_
  · rw [onSite _ (by simp only [sitePattern?, left]) entry member]
  · rw [onSite _ (by simp only [sitePattern?, right]) entry member]

/-- A declaration in canonical form is the rule's own. -/
theorem canonicalDeclaration_bindings {rule : RewriteRule} {spec : RuleBindingSpec}
    (canonical : canonicalDeclaration rule = some spec) : rule.bindings = some spec := by
  unfold canonicalDeclaration at canonical
  cases bound : rule.bindings with
  | none => simp [bound] at canonical
  | some declared =>
      simp only [bound] at canonical
      split at canonical
      · cases canonical
      · cases canonical
        rfl

/-- **A declaration's canonical form reads only the rule's sides and its declaration.** -/
theorem canonicalDeclaration_congr {first second : RewriteRule} (left : first.left = second.left)
    (right : first.right = second.right) (bindings : first.bindings = second.bindings) :
    canonicalDeclaration first = canonicalDeclaration second := by
  unfold canonicalDeclaration
  rw [bindings]
  simp only [isCaptureConvention_congr left right]

/-! ## The core reading is the scope-correct applier -/

/-- The raw values of an assignment, as bindings. -/
def assignedValues (assignment : ScopedRuleMatching.Assignment) : Bindings :=
  assignment.map fun entry => (entry.1, entry.2.body)

theorem find?_assignedValues (assignment : ScopedRuleMatching.Assignment) (name : String) :
    (assignedValues assignment).find? (fun entry => entry.1 == name) =
      (assignment.find? (fun entry => entry.1 == name)).map fun entry => (entry.1, entry.2.body) := by
  simp only [assignedValues, List.find?_map]
  rfl

/-- **An occurrence the core reads as the applier does**, at the value of its metavariable: the declaration
supplies its capture spine, its metavariable has the value at the ambient context with as many dependencies as
its capture binders, captured in `sites` under them and used under at least as many binders, and a rest's value
is a closed collection of the collection's kind. -/
structure ReadsAsApplier (rule : RewriteRule) (spec : RuleBindingSpec) (ambient : Nat)
    (assignment : ScopedRuleMatching.Assignment) (sites : Pattern) (capture : String → Nat)
    (entry : SpineOccurrence) (value : ContextualValue) : Prop where
  arguments : arguments? rule spec entry.occurrence.name .right entry.occurrence.path =
    some (captureSpine (capture entry.occurrence.name) entry.depth)
  assigned : ScopedRuleMatching.lookup assignment entry.occurrence.name = some value
  dependencies : value.dependencies.length = capture entry.occurrence.name
  sameAmbient : value.ambient = ambient
  bodyScoped : value.body.isWellScopedAt (capture entry.occurrence.name + ambient) = true
  captured : captureDepth entry.occurrence.name 0 sites = some (capture entry.occurrence.name)
  fits : capture entry.occurrence.name ≤ entry.depth
  spliced : ∀ kind, entry.restKind = some kind → ∃ elements, value.body = .collection kind elements none

theorem ReadsAsApplier.instantiated {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat}
    {assignment : ScopedRuleMatching.Assignment} {sites : Pattern} {capture : String → Nat} {entry : SpineOccurrence}
    {value : ContextualValue} (reads : ReadsAsApplier rule spec ambient assignment sites capture entry value) :
    instantiateValue? value ambient entry.depth (captureSpine (capture entry.occurrence.name) entry.depth) =
      some (liftBVars 0 (entry.depth - capture entry.occurrence.name) value.body) := by
  rw [← reads.dependencies]
  exact instantiateValue?_captureSpine value ambient entry.depth reads.sameAmbient
    (reads.dependencies ▸ reads.fits) (reads.dependencies ▸ reads.bodyScoped)

theorem ReadsAsApplier.found {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat}
    {assignment : ScopedRuleMatching.Assignment} {sites : Pattern} {capture : String → Nat} {entry : SpineOccurrence}
    {value : ContextualValue} (reads : ReadsAsApplier rule spec ambient assignment sites capture entry value) :
    ∃ key, (assignedValues assignment).find? (fun e => e.1 == entry.occurrence.name) = some (key, value.body) := by
  have assigned := reads.assigned
  simp only [ScopedRuleMatching.lookup, Option.map_eq_some_iff] at assigned
  obtain ⟨⟨key, other⟩, found, same⟩ := assigned
  refine ⟨key, ?_⟩
  rw [find?_assignedValues, found]
  simp only at same
  rw [same]
  rfl

mutual
/-- **Where every occurrence reads as the applier, the core instantiates a right-side pattern as the applier
does.** -/
theorem instantiateWith?_eq_applyBindingsScoped {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat}
    {assignment : ScopedRuleMatching.Assignment} {sites : Pattern} {capture : String → Nat} :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern),
      (∀ entry ∈ spineOccurrences capture .right path depth pattern,
        ∃ value, ReadsAsApplier rule spec ambient assignment sites capture entry value) →
      ScopedRuleMatching.instantiateWith? instantiateBVar rule spec ambient .right path depth assignment pattern =
        some (applyBindingsScoped sites (assignedValues assignment) depth pattern)
  | _, _, .bvar index, _ => by
      simp only [ScopedRuleMatching.instantiateWith?, applyBindingsScoped]
  | path, depth, .fvar name, reads => by
      obtain ⟨value, here⟩ := reads _ (List.mem_singleton_self _)
      obtain ⟨key, found⟩ := here.found
      simp only [ScopedRuleMatching.instantiateWith?, here.assigned, here.arguments, Option.bind_eq_bind,
        Option.bind_some]
      rw [here.instantiated]
      simp only [applyBindingsScoped, found, here.captured]
  | path, depth, .apply label arguments, reads => by
      simp only [ScopedRuleMatching.instantiateWith?, Option.bind_eq_bind]
      rw [instantiateArgsWith?_eq_applyBindingsScoped path depth 0 arguments (by simpa [spineOccurrences] using reads)]
      simp only [Option.bind_some, applyBindingsScoped_apply]
  | path, depth, .lambda name body, reads => by
      simp only [ScopedRuleMatching.instantiateWith?, Option.bind_eq_bind]
      rw [instantiateWith?_eq_applyBindingsScoped (path ++ [0]) (depth + 1) body (by simpa [spineOccurrences] using reads)]
      simp only [Option.bind_some, applyBindingsScoped]
  | path, depth, .multiLambda arity names body, reads => by
      simp only [ScopedRuleMatching.instantiateWith?, Option.bind_eq_bind]
      rw [instantiateWith?_eq_applyBindingsScoped (path ++ [0]) (depth + arity) body
        (by simpa [spineOccurrences] using reads)]
      simp only [Option.bind_some, applyBindingsScoped]
  | path, depth, .subst body replacement, reads => by
      simp only [spineOccurrences, List.mem_append] at reads
      simp only [ScopedRuleMatching.instantiateWith?, Option.bind_eq_bind]
      rw [instantiateWith?_eq_applyBindingsScoped (path ++ [0]) (depth + 1) body (fun e inside => reads e (.inl inside)),
        instantiateWith?_eq_applyBindingsScoped (path ++ [1]) depth replacement (fun e inside => reads e (.inr inside))]
      simp only [Option.bind_some, applyBindingsScoped]
  | path, depth, .collection kind elements rest, reads => by
      simp only [spineOccurrences, List.mem_append] at reads
      simp only [ScopedRuleMatching.instantiateWith?, Option.bind_eq_bind]
      rw [instantiateArgsWith?_eq_applyBindingsScoped path depth 0 elements (fun e inside => reads e (.inl inside))]
      simp only [Option.bind_some]
      cases rest with
      | none =>
          simp only [applyBindingsScoped, applyBindingsScopedList_eq_map, restSplice, List.append_nil]
      | some name =>
          obtain ⟨value, here⟩ := reads ⟨⟨name, .right, path ++ [elements.length],
            captureSpine (capture name) depth⟩, depth, some kind⟩ (.inr (by simp))
          obtain ⟨elementsOfRest, isCollection⟩ := here.spliced kind rfl
          obtain ⟨key, found⟩ := here.found
          simp only at here found isCollection
          simp only [here.assigned, here.arguments, Option.bind_some]
          rw [here.instantiated, isCollection]
          simp only [liftBVars, liftBVarsList_eq_map, beq_self_eq_true, ↓reduceIte, Option.bind_some]
          rw [isCollection] at found
          simp only [applyBindingsScoped, applyBindingsScopedList_eq_map, restSplice, found, beq_self_eq_true,
            ↓reduceIte, here.captured]

/-- The ordered companion. -/
theorem instantiateArgsWith?_eq_applyBindingsScoped {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat}
    {assignment : ScopedRuleMatching.Assignment} {sites : Pattern} {capture : String → Nat} :
    ∀ (path : List Nat) (depth start : Nat) (patterns : List Pattern),
      (∀ entry ∈ spineOccurrencesList capture .right path depth start patterns,
        ∃ value, ReadsAsApplier rule spec ambient assignment sites capture entry value) →
      ScopedRuleMatching.instantiateArgsWith? instantiateBVar rule spec ambient .right path depth assignment start
          patterns =
        some (patterns.map (applyBindingsScoped sites (assignedValues assignment) depth))
  | _, _, _, [], _ => by simp only [ScopedRuleMatching.instantiateArgsWith?, List.map_nil]
  | path, depth, start, pattern :: patterns, reads => by
      simp only [spineOccurrencesList, List.mem_append] at reads
      simp only [ScopedRuleMatching.instantiateArgsWith?, Option.bind_eq_bind]
      rw [instantiateWith?_eq_applyBindingsScoped (path ++ [start]) depth pattern (fun e inside => reads e (.inl inside)),
        instantiateArgsWith?_eq_applyBindingsScoped path depth (start + 1) patterns
          (fun e inside => reads e (.inr inside))]
      simp only [Option.bind_some, List.map_cons]
end

/-- **The core reading of a rule under the capture declaration is the scope-correct applier.** For a rule whose
metavariable names are distinct, whose right side uses each metavariable under at least its capture binders, and
whose right rests are spliced, with values at the ambient context that depend on exactly the capture binders the
sorts `sorts` give, the core's reduct under `captureBindingSpec rule sorts` is the scope-correct reduct at binding
sites `sites` that capture each metavariable under its sorts' binders. -/
theorem reduct?_captureBindingSpec {rule : RewriteRule} {sorts : String → List TypeExpr} {ambient : Nat}
    {assignment : ScopedRuleMatching.Assignment} {sites : Pattern}
    (distinct : (rule.typeContext.map Prod.fst).Nodup)
    (declared : ∀ entry ∈ spineOccurrences (fun name => (sorts name).length) .right [] 0 rule.right,
      entry.occurrence.name ∈ rule.typeContext.map Prod.fst)
    (valued : ∀ entry ∈ spineOccurrences (fun name => (sorts name).length) .right [] 0 rule.right,
      ∃ value, ScopedRuleMatching.lookup assignment entry.occurrence.name = some value ∧
        value.dependencies.length = (sorts entry.occurrence.name).length ∧ value.ambient = ambient ∧
        value.body.isWellScopedAt ((sorts entry.occurrence.name).length + ambient) = true ∧
        (∀ kind, entry.restKind = some kind → ∃ elements, value.body = .collection kind elements none))
    (captured : ∀ entry ∈ spineOccurrences (fun name => (sorts name).length) .right [] 0 rule.right,
      captureDepth entry.occurrence.name 0 sites = some (sorts entry.occurrence.name).length)
    (fits : ∀ entry ∈ spineOccurrences (fun name => (sorts name).length) .right [] 0 rule.right,
      (sorts entry.occurrence.name).length ≤ entry.depth) :
    ScopedRuleMatching.reduct? rule (captureBindingSpec rule sorts) ambient assignment =
      some (applyBindingsScoped sites (assignedValues assignment) 0 rule.right) := by
  refine instantiateWith?_eq_applyBindingsScoped (capture := fun name => (sorts name).length) [] 0 rule.right
    fun entry inside => ?_
  obtain ⟨value, assigned, dependencies, sameAmbient, bodyScoped, spliced⟩ := valued entry inside
  exact ⟨value, arguments?_captureBindingSpec distinct (.inr ⟨rfl, rfl⟩) inside (declared entry inside), assigned,
    dependencies,
    sameAmbient, bodyScoped, captured entry inside, fits entry inside, spliced⟩

end Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec

