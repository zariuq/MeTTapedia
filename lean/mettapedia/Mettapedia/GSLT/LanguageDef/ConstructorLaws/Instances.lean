module

public import Mettapedia.GSLT.LanguageDef.ConstructorLaws

/-!
# What is made of canonical values

A rewrite makes its right side from the values of its unknowns. If the values are put in their canonical form first, the
result has the same canonical form (`canonical_instance`). An unknown stands for a term, or for the rest of a
collection, which is handed on member by member (`Laws.shown`). This holds below binders and through substitution,
because each law can still be used after an index is shifted or a value is put in (`canonical_lift`,
`canonical_instantiate`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ConstructorLaws

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (arrange arrange_eq_of_presents presents_of_arrange_eq arrange_mem)

/-! ## Uses of the laws and substitution -/

section Substitution

variable {laws : Laws}

theorem Use.lifted {first second : Pattern} (use : Use laws first second) : ∀ cutoff shift : ℕ,
    Use laws (liftBVars cutoff shift first) (liftBVars cutoff shift second) := by
  induction use with
  | here law =>
    intro cutoff shift
    refine .here ?_
    cases law with
    | cancel known => simpa only [liftBVars, liftBVarsList_eq_map, List.map_singleton] using Law.cancel known
    | order unordered same => simpa only [liftBVars, liftBVarsList_eq_map] using Law.order unordered (same.map _)
    | twice set term terms =>
      simpa only [liftBVars, liftBVarsList_eq_map, List.map_cons] using Law.twice set _ _
    | opens before inner after =>
      simpa only [liftBVars, liftBVarsList_eq_map, List.map_append, List.map_cons] using Law.opens (laws := laws) _ _ _
    | single term => simpa only [liftBVars, liftBVarsList_eq_map, List.map_singleton] using Law.single (laws := laws) _
    | unit named before after =>
      simpa only [liftBVars, liftBVarsList_eq_map, List.map_append, List.map_cons, List.map_nil] using
        Law.unit named _ _
    | empty named => simpa only [liftBVars, liftBVarsList_eq_map, List.map_nil] using Law.empty named
    | close kind terms rest => simpa only [liftBVars, liftBVarsList_eq_map] using Law.close (laws := laws) _ _ _
  | argument label before after _ earlier =>
    intro cutoff shift
    simp only [liftBVars, liftBVarsList_eq_map, List.map_append, List.map_cons]
    exact .argument label _ _ (earlier cutoff shift)
  | lambda binder _ earlier => intro cutoff shift; simp only [liftBVars]; exact .lambda binder (earlier _ shift)
  | multiLambda arity binders _ earlier =>
    intro cutoff shift; simp only [liftBVars]; exact .multiLambda arity binders (earlier _ shift)
  | body replacement _ earlier => intro cutoff shift; simp only [liftBVars]; exact .body _ (earlier _ shift)
  | replacement body _ earlier => intro cutoff shift; simp only [liftBVars]; exact .replacement _ (earlier _ shift)
  | member kind rest before after _ earlier =>
    intro cutoff shift
    simp only [liftBVars, liftBVarsList_eq_map, List.map_append, List.map_cons]
    exact .member kind rest _ _ (earlier cutoff shift)

theorem Use.instantiated (replaced : Pattern) {first second : Pattern} (use : Use laws first second) : ∀ depth : ℕ,
    Use laws (instantiateBVarAt depth replaced first) (instantiateBVarAt depth replaced second) := by
  induction use with
  | here law =>
    intro depth
    refine .here ?_
    cases law with
    | cancel known => simpa only [instantiateBVarAt, List.map_singleton] using Law.cancel known
    | order unordered same => simpa only [instantiateBVarAt] using Law.order unordered (same.map _)
    | twice set term terms => simpa only [instantiateBVarAt, List.map_cons] using Law.twice set _ _
    | opens before inner after =>
      simpa only [instantiateBVarAt, List.map_append, List.map_cons] using Law.opens (laws := laws) _ _ _
    | single term => simpa only [instantiateBVarAt, List.map_singleton] using Law.single (laws := laws) _
    | unit named before after =>
      simpa only [instantiateBVarAt, List.map_append, List.map_cons, List.map_nil] using Law.unit named _ _
    | empty named => simpa only [instantiateBVarAt, List.map_nil] using Law.empty named
    | close kind terms rest => simpa only [instantiateBVarAt] using Law.close (laws := laws) _ _ _
  | argument label before after _ earlier =>
    intro depth
    simp only [instantiateBVarAt, List.map_append, List.map_cons]
    exact .argument label _ _ (earlier depth)
  | lambda binder _ earlier => intro depth; simp only [instantiateBVarAt]; exact .lambda binder (earlier _)
  | multiLambda arity binders _ earlier =>
    intro depth; simp only [instantiateBVarAt]; exact .multiLambda arity binders (earlier _)
  | body replacement _ earlier => intro depth; simp only [instantiateBVarAt]; exact .body _ (earlier _)
  | replacement body _ earlier => intro depth; simp only [instantiateBVarAt]; exact .replacement _ (earlier _)
  | member kind rest before after _ earlier =>
    intro depth
    simp only [instantiateBVarAt, List.map_append, List.map_cons]
    exact .member kind rest _ _ (earlier depth)

/-- Uses in what is put for a bound variable. -/
theorem uses_replaced {first second : Pattern} (uses : Uses laws first second) (body : Pattern) : ∀ depth : ℕ,
    Uses laws (instantiateBVarAt depth first body) (instantiateBVarAt depth second body) := by
  induction body using Pattern.inductionOn with
  | hbvar index =>
    intro depth
    simp only [instantiateBVarAt]
    split
    · exact .refl
    · split
      · exact Uses.lift (fun use => use.lifted 0 depth) uses
      · exact .refl
  | hfvar _ => intro depth; simp only [instantiateBVarAt]; exact .refl
  | happly label arguments each =>
    intro depth
    simp only [instantiateBVarAt]
    exact uses_readings (build := .apply label) (fun before after _ _ use => .argument label before after use)
      arguments [] fun term inside => each term inside depth
  | hlambda binder body inner =>
    intro depth; simp only [instantiateBVarAt]; exact Uses.lift (fun use => .lambda binder use) (inner _)
  | hmultiLambda arity binders body inner =>
    intro depth; simp only [instantiateBVarAt]; exact Uses.lift (fun use => .multiLambda arity binders use) (inner _)
  | hsubst body replacement one two =>
    intro depth
    simp only [instantiateBVarAt]
    exact (Uses.lift (fun use => .body _ use) (one _)).trans (Uses.lift (fun use => .replacement _ use) (two _))
  | hcollection kind members rest each =>
    intro depth
    simp only [instantiateBVarAt]
    exact uses_readings (build := fun parts => .collection kind parts rest)
      (fun before after _ _ use => .member kind rest before after use) members [] fun term inside =>
        each term inside depth

/-- **Terms with one canonical form have one after the indices are shifted.** -/
theorem canonical_lift (apart : laws.Apart) {first second : Pattern}
    (same : laws.canonical first = laws.canonical second) (cutoff shift : ℕ) :
    laws.canonical (liftBVars cutoff shift first) = laws.canonical (liftBVars cutoff shift second) := by
  have one : ∀ term : Pattern, laws.canonical (liftBVars cutoff shift term) =
      laws.canonical (liftBVars cutoff shift (laws.canonical term)) := fun term =>
    (Uses.lift (fun use => use.lifted cutoff shift) (to_canonical term)).canonical_eq apart
  rw [one first, one second, same]

/-- **The canonical form of a substitution** depends only on the canonical forms of its parts. -/
theorem canonical_instantiate (apart : laws.Apart) {first second body other : Pattern}
    (value : laws.canonical first = laws.canonical second) (inner : laws.canonical body = laws.canonical other)
    (depth : ℕ) : laws.canonical (instantiateBVarAt depth first body) =
      laws.canonical (instantiateBVarAt depth second other) := by
  have one : ∀ term value : Pattern, laws.canonical (instantiateBVarAt depth value term) =
      laws.canonical (instantiateBVarAt depth (laws.canonical value) (laws.canonical term)) := fun term value =>
    Uses.canonical_eq apart ((Uses.lift (fun use => use.instantiated value depth) (to_canonical term)).trans
      (uses_replaced (to_canonical value) _ depth))
  rw [one body first, one other second, value, inner]

/-- Collections with one canonical form can be put side by side. -/
theorem canonical_append {kind : CollType} {first second third fourth : List Pattern}
    (one : laws.canonical (.collection kind first none) = laws.canonical (.collection kind second none))
    (two : laws.canonical (.collection kind third none) = laws.canonical (.collection kind fourth none))
    (rest other : Option String) : laws.canonical (.collection kind (first ++ third) rest) =
      laws.canonical (.collection kind (second ++ fourth) other) := by
  by_cases own : kind = laws.kind
  · subst own
    have one := congrArg laws.members one
    have two := congrArg laws.members two
    rw [members_canonical, members_canonical] at one two
    rw [canonical_own, canonical_own]
    congr 1
    refine arrange_eq_of_presents ?_
    simp only [List.map_append, List.flatMap_append]
    exact presents_append (presents_of_arrange_eq one) (presents_of_arrange_eq two)
  · rw [canonical_other own, canonical_other own] at one two
    injection one with _ one
    injection two with _ two
    rw [canonical_other own, canonical_other own, List.map_append, List.map_append, one, two]

end Substitution

/-! ## Values of unknowns -/

/-- Each value is changed in the way that belongs to its name. -/
def mapped (change : String → Pattern → Pattern) (bindings : Bindings) : Bindings :=
  bindings.map fun entry => (entry.1, change entry.1 entry.2)

section Mapped

variable {change : String → Pattern → Pattern}

theorem find_mapped (bindings : Bindings) (name : String) : (mapped change bindings).find? (·.1 == name) =
    (bindings.find? (·.1 == name)).map fun entry => (entry.1, change entry.1 entry.2) := by
  simp only [mapped, List.find?_map, Function.comp_def]

/-- Two values that are the same stay the same, so an unknown that occurs twice still stands for one value. -/
theorem merge_mapped : ∀ {second first whole : Bindings}, mergeBindings first second = some whole →
    mergeBindings (mapped change first) (mapped change second) = some (mapped change whole)
  | [], first, whole, merged => by
      rw [RestMatching.merge_nil, Option.some.injEq] at merged
      subst merged
      rfl
  | entry :: second, first, whole, merged => by
      rw [RestMatching.merge_cons] at merged
      change mergeBindings (mapped change first) ((entry.1, change entry.1 entry.2) :: mapped change second) = _
      rw [RestMatching.merge_cons, find_mapped]
      cases found : first.find? (·.1 == entry.1) with
      | none =>
        rw [found] at merged
        exact merge_mapped (first := entry :: first) merged
      | some hit =>
        rw [found] at merged
        simp only at merged
        split at merged
        · rename_i same
          have same : hit.2 = entry.2 := by simpa using same
          have named : hit.1 = entry.1 := by simpa using List.find?_some found
          simp only [Option.map_some, same, named, beq_self_eq_true, ite_true]
          exact merge_mapped merged
        · cases merged

end Mapped

/-- **The rest of a collection in a canonical form**: its members in their order, still as a collection. -/
def Laws.inside (laws : Laws) : Pattern → Pattern
  | .collection kind terms none =>
      if kind = laws.kind then laws.whole (arrange laws.kind ((terms.map laws.canonical).flatMap laws.members))
      else .collection kind (terms.map laws.canonical) none
  | term => term

/-- **Each unknown stands for the canonical form of what it stood for.** The unknowns in `rests` stand for the rest of a
collection. -/
def Laws.shown (laws : Laws) (rests : List String) : Bindings → Bindings :=
  mapped fun name term => if name ∈ rests then laws.inside term else laws.canonical term

mutual
  /-- Each unknown stands for a term, or, if it is in `rests`, for the rest of a collection. -/
  def roles (rests : List String) : Pattern → Bool
    | .bvar _ => true
    | .fvar name => !rests.contains name
    | .apply _ arguments => rolesList rests arguments
    | .lambda _ body | .multiLambda _ _ body => roles rests body
    | .subst body replacement => roles rests body && roles rests replacement
    | .collection _ terms rest => rolesList rests terms && rest.all rests.contains

  def rolesList (rests : List String) : List Pattern → Bool
    | [] => true
    | pattern :: patterns => roles rests pattern && rolesList rests patterns
end

theorem rolesList_iff {rests : List String} : ∀ {patterns : List Pattern},
    rolesList rests patterns = true ↔ ∀ pattern ∈ patterns, roles rests pattern = true
  | [] => by simp [rolesList]
  | pattern :: patterns => by simp [rolesList, rolesList_iff]

section Instances

variable {laws : Laws}

/-- The rest in its canonical form is the same collection. -/
theorem canonical_inside (term : Pattern) : laws.canonical (laws.inside term) = laws.canonical term := by
  unfold Laws.inside
  split
  · rename_i kind terms
    split
    · rename_i own
      subst own
      rw [canonical_own, canonical_own]
      congr 1
      have each : (arrange laws.kind ((terms.map laws.canonical).flatMap laws.members)).map laws.canonical =
          arrange laws.kind ((terms.map laws.canonical).flatMap laws.members) := by
        refine (List.map_congr_left fun member inside => ?_).trans (List.map_id _)
        obtain ⟨term, there, found⟩ := List.mem_flatMap.mp ((arrange_mem _).mp inside)
        obtain ⟨origin, _, rfl⟩ := List.mem_map.mp there
        exact ((settled_canonical origin).members member found).canonical_eq
      rw [each, flatMap_alone (arrange_alone _), arrange_arrange]
    · rename_i other
      rw [canonical_other other, canonical_other other, List.map_map]
      congr 1
      exact List.map_congr_left fun term _ => canonical_canonical term
  · rfl

/-- What is handed on for a rest has one canonical form with canonical values. -/
theorem canonical_splice (apart : laws.Apart) (sites : Pattern) (bindings : Bindings) (rests : List String) (depth : ℕ)
    (kind : CollType) {rest : Option String} (role : rest.all rests.contains = true) :
    laws.canonical (.collection kind (restSplice sites bindings depth kind rest).1 none) =
      laws.canonical (.collection kind (restSplice sites (laws.shown rests bindings) depth kind rest).1 none) := by
  cases rest with
  | none => rfl
  | some name =>
    have role : name ∈ rests := by simpa using role
    simp only [restSplice, Laws.shown, find_mapped]
    cases found : bindings.find? (·.1 == name) with
    | none => rfl
    | some entry =>
      obtain ⟨label, value⟩ := entry
      obtain rfl : label = name := by simpa using List.find?_some found
      simp only [Option.map_some, role, ite_true]
      cases value with
      | collection other terms tail =>
        cases tail with
        | some _ => rfl
        | none =>
          -- The rest and its canonical form are one collection, and stay so after the indices are shifted.
          obtain ⟨members, shape⟩ : ∃ members, laws.inside (.collection other terms none) =
              .collection other members none := by
            simp only [Laws.inside]
            split
            · rename_i own; subst own; exact ⟨_, rfl⟩
            · exact ⟨_, rfl⟩
          have same := canonical_inside (laws := laws) (.collection other terms none)
          rw [shape] at same ⊢
          by_cases here : other = kind
          · subst here
            simp only [beq_self_eq_true, ite_true]
            cases captureDepth label 0 sites with
            | none => exact same.symm
            | some deep =>
              have moved := canonical_lift apart same.symm 0 (depth - deep)
              simpa only [liftBVars, liftBVarsList_eq_map] using moved
          · simp only [beq_eq_false_iff_ne.mpr here, Bool.false_eq_true, ite_false]
      | _ => rfl

/-- **An instance with canonical values has the same canonical form.** -/
theorem canonical_instance (apart : laws.Apart) (sites : Pattern) (bindings : Bindings) (rests : List String)
    (pattern : Pattern) : ∀ depth : ℕ, roles rests pattern = true →
      laws.canonical (applyBindingsScoped sites bindings depth pattern) =
        laws.canonical (applyBindingsScoped sites (laws.shown rests bindings) depth pattern) := by
  have lists : ∀ {terms : List Pattern} {depth : ℕ}, (∀ term ∈ terms,
      laws.canonical (applyBindingsScoped sites bindings depth term) =
        laws.canonical (applyBindingsScoped sites (laws.shown rests bindings) depth term)) →
      (terms.map (applyBindingsScoped sites bindings depth)).map laws.canonical =
        (terms.map (applyBindingsScoped sites (laws.shown rests bindings) depth)).map laws.canonical := by
    intro terms depth each
    rw [List.map_map, List.map_map]
    exact List.map_congr_left each
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _ _; simp only [applyBindingsScoped]
  | hfvar name =>
    intro depth role
    have role : name ∉ rests := by simpa [roles] using role
    simp only [applyBindingsScoped, Laws.shown, find_mapped]
    cases found : bindings.find? (·.1 == name) with
    | none => rfl
    | some entry =>
      have named : entry.1 = name := by simpa using List.find?_some found
      simp only [Option.map_some, named, role, ite_false]
      cases captureDepth name 0 sites with
      | none => exact (canonical_canonical _).symm
      | some deep => exact canonical_lift apart (canonical_canonical _).symm 0 (depth - deep)
  | happly label arguments each =>
    intro depth role
    simp only [roles, rolesList_iff] at role
    simp only [applyBindingsScoped_apply, canonical_apply]
    rw [lists fun term inside => each term inside depth (role term inside)]
  | hlambda binder body inner | hmultiLambda arity binders body inner =>
    intro depth role
    simp only [applyBindingsScoped, Laws.canonical]
    rw [inner _ (by simpa only [roles] using role)]
  | hsubst body replacement one two =>
    intro depth role
    simp only [roles, Bool.and_eq_true] at role
    simp only [applyBindingsScoped, instantiateBVar]
    exact canonical_instantiate apart (two _ role.2) (one _ role.1) 0
  | hcollection kind members rest each =>
    intro depth role
    simp only [roles, Bool.and_eq_true, rolesList_iff] at role
    simp only [applyBindingsScoped, applyBindingsScopedList_eq_map]
    refine canonical_append ?_ (canonical_splice apart sites bindings rests depth kind role.2) _ _
    have same := lists fun term inside => each term inside depth (role.1 term inside)
    by_cases own : kind = laws.kind
    · subst own; rw [canonical_own, canonical_own, same]
    · rw [canonical_other own, canonical_other own, same]

/-- Without places of capture, the values are put in as they are. -/
theorem applyBindings_eq (bindings : Bindings) (pattern : Pattern) : ∀ depth : ℕ,
    applyBindingsScoped (.bvar 0) bindings depth pattern = applyBindings bindings pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar _ => intro _; simp only [applyBindingsScoped, applyBindings]
  | hfvar name =>
    intro _
    simp only [applyBindingsScoped, applyBindings, captureDepth]
  | happly label arguments each =>
    intro depth
    simp only [applyBindingsScoped_apply, applyBindings]
    rw [List.map_congr_left fun term inside => each term inside depth]
  | hlambda _ _ inner | hmultiLambda _ _ _ inner => intro _; simp only [applyBindingsScoped, applyBindings, inner]
  | hsubst _ _ one two => intro _; simp only [applyBindingsScoped, applyBindings, one, two]
  | hcollection kind members rest each =>
    intro depth
    simp only [applyBindingsScoped, applyBindingsScopedList_eq_map]
    rw [List.map_congr_left fun term inside => each term inside depth]
    cases rest with
    | none => simp [applyBindings, restSplice]
    | some name =>
      simp only [restSplice, captureDepth]
      cases found : bindings.find? (·.1 == name) with
      | none => simp [applyBindings, found]
      | some entry =>
        obtain ⟨_, value⟩ := entry
        cases value with
        | collection other terms tail =>
          cases tail with
          | some _ => simp [applyBindings, found]
          | none => by_cases same : other = kind <;> simp [applyBindings, found, same]
        | _ => simp [applyBindings, found]

/-- **So has an instance whose values are put in as they are**, as in the source of a condition. -/
theorem canonical_applied (apart : laws.Apart) (bindings : Bindings) (rests : List String) {pattern : Pattern}
    (role : roles rests pattern = true) :
    laws.canonical (applyBindings bindings pattern) =
      laws.canonical (applyBindings (laws.shown rests bindings) pattern) := by
  have same := canonical_instance apart (.bvar 0) bindings rests pattern 0 role
  rwa [applyBindings_eq, applyBindings_eq] at same

end Instances

end Mettapedia.GSLT.LanguageDef.ConstructorLaws
