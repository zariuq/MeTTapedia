module

public import Mettapedia.OSLF.MeTTaIL.CanonicalMatching
public import Mettapedia.OSLF.MeTTaIL.Complete.Inversion
public import Mettapedia.OSLF.NativeTypes.Modal.NativeOccurrenceSubstitution
public import Mettapedia.GSLT.LanguageDef.ContextSubstitution

/-!
# The captured rest of a collection

In `New(k. {p, ...rest[k]})` the variable `rest` captures the members that the pattern does not name. It can depend on
the binders around it, here `k`, and a member that uses any other of them is refused. A rest is captured like every
variable: `RuleBinding.recoverValue?` reads the collection of the remaining members. The matchers of whole patterns do
this for every collection of a pattern, at any depth: `GeneralScopedMatch` for bags and vectors, and
`EquationalScopedMatching` for sets as well.

`Complete.Inversion` proves for whole patterns that a match is an instance (`instantiate_of_traced`) and that every
instance is matched (`traced_of_instantiate`), if the arguments of every variable and of every rest are distinct
binders. `EquationalScopedMatchingInstances` has the same for the matcher that forgets the repetitions of sets.
Patterns with explicit substitution are not covered.

This file adds what holds for the captured value.

- `recoverValue?_canonValue`: two presentations of one collection give values with the same canonical form, for binders
  in any order. The values themselves can differ (`turned_binders`).
- `canonValue_unique`: a value is determined by its instance, up to the order of the members.
- `recoverValue?_unselected`: a member with a binder on which the rest does not depend is refused.
- `recoverValue?_substituteAt` and `matches_substituteAt`: terms can be put for free names before or after a match.
  For the variables bound outside the term, `NativeTracedMatchSubstitution.matched_substitutes` says the same.

The examples show why the arguments are distinct binders, and why a collection has at most one rest.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ScopedCollectionRest

open Mettapedia.OSLF.MeTTaIL.Syntax
open Substitution ContextSubstitution RuleBinding ScopedRuleMatching CanonicalBags
open GeneralScopedMatch (Matches Arguments Bag)
open Mettapedia.GSLT.LanguageDef.ContextSubstitution (substituteAt)
open Mettapedia.OSLF.NativeTypes.Modal.NativeOccurrenceSubstitution (shift substitute_shift)

/-! ## The order of the members -/

theorem canonValue_eq {v w : ContextualValue} (same : ValueSame v w) : canonValue v = canonValue w := by
  obtain ⟨dependencies, ambient, body⟩ := same
  cases v
  cases w
  simp_all [canonValue, Same]

/-- **The order in which a collection is written does not matter**, whatever the order of the binders: the captured
values have the same canonical form. -/
theorem recoverValue?_canonValue {target other : Pattern} (same : Same target other)
    (dependencies : List TypeExpr) (ambient depth : Nat) (arguments : List Pattern) :
    (recoverValue? dependencies ambient depth arguments target).map canonValue =
      (recoverValue? dependencies ambient depth arguments other).map canonValue := by
  cases found : recoverValue? dependencies ambient depth arguments target with
  | some value =>
    obtain ⟨recovered, recoveredFound, valueSame⟩ := recoverValue?_same same _ _ _ _ value found
    rw [recoveredFound, Option.map_some, Option.map_some, canonValue_eq valueSame]
  | none =>
    cases otherFound : recoverValue? dependencies ambient depth arguments other with
    | none => rfl
    | some value =>
      obtain ⟨_, impossible, _⟩ := recoverValue?_same same.symm _ _ _ _ value otherFound
      rw [found] at impossible
      cases impossible

/-- **The value is determined by its instance**: two values whose instances at distinct binders are one collection have
the same canonical form. -/
theorem canonValue_unique {v w : ContextualValue} {ambient depth : Nat} {arguments : List Pattern}
    {indices : List Nat} {left right : Pattern} (spine : variableSpine? depth arguments = some indices)
    (dependencies : v.dependencies = w.dependencies)
    (first : instantiateValue? v ambient depth arguments = some left)
    (second : instantiateValue? w ambient depth arguments = some right) (same : Same left right) :
    canonValue v = canonValue w := by
  have agree := recoverValue?_canonValue same v.dependencies ambient depth arguments
  rw [Complete.Inversion.recover_instantiate first spine, dependencies,
    Complete.Inversion.recover_instantiate second spine] at agree
  simpa using agree

/-! ## Binders on which the rest does not depend -/

/-- **A binder that is not among the arguments is refused**, wherever it occurs in the target. -/
theorem recoverValue?_unselected {dependencies : List TypeExpr} {ambient depth : Nat} {arguments : List Pattern}
    {indices : List Nat} {target : Pattern} {binder : Nat}
    (spine : variableSpine? depth arguments = some indices) (below : binder < depth) (unselected : binder ∉ indices)
    (occurs : FreeIn binder target) : recoverValue? dependencies ambient depth arguments target = none := by
  cases found : recoverValue? dependencies ambient depth arguments target with
  | none => rfl
  | some value =>
    exfalso
    obtain ⟨_, inScope, ⟨others, otherSpine, arity⟩, instantiated⟩ := recoverValue?_instance found
    cases Option.some.inj (spine.symm.trans otherSpine)
    obtain ⟨shape, inside, nodup⟩ := RuleBinding.variableSpine?_arguments spine
    have lowered := Complete.Inversion.recovery_after_occurrence depth dependencies.length ambient indices inside nodup
      arity value.body
    rw [← shape, instantiated, recoveryAssignment_eq] at lowered
    have free := occurs.rename (rename := recoveryIndex depth dependencies.length ambient indices)
    rw [lowered] at free
    have small := free.lt_of_scoped inScope
    simp [recoveryIndex, below, unselected] at small

/-! ## Terms for free names -/

private theorem substituteAt_scoped {θ : String → Pattern} {ambient : Nat}
    (fits : ∀ name, (θ name).isWellScopedAt ambient = true) (pattern : Pattern) :
    ∀ cutoff, pattern.isWellScopedAt (cutoff + ambient) = true →
      (substituteAt θ cutoff pattern).isWellScopedAt (cutoff + ambient) = true := by
  induction pattern using Pattern.inductionOn with
  | hbvar index => intro cutoff inScope; rw [substituteAt]; exact inScope
  | hfvar name =>
    intro cutoff _
    rw [substituteAt, Nat.add_comm]
    simpa only [Nat.add_zero] using liftBVars_isWellScopedAt (ambient := ambient) (cutoff := 0) (shift := cutoff)
      (by simpa only [Nat.add_zero] using fits name)
  | happly label arguments ih =>
    intro cutoff inScope
    simp only [substituteAt, Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at inScope ⊢
    exact fun argument member => ih argument member cutoff (inScope argument member)
  | hlambda binder body ih =>
    intro cutoff inScope
    simp only [substituteAt, Pattern.isWellScopedAt] at inScope ⊢
    simpa [Nat.add_right_comm] using ih (cutoff + 1) (by simpa [Nat.add_right_comm] using inScope)
  | hmultiLambda arity binders body ih =>
    intro cutoff inScope
    simp only [substituteAt, Pattern.isWellScopedAt] at inScope ⊢
    simpa [Nat.add_right_comm] using ih (cutoff + arity) (by simpa [Nat.add_right_comm] using inScope)
  | hsubst body replacement ihBody ihReplacement =>
    intro cutoff inScope
    simp only [substituteAt, Pattern.isWellScopedAt, Bool.and_eq_true] at inScope ⊢
    refine ⟨?_, ihReplacement cutoff inScope.2⟩
    simpa [Nat.add_right_comm] using ihBody (cutoff + 1) (by simpa [Nat.add_right_comm] using inScope.1)
  | hcollection kind elements rest ih =>
    intro cutoff inScope
    simp only [substituteAt, Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at inScope ⊢
    exact fun element member => ih element member cutoff (inScope element member)

private theorem occurrence_liftBVars (dependencies depth : Nat) (arguments : List Pattern) (pattern : Pattern)
    (cutoff : Nat) : substitute (lift cutoff (occurrenceAssignment dependencies depth arguments))
      (liftBVars cutoff dependencies pattern) = liftBVars cutoff depth pattern := by
  rw [← substitute_shift, substitute_comp, ← substitute_shift]
  congr 1
  funext index
  simp only [shift]
  by_cases inside : index < cutoff
  · simp [inside, substitute, lift]
  · have beyond : ¬ index + dependencies < cutoff := by omega
    have ambient : ¬ index + dependencies - cutoff < dependencies := by omega
    simp only [inside, ite_false, substitute, lift, beyond, occurrenceAssignment, ambient, liftBVars, Nat.zero_le,
      ite_true]
    congr 1
    omega

/-- Putting terms for free names commutes with the use of a value at distinct binders. -/
private theorem substituteAt_occurrence {dependencies depth : Nat} {indices : List Nat} (θ : String → Pattern)
    (arity : indices.length = dependencies) (body : Pattern) :
    ∀ cutoff, substituteAt θ (depth + cutoff)
        (substitute (lift cutoff (occurrenceAssignment dependencies depth (indices.map Pattern.bvar))) body) =
      substitute (lift cutoff (occurrenceAssignment dependencies depth (indices.map Pattern.bvar)))
        (substituteAt θ (dependencies + cutoff) body) := by
  induction body using Pattern.inductionOn with
  | hbvar index =>
    intro cutoff
    simp only [substitute, lift, substituteAt]
    split
    · rw [substituteAt]
    · simp only [occurrenceAssignment]
      split
      · rename_i _ dependency
        have within : index - cutoff < indices.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem within]
        simp [liftBVars, substituteAt]
      · simp [liftBVars, substituteAt]
  | hfvar name =>
    intro cutoff
    have split (amount : Nat) : liftBVars 0 (amount + cutoff) (θ name) =
        liftBVars cutoff amount (liftBVars 0 cutoff (θ name)) := by
      have shifted := liftBVars_after_insert (θ name) 0 cutoff amount
      rw [Nat.zero_add] at shifted
      rw [shifted, Nat.add_comm]
    simp only [substitute, substituteAt]
    rw [split, split, occurrence_liftBVars]
  | happly label arguments ih =>
    intro cutoff
    simp only [substitute, substituteList_eq_map, substituteAt, List.map_map]
    exact congrArg (Pattern.apply label) (List.map_congr_left fun argument member => ih argument member cutoff)
  | hlambda binder body ih =>
    intro cutoff
    simp only [substitute, substituteAt, lift_lift]
    exact congrArg (Pattern.lambda binder)
      (by simpa [Nat.add_assoc, Nat.add_comm 1 cutoff] using ih (cutoff + 1))
  | hmultiLambda arity binders body ih =>
    intro cutoff
    simp only [substitute, substituteAt, lift_lift]
    exact congrArg (Pattern.multiLambda arity binders)
      (by simpa [Nat.add_assoc, Nat.add_comm arity cutoff] using ih (cutoff + arity))
  | hsubst body replacement ihBody ihReplacement =>
    intro cutoff
    simp only [substitute, substituteAt, lift_lift]
    exact congrArg₂ Pattern.subst (by simpa [Nat.add_assoc, Nat.add_comm 1 cutoff] using ihBody (cutoff + 1))
      (ihReplacement cutoff)
  | hcollection kind elements rest ih =>
    intro cutoff
    simp only [substitute, substituteList_eq_map, substituteAt, List.map_map]
    exact congrArg (fun items => Pattern.collection kind items rest)
      (List.map_congr_left fun element member => ih element member cutoff)

/-- A captured value with the terms `θ` for its free names, lifted past the binders on which it depends. -/
def substituteValue (θ : String → Pattern) (value : ContextualValue) : ContextualValue :=
  { value with body := substituteAt θ value.dependencies.length value.body }

/-- **Terms for free names, before or after the capture.** -/
theorem recoverValue?_substituteAt {θ : String → Pattern} {dependencies : List TypeExpr} {ambient depth : Nat}
    {arguments : List Pattern} {target : Pattern} {value : ContextualValue}
    (fits : ∀ name, (θ name).isWellScopedAt ambient = true)
    (found : recoverValue? dependencies ambient depth arguments target = some value) :
    recoverValue? dependencies ambient depth arguments (substituteAt θ depth target) =
      some (substituteValue θ value) := by
  obtain ⟨shape, inScope, ⟨indices, spine, arity⟩, instantiated⟩ := recoverValue?_instance found
  have again := recoverValue?_substitute (ambient := ambient) spine arity
    (substituteAt_scoped fits value.body dependencies.length inScope)
  have commutes := substituteAt_occurrence (depth := depth) θ arity value.body 0
  obtain ⟨rfl, -, -⟩ := RuleBinding.variableSpine?_arguments spine
  simp only [Nat.add_zero, lift_zero] at commutes
  rw [← commutes, instantiated] at again
  rw [again, shape]
  rfl

/-- Every captured value with the terms `θ` for its free names. -/
def substituteAssignment (θ : String → Pattern) (assignment : ScopedRuleMatching.Assignment) :
    ScopedRuleMatching.Assignment :=
  assignment.map fun entry => (entry.1, substituteValue θ entry.2)

theorem lookup_substituteAssignment (θ : String → Pattern) (assignment : ScopedRuleMatching.Assignment)
    (name : String) :
    lookup (substituteAssignment θ assignment) name = (lookup assignment name).map (substituteValue θ) := by
  induction assignment with
  | nil => rfl
  | cons entry rest ih =>
    by_cases here : entry.1 = name
    · simp [substituteAssignment, lookup, here]
    · have other : (entry.1 == name) = false := by simpa using here
      simpa [substituteAssignment, lookup, List.find?_cons, other] using ih

section

variable {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat} {site : RulePatternSite}
  {θ : String → Pattern}

theorem capture?_substituteAt (fits : ∀ name, (θ name).isWellScopedAt ambient = true) {path : List Nat}
    {depth : Nat} {initial final : ScopedRuleMatching.Assignment} {name : String} {target : Pattern}
    (captured : capture? rule spec ambient depth site path initial name target = some final) :
    capture? rule spec ambient depth site path (substituteAssignment θ initial) name (substituteAt θ depth target) =
      some (substituteAssignment θ final) := by
  simp only [capture?, Option.bind_eq_bind, Option.bind_eq_some_iff] at captured ⊢
  obtain ⟨dependencies, declared, arguments, occurrence, value, found, assigned⟩ := captured
  refine ⟨dependencies, declared, arguments, occurrence, _, recoverValue?_substituteAt fits found, ?_⟩
  unfold assign at assigned ⊢
  rw [lookup_substituteAssignment]
  cases stored : lookup initial name with
  | none =>
    simp only [stored, Option.some.injEq] at assigned
    subst assigned
    rfl
  | some prior =>
    simp only [stored] at assigned
    split at assigned
    · rename_i same
      cases Option.some.inj assigned
      simp [eq_of_beq same]
    · cases assigned

mutual
/-- **Terms for free names, before or after a match** of a whole pattern: the captured values change in the same way,
and every choice of members stays. The converse fails, since two names can get the same term. -/
theorem matches_substituteAt (fits : ∀ name, (θ name).isWellScopedAt ambient = true) {path : List Nat}
    {depth : Nat} {initial final : ScopedRuleMatching.Assignment} {pattern target : Pattern}
    (matched : Matches rule spec ambient site path depth initial pattern target final) :
    Matches rule spec ambient site path depth (substituteAssignment θ initial) pattern (substituteAt θ depth target)
      (substituteAssignment θ final) := by
  cases matched with
  | capture captured => exact .capture (capture?_substituteAt fits captured)
  | bound => rw [substituteAt]; exact .bound
  | constructor arguments => rw [substituteAt]; exact .constructor (arguments_substituteAt fits arguments)
  | binder body => rw [substituteAt]; exact .binder (matches_substituteAt fits body)
  | binders body => rw [substituteAt]; exact .binders (matches_substituteAt fits body)
  | substitution body replacement =>
    rw [substituteAt]
    exact .substitution (matches_substituteAt fits body) (matches_substituteAt fits replacement)
  | bag notVector bag => rw [substituteAt]; exact .bag notVector (bag_substituteAt fits bag)
  | vector arguments => rw [substituteAt]; exact .vector (arguments_substituteAt fits arguments)
  | vectorRest arguments captured =>
    have front := arguments_substituteAt fits arguments
    have rest := capture?_substituteAt fits captured
    rw [substituteAt] at rest ⊢
    rw [List.map_take] at front
    rw [List.map_drop] at rest
    exact .vectorRest front rest
termination_by sizeOf pattern

theorem arguments_substituteAt (fits : ∀ name, (θ name).isWellScopedAt ambient = true) {path : List Nat}
    {depth index : Nat} {initial final : ScopedRuleMatching.Assignment} {patterns targets : List Pattern}
    (matched : Arguments rule spec ambient site path depth initial index patterns targets final) :
    Arguments rule spec ambient site path depth (substituteAssignment θ initial) index patterns
      (targets.map (substituteAt θ depth)) (substituteAssignment θ final) := by
  cases matched with
  | nil => exact .nil
  | cons head tail => exact .cons (matches_substituteAt fits head) (arguments_substituteAt fits tail)
termination_by sizeOf patterns

theorem bag_substituteAt (fits : ∀ name, (θ name).isWellScopedAt ambient = true) {path : List Nat}
    {depth index : Nat} {initial final : ScopedRuleMatching.Assignment} {patterns targets : List Pattern}
    {rest : Option String} {kind : CollType}
    (matched : Bag rule spec ambient site path depth initial index patterns rest kind targets final) :
    Bag rule spec ambient site path depth (substituteAssignment θ initial) index patterns rest kind
      (targets.map (substituteAt θ depth)) (substituteAssignment θ final) := by
  cases matched with
  | nil => exact .nil
  | rest captured =>
    have changed := capture?_substituteAt fits captured
    rw [substituteAt] at changed
    exact .rest changed
  | cons selected within head tail =>
    rename_i pattern patterns middle
    refine .cons (middle := substituteAssignment θ middle) selected (by simpa using within) ?_ ?_
    · simpa only [List.getElem_map] using matches_substituteAt fits head
    · simpa only [List.eraseIdx_map] using bag_substituteAt fits tail
termination_by sizeOf patterns
end

end

/-! ## Examples -/

namespace Controls

abbrev name : TypeExpr := .base "Name"
abbrev a : Pattern := .apply "a" []
abbrev c : Pattern := .apply "c" []
abbrev use (n : Pattern) : Pattern := .apply "use" [n]
abbrev bag (items : List Pattern) : Pattern := .collection .hashBag items none

/-- Below one binder: a rest that depends on it keeps both members, and a closed rest refuses the one that uses it. -/
theorem one_binder :
    recoverValue? [name] 0 1 [.bvar 0] (bag [use (.bvar 0), a]) = some ⟨[name], 0, bag [use (.bvar 0), a]⟩ ∧
      recoverValue? [] 0 1 [] (bag [use (.bvar 0), a]) = none ∧
      recoverValue? [] 0 1 [] (bag [a]) = some ⟨[], 0, bag [a]⟩ := by
  decide +kernel

/-- Below `k` and `l`, a rest that depends on `k` alone keeps `use(k)` and refuses `use(l)`. -/
theorem one_of_two_binders :
    recoverValue? [name] 0 2 [.bvar 1] (bag [use (.bvar 1), a]) = some ⟨[name], 0, bag [use (.bvar 0), a]⟩ ∧
      recoverValue? [name] 0 2 [.bvar 1] (bag [use (.bvar 0), a]) = none := by
  decide +kernel

/-- With the binders in the other order, one bag written in two ways gives two values. A comparison of the values as
they are would refuse a rest that is used twice. Their canonical forms agree by `recoverValue?_canonValue`. -/
theorem turned_binders :
    recoverValue? [name, name] 0 2 [.bvar 1, .bvar 0] (bag [.bvar 0, .bvar 1]) =
        some ⟨[name, name], 0, bag [.bvar 1, .bvar 0]⟩ ∧
      recoverValue? [name, name] 0 2 [.bvar 1, .bvar 0] (bag [.bvar 1, .bvar 0]) =
        some ⟨[name, name], 0, bag [.bvar 0, .bvar 1]⟩ ∧
      Same (bag [.bvar 0, .bvar 1]) (bag [.bvar 1, .bvar 0]) :=
  ⟨by decide +kernel, by decide +kernel, same_of_bagStep (.permute rfl (.swap _ _ _))⟩

/-- On the right side of a rule the argument can be any term. -/
theorem any_term_on_the_right :
    instantiateValue? ⟨[name], 0, bag [use (.bvar 0), a]⟩ 0 0 [.apply "f" [c]] =
      some (bag [use (.apply "f" [c]), a]) := by
  decide +kernel

/-- The same binder twice: two values have one instance, so the value is not determined, and nothing is captured. -/
theorem same_binder_twice :
    instantiateValue? ⟨[name, name], 0, bag [use (.bvar 0)]⟩ 0 1 [.bvar 0, .bvar 0] =
        some (bag [use (.bvar 0)]) ∧
      instantiateValue? ⟨[name, name], 0, bag [use (.bvar 1)]⟩ 0 1 [.bvar 0, .bvar 0] =
        some (bag [use (.bvar 0)]) ∧
      recoverValue? [name, name] 0 1 [.bvar 0, .bvar 0] (bag [use (.bvar 0)]) = none := by
  decide +kernel

/-- An argument that is no binder has the same fault. -/
theorem argument_not_a_binder :
    instantiateValue? ⟨[name], 0, bag [.bvar 0]⟩ 0 0 [.apply "f" [c]] = some (bag [.apply "f" [c]]) ∧
      instantiateValue? ⟨[name], 0, bag [.apply "f" [c]]⟩ 0 0 [.apply "f" [c]] = some (bag [.apply "f" [c]]) ∧
      recoverValue? [name] 0 0 [.apply "f" [c]] (bag [.apply "f" [c]]) = none := by
  decide +kernel

/-- A free name is no argument either. Reading the places of `x` in `{f(y)}` as places of the argument finds none, and
so the value is constant. If `x` is put for `y` first, there is one. -/
theorem argument_a_free_name :
    let put : String → Pattern := fun other => if other = "y" then .fvar "x" else .fvar other
    closeFVar 0 "x" (.apply "f" [.fvar "y"]) = .apply "f" [.fvar "y"] ∧
      substituteAt put 1 (.apply "f" [.fvar "y"]) = .apply "f" [.fvar "x"] ∧
      closeFVar 0 "x" (substituteAt put 0 (.apply "f" [.fvar "y"])) = .apply "f" [.bvar 0] := by
  simp [closeFVar, substituteAt, liftBVars]

/-- Two rests in one collection are not determined: they can exchange their members. -/
theorem two_rests : Presents .hashBag ([a] ++ [c]) [a, c] ∧ Presents .hashBag ([c] ++ [a]) [a, c] ∧ [a] ≠ [c] :=
  ⟨.refl _ _, List.Perm.swap _ _ _, by decide⟩

/-- The rest of a set can keep a copy of a member that the pattern uses, the rest of a bag cannot. -/
theorem set_keeps_a_copy : Presents .hashSet ([a] ++ [a]) [a] ∧ Presents .hashSet ([a] ++ []) [a] ∧
    ¬ Presents .hashBag ([a] ++ [a]) [a] :=
  ⟨by intro p; simp, by intro p; simp, fun same => by simpa using List.Perm.length_eq same⟩

end Controls

end Mettapedia.OSLF.MeTTaIL.ScopedCollectionRest
