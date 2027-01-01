module

public import Mettapedia.GSLT.Compilation.Correctness.DependencyThinning
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation

/-!
# Which authored guards disappear at elaboration

The original local-guard classifier is authoritative. A successful
binder inference gives support restrictions at every input occurrence.
The scoped matcher then enforces those restrictions on the full
captured target. For a telescope retaining exactly the allowed slots
this is also sufficient. Ordered premises and both orientations of
equations are accounted for in the actual emitted module.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FreshnessLowering

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding
open OrderedQueries (guardFree noPrimitive)
open ReferenceStep (Guard.independent)
open LocalFreshness (retain anchors unavailable)
open BinderArguments
open DependencyThinning (recover_iff_guards)
open TypedOccurrenceReader (Reading Occurrences)
open ScopedEquationExecution (orientedRule)
open TypedSourceContexts (ruleBody equationBody Body)

variable {r : RewriteRule} {decl : RuleBindingSpec} {dir : Orientation}
  {o : MetavariableOccurrence} {p : Premise}
  {depth ambient : Nat} {deps : List TypeExpr} {v : ContextualValue}
  {args : List Pattern} {indices : List Nat} {t : Pattern}
  {labels : Scope} {dropped : List String}

/-- The mask read by a particular occurrence of a variable. -/
def excluded (dir : Orientation) (r : RewriteRule) (name : String) : List String :=
  CoreReduction.excluded (anchors dir r) r.premises name

/-- Every variable spine admitted by the argument check avoids every
excluded lexical address. -/
theorem permitted_slots
    (clear : ∀ t ∈ args, LocalFreshness.independent (unavailable dropped labels) t)
    (spine : variableSpine? depth args = some indices) :
    ∀ i ∈ indices, unavailable dropped labels i = false := by
  obtain ⟨rfl, _, _⟩ := variableSpine?_arguments spine
  intro i member
  have check := clear (.bvar i) (List.mem_map_of_mem member)
  cases eq : unavailable dropped labels i with
  | false => rfl
  | true => simp [LocalFreshness.independent, LocalFreshness.mask, ContextSubstitution.substitute, eq] at check

/-- At the input selected by the real binding inference, no excluded
slot can occur in the term matched by that occurrence. -/
theorem inferred_guard {written} {uses : Occurrences r}
    (ok : infer written dir uses = .ok decl) (source : p ∈ r.premises)
    (absorbed : retain dir r p = false) (member : o ∈ decl.occurrences)
    (input : receives dir decl o) (nonempty : excluded dir r o.name ≠ [])
    (hit : recoverValue? deps ambient depth o.arguments t = some v) :
    ∃ labels, labelsAt r o = some labels ∧
      ∀ i, i < depth → unavailable (excluded dir r o.name) labels i = true →
        ReferenceStep.Guard.independent t (.bvar i) := by
  have sound := ((guarded_declaration ok source absorbed).2 o member).1
  obtain ⟨names, address, stable⟩ := sound.2 input nonempty
  have checked : ∀ t ∈ o.arguments,
      LocalFreshness.independent (unavailable (excluded dir r o.name) names) t :=
    fun t h => (LocalFreshness.independent_iff _ _).mpr (stable t h)
  obtain ⟨_, _, ⟨ix, spine, size⟩, _⟩ := recoverValue?_instance hit
  have missing := permitted_slots checked spine
  refine ⟨names, address, fun i hi forbidden =>
    ((recover_iff_guards spine size).mp ⟨v, hit⟩).2 i hi ?_⟩
  intro inside
  exact Bool.noConfusion (forbidden.symm.trans (missing i inside))

/-- The selected indices are local, ordered in the place's own
telescope order, with exactly the forbidden names filtered out. -/
def kept (labels : Scope) (dropped : List String) : List Nat :=
  (List.range labels.length).filter fun i => !unavailable dropped labels i

theorem mem_kept {i : Nat} :
    i ∈ kept labels dropped ↔ i < labels.length ∧ unavailable dropped labels i = false := by
  simp [kept]

theorem kept_size (home : Place) (dropped : List String) :
    (kept home.labels dropped).length = (home.binding dropped).sorts.length := by
  have eq : ((home.labels.zip home.sorts).filter
      (fun p => p.1.all (fun n => !dropped.contains n))).map Prod.fst =
      home.labels.filter (fun n => n.all (fun x => !dropped.contains x)) := by
    have h : (home.labels.zip home.sorts).map Prod.fst = home.labels := by
      simp [List.map_fst_zip, home.size]
    conv => rhs; arg 2; rw [← h]
    rw [List.filter_map]
    rfl
  have via : ((List.range home.labels.length).map fun i => home.labels[i]?.join) =
      home.labels := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [hj]
  have aux : home.labels.filter (fun n => n.all (fun x => !dropped.contains x)) =
      (kept home.labels dropped).map fun i => home.labels[i]?.join := by
    conv => lhs; arg 2; rw [← via]
    rw [List.filter_map]
    apply congrArg (List.map _)
    apply List.filter_congr
    intro i _
    simp only [Function.comp_apply, unavailable]
    cases (home.labels[i]?.join) <;> rfl
  rw [aux] at eq
  have len := congrArg List.length eq
  simpa only [Place.binding, List.length_map] using len.symm

/-- Performed by the receiver using the computed arity. Includes an
arbitrary permutation of the dependency list. -/
theorem exact_restriction (spine : variableSpine? labels.length args = some indices)
    (size : indices.length = deps.length)
    (projection : indices.Perm (kept labels dropped)) :
    (∃ value, recoverValue? deps ambient labels.length args t = some value) ↔
      t.isWellScopedAt (labels.length + ambient) ∧
        ∀ i, i < labels.length → unavailable dropped labels i = true →
          ReferenceStep.Guard.independent t (.bvar i) := by
  rw [recover_iff_guards spine size]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  simp only [projection.mem_iff, mem_kept, hi, true_and, Bool.not_eq_false]

theorem kept_spine (labels : Scope) (dropped : List String) :
    variableSpine? labels.length ((kept labels dropped).map Pattern.bvar) =
      some (kept labels dropped) :=
  bounded_spine (fun _ h => (mem_kept.mp h).1) (List.nodup_range.filter _)

theorem at_home (home : Place) (dropped : List String) (ambient : Nat) (t : Pattern) :
    (∃ value, recoverValue? (home.binding dropped).sorts ambient home.labels.length
      ((kept home.labels dropped).map Pattern.bvar) t = some value) ↔
      t.isWellScopedAt (home.labels.length + ambient) ∧
        ∀ i, i < home.labels.length → unavailable dropped home.labels i = true →
          ReferenceStep.Guard.independent t (.bvar i) :=
  exact_restriction (kept_spine _ _) (kept_size home dropped) (List.Perm.refl _)


/-- The inferred telescope has the full retained width. At an
injective input the checked arguments therefore omit precisely the
forbidden positions. This recovers necessity *and* sufficiency without
assuming the spine equals the lexical projection. -/
theorem inferred_iff {written} {uses : Occurrences r}
    (ok : infer written dir uses = .ok decl) (source : p ∈ r.premises)
    (absorbed : retain dir r p = false) (member : o ∈ decl.occurrences)
    (input : receives dir decl o) (nonempty : excluded dir r o.name ≠ [])
    (home : Place) (atHome : labelsAt r o = some home.labels)
    (width : deps = (home.binding (excluded dir r o.name)).sorts)
    (spine : variableSpine? home.labels.length o.arguments = some indices)
    (arity : indices.length = deps.length) (ambient : Nat) (t : Pattern) :
    (∃ value, recoverValue? deps ambient home.labels.length o.arguments t = some value) ↔
      t.isWellScopedAt (home.labels.length + ambient) ∧
        ∀ i, i < home.labels.length →
          unavailable (excluded dir r o.name) home.labels i = true →
          ReferenceStep.Guard.independent t (.bvar i) := by
  have sound := ((guarded_declaration ok source absorbed).2 o member).1
  obtain ⟨names, address, stable⟩ := sound.2 input nonempty
  have eq := Option.some.inj (address.symm.trans atHome)
  subst names
  have checked : ∀ t ∈ o.arguments,
      LocalFreshness.independent (unavailable (excluded dir r o.name) home.labels) t :=
    fun t h => (LocalFreshness.independent_iff _ _).mpr (stable t h)
  obtain ⟨_, within, unique⟩ := variableSpine?_arguments spine
  have present : indices ⊆ kept home.labels (excluded dir r o.name) :=
    fun i hi => mem_kept.mpr ⟨within i hi, permitted_slots checked spine i hi⟩
  apply exact_restriction spine arity
  exact (List.subperm_of_subset unique present).perm_of_length_le
    (by rw [kept_size, arity, width])

def localOnly (dir : Orientation) (r : RewriteRule) : Bool :=
  r.premises.all fun p => !retain dir r p || guardFree p

def localLanguage (l : LanguageDef.Source) : Bool :=
  l.rewrites.all (localOnly .rewrite) &&
    l.equations.all (fun e => localOnly .equation (orientedRule e .forward))

theorem attach_iff (dir : Orientation) (r : RewriteRule) (spec : Option RuleBindingSpec) :
    (LocalFreshness.attach dir r spec).premises.all guardFree ↔ localOnly dir r := by
  simp only [LocalFreshness.attach, localOnly, List.all_eq_true, List.mem_filter,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h p hp
    cases eq : retain dir r p with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h p ⟨hp,eq⟩)
  · intro h p member
    exact (h p member.1).resolve_left (by simp [member.2])

/-- The actual ordered module elaboration emits no primitive freshness
premises exactly on declarations whose tests all resolve to local slots.
This includes the equation list, not just directed rules. -/
theorem plan_iff {e : ModuleGrammar.Entry} {l : LanguageDef.Source} {R : Reading l}
    (out : AuthoredFormation.Plan e R) :
    noPrimitive out.language ↔ localLanguage e.language := by
  let clean (b : Body) := b.2.1.all guardFree
  have rules := congrArg (fun rows : List Body => rows.all clean) out.projected.1
  have laws := congrArg (fun rows : List Body => rows.all clean) out.projected.2
  rw [List.all_map, List.all_map] at rules laws
  unfold noPrimitive localLanguage
  rw [Bool.and_eq_true, Bool.and_eq_true]
  apply and_congr
  · change (out.language.rewrites.all (clean ∘ ruleBody)) ↔ _
    rw [rules, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun r _ => attach_iff .rewrite r r.bindings
  · change (out.language.equations.all (clean ∘ equationBody)) ↔ _
    rw [laws, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun e _ => attach_iff .equation (orientedRule e .forward) e.bindings

#print axioms inferred_guard
#print axioms exact_restriction
#print axioms at_home
#print axioms inferred_iff
#print axioms plan_iff

end Mettapedia.GSLT.Compilation.Correctness.FreshnessLowering
