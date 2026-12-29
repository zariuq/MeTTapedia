module

public import Mettapedia.GSLT.Compilation.Correctness.NameApartness
public import Mettapedia.GSLT.Compilation.Correctness.ScopedFreshness
public import Mettapedia.OSLF.MeTTaIL.ScopedCollectionRest
public import Mettapedia.OSLF.NativeTypes.Modal.NativeRecoverySubstitution

/-!
# Eliminating local freshness by dependency thinning

The input occurrence supplies an injective list of the surrounding
binders in its own parameter order. Exactly the omitted local binders
are forbidden. Every ambient index remains available. A successful
match computes the unique body in this smaller context. Conversely,
independence of the omitted binders constructs a body, even when the
target has further binders, substitutions or collections.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependencyThinning

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding ContextSubstitution
open CanonicalBags (FreeIn)
open LocalFreshness (independent independent_iff)

/-- The omitted *local* slots. The ambient context starts at depth. -/
def omitted (depth : Nat) (indices : List Nat) (i : Nat) : Bool :=
  decide (i < depth ∧ i ∉ indices)

variable {deps : List TypeExpr} {depth ambient next : Nat}
  {args : List Pattern} {indices : List Nat} {t : Pattern} {v : ContextualValue}

/-- Assign a closed term only at positions absent from the source.
This gives a total well-scoped substitution into the smaller context. -/
def contract (depth width ambient : Nat) (indices : List Nat) : Assignment :=
  fun i => if omitted depth indices i then .lambda none (.bvar 0)
    else recoveryAssignment depth width ambient indices i

theorem contract_scoped (size : indices.length = deps.length) :
    WellScopedAssignment (depth + ambient) (deps.length + ambient)
      (contract depth deps.length ambient indices) := by
  intro i hi
  by_cases localSlot : i < depth
  · by_cases present : i ∈ indices
    · have h := List.idxOf_lt_length_of_mem present
      simp only [contract, omitted, recoveryAssignment, present, localSlot, not_true,
        and_false, decide_false, Bool.false_eq_true, ite_false, ite_true,
        Pattern.isWellScopedAt, decide_eq_true_eq]
      omega
    · simp [contract, omitted, localSlot, present, Pattern.isWellScopedAt]
  · simp only [contract, omitted, recoveryAssignment, localSlot, false_and,
      decide_false, Bool.false_eq_true, ite_false, Pattern.isWellScopedAt, decide_eq_true_eq]
    omega

/-- An independent target really is recovered by the existing scoped
matcher. No arbitrary inhabitant of a dependency sort is needed. -/
theorem recover_independent (spine : variableSpine? depth args = some indices)
    (size : indices.length = deps.length) (scope : t.isWellScopedAt (depth + ambient))
    (fresh : independent (omitted depth indices) t) :
    recoverValue? deps ambient depth args t =
      some ⟨deps, ambient, substitute (contract depth deps.length ambient indices) t⟩ := by
  have eq := (independent_iff _ _).mp fresh
    (contract depth deps.length ambient indices)
    (recoveryAssignment depth deps.length ambient indices)
    (fun i accessible => by simp [contract, accessible])
  have fits := substitute_wellScoped (contract_scoped size) scope
  rw [eq] at fits ⊢
  exact CanonicalBags.recoverValue?_of_inverse_scoped spine size scope fits

/-- The used positions can be read directly under the actual binders. -/
theorem recovered_slots (spine : variableSpine? depth args = some indices)
    (found : recoverValue? deps ambient depth args t = some v) :
    ∀ i, i < depth → FreeIn i t → i ∈ indices := by
  intro i localSlot used
  by_contra absent
  have refused := ScopedCollectionRest.recoverValue?_unselected
    (dependencies := deps) (ambient := ambient) spine localSlot absent used
  rw [found] at refused
  contradiction

theorem slots_independent (covered : ∀ i, i < depth → FreeIn i t → i ∈ indices) :
    independent (omitted depth indices) t := by
  rw [independent, beq_iff_eq]
  apply CanonicalBags.substitute_eq_of_free_fixed
  intro i used
  have accessible : omitted depth indices i = false := by
    simp [omitted]
    exact fun h => covered i h used
  simp [LocalFreshness.mask, accessible]

/-- Exact criterion for scope-checked inverse substitution along a
thinning, including permutation of the retained parameters. -/
theorem recover_iff (spine : variableSpine? depth args = some indices)
    (size : indices.length = deps.length) :
    (∃ value, recoverValue? deps ambient depth args t = some value) ↔
      t.isWellScopedAt (depth + ambient) ∧ independent (omitted depth indices) t := by
  constructor
  · rintro ⟨value, read⟩
    exact ⟨instantiateValue?_scoped _ _ _ _ _ (recoverValue?_forward _ _ _ _ _ _ read),
      slots_independent (recovered_slots spine read)⟩
  · rintro ⟨scope, fresh⟩
    exact ⟨_, recover_independent spine size scope fresh⟩

theorem recover_iff_slots (spine : variableSpine? depth args = some indices)
    (size : indices.length = deps.length) :
    (∃ value, recoverValue? deps ambient depth args t = some value) ↔
      t.isWellScopedAt (depth + ambient) ∧ ∀ i, i < depth → FreeIn i t → i ∈ indices := by
  constructor
  · rintro ⟨v, read⟩
    exact ⟨((recover_iff spine size).mp ⟨_,read⟩).1, recovered_slots spine read⟩
  · rintro ⟨scope, covered⟩
    exact (recover_iff spine size).mpr ⟨scope, slots_independent covered⟩

/-- An occurrence in the local prefix survives every lifted ambient
substitution. In particular a rejected dependence cannot disappear. -/
theorem retained (σ : Assignment) {i : Nat} (used : FreeIn i t) (inside : i < depth) :
    FreeIn i (substitute (lift depth σ) t) := by
  induction used generalizing depth with
  | bvar => simp only [substitute, lift, inside, ite_true]; exact .bvar _
  | apply h _ ih =>
    rw [substitute, substituteList_eq_map]
    exact .apply (List.mem_map_of_mem h) (ih inside)
  | lambda _ ih =>
    rw [substitute, lift_lift]
    exact .lambda (ih (by omega))
  | multiLambda _ ih =>
    rw [substitute, lift_lift]
    exact .multiLambda (ih (by omega))
  | substBody _ ih =>
    rw [substitute, lift_lift]
    exact .substBody (ih (by omega))
  | substReplacement _ ih =>
    rw [substitute]
    exact .substReplacement (ih inside)
  | element h _ ih =>
    rw [substitute, substituteList_eq_map]
    exact .element (List.mem_map_of_mem h) (ih inside)

/-- Both success and failure are stable under arbitrary scoped
substitution of the ambient context. This includes the returned body. -/
theorem recovery_natural (spine : variableSpine? depth args = some indices)
    (size : indices.length = deps.length) (scope : t.isWellScopedAt (depth + ambient))
    {σ : Assignment} (fits : WellScopedAssignment ambient next σ) :
    recoverValue? deps next depth args (substitute (lift depth σ) t) =
      (recoverValue? deps ambient depth args t).map
        (Mettapedia.OSLF.NativeTypes.Modal.NativeContextualSubstitution.value next σ) := by
  cases h : recoverValue? deps ambient depth args t with
  | some value =>
    exact Mettapedia.OSLF.NativeTypes.Modal.NativeRecoverySubstitution.recovery_substitutes h σ fits
  | none =>
    cases after : recoverValue? deps next depth args (substitute (lift depth σ) t) with
    | none => rfl
    | some v =>
      have old : ∃ w, recoverValue? deps ambient depth args t = some w :=
        (recover_iff_slots spine size).mpr ⟨scope, fun i hi used =>
          recovered_slots spine after i hi (retained σ used hi)⟩
      simp [h] at old


open Substitution (liftBVars)
open NameApartness (lower_iff weakening_iff)

/-- One successful recovery discharges the conjunction of all
omitted-binder guards on the unmodified subject. -/
theorem recover_iff_guards (spine : variableSpine? depth args = some indices)
    (size : indices.length = deps.length) :
    (∃ value, recoverValue? deps ambient depth args t = some value) ↔
      t.isWellScopedAt (depth + ambient) ∧
        ∀ i, i < depth → i ∉ indices → ReferenceStep.Guard.independent t (.bvar i) := by
  rw [recover_iff_slots spine size]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi miss
    exact (lower_iff _ _).mpr fun used => miss (h i hi used)
  · intro h i hi used
    by_contra miss
    exact (lower_iff i t).mp (h i hi miss) used

/-- For one omitted variable the result is an actual weakening
preimage. The kept variables can be presented in any order. -/
theorem one_omission {k : Nat} (localSlot : k < depth)
    (projection : ∀ i, i < depth → (i ∈ indices ↔ i ≠ k))
    (spine : variableSpine? depth args = some indices) (size : indices.length = deps.length) :
    (∃ value, recoverValue? deps ambient depth args t = some value) ↔
      t.isWellScopedAt (depth + ambient) ∧ ∃ q, liftBVars k 1 q = t := by
  rw [recover_iff_slots spine size, weakening_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h used
    exact (projection k localSlot).mp (h k localSlot used) rfl
  · intro avoids i hi used
    exact (projection i hi).mpr (fun eq => avoids (eq ▸ used))

/-- The actual matcher at a metavariable occurrence. An earlier capture
is still reconciled, so repeated occurrences cannot change a binding. -/
theorem matchAt_thinned {r : RewriteRule} {decl : RuleBindingSpec} {x : String}
    {site : RulePatternSite} {path : List Nat}
    (declared : dependencies? decl x = some deps)
    (read : arguments? r decl x site path = some args)
    (spine : variableSpine? depth args = some indices) (size : indices.length = deps.length)
    (before : ScopedRuleMatching.Assignment) (ambient : Nat) (t : Pattern) :
    ScopedRuleMatching.matchAt r decl ambient site path depth before (.fvar x) t =
      if t.isWellScopedAt (depth + ambient) && independent (omitted depth indices) t then
        (ScopedRuleMatching.assign before x
          ⟨deps,ambient,substitute (contract depth deps.length ambient indices) t⟩).toList
      else [] := by
  rw [ScopedRuleMatching.matchAt_fvar]
  unfold ScopedRuleMatching.capture?
  simp only [declared, read, Option.bind_eq_bind, Option.bind_some]
  split
  · next valid =>
    obtain ⟨scope, fresh⟩ := Bool.and_eq_true_iff.mp valid
    rw [recover_independent spine size scope fresh]
    rfl
  · next invalid =>
    have none : recoverValue? deps ambient depth args t = none := by
      cases h : recoverValue? deps ambient depth args t with
      | none => rfl
      | some v => exact (invalid (Bool.and_eq_true_iff.mpr ((recover_iff spine size).mp ⟨v,h⟩))).elim
    rw [none]
    rfl

#print axioms lower_iff
#print axioms recover_iff_guards
#print axioms one_omission
#print axioms matchAt_thinned
#print axioms recover_independent
#print axioms recover_iff
#print axioms recover_iff_slots
#print axioms recovery_natural

end Mettapedia.GSLT.Compilation.Correctness.DependencyThinning
