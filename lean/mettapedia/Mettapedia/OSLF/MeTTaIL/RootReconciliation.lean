module

public import Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching

/-!
# Root premises preserve the contextual assignment

A root premise can read an earlier capture when its projection exists.
The absence of a projection does not make the name available for a new
parameter. This holds even after any number of intervening assignments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching

open Syntax RuleBinding Match

variable {spec : RuleBindingSpec} {d : Nat} {before after : Assignment}
  {x : String} {v : ContextualValue} {p : Pattern} {results : Bindings}

private theorem retains {item : String × Pattern}
    (seen : lookup before x = some v)
    (ok : reconcileRootResult? spec d before item = some after) :
    lookup after x = some v := by
  obtain ⟨y, q⟩ := item
  cases prev : lookup before y with
  | some old =>
    cases h : instantiateValue? old d 0 [] with
    | none => simp [reconcileRootResult?, prev, h] at ok
    | some w =>
      by_cases hw : w = q
      · simp [reconcileRootResult?, prev, h, hw] at ok
        exact ok ▸ seen
      · simp [reconcileRootResult?, prev, h, hw] at ok
  | none =>
    have diff : y ≠ x := fun eq => by rw [eq,seen] at prev; contradiction
    cases deps : dependencies? spec y with
    | none => simp [reconcileRootResult?, prev, deps] at ok
    | some a =>
      cases got : recoverValue? a d 0 [] q with
      | none => simp [reconcileRootResult?, prev, deps, got] at ok
      | some value =>
        simp [reconcileRootResult?, prev, deps, got, assign] at ok
        subst after
        simpa [lookup, diff] using seen

/-- All the results bearing an already captured name must read back
the original contextual value at the root. -/
theorem extendRoot?_agreement (seen : lookup before x = some v)
    (ok : extendRoot? spec d before results = some after) :
    lookup after x = some v ∧
      ∀ p, (x,p) ∈ results → instantiateValue? v d 0 [] = some p := by
  unfold extendRoot? at ok
  induction results generalizing before with
  | nil =>
    simp at ok
    exact ⟨ok ▸ seen, by simp⟩
  | cons item rest ih =>
    rw [List.foldlM_cons] at ok
    cases step : reconcileRootResult? spec d before item with
    | none => simp [step] at ok
    | some mid =>
      simp only [step, Option.bind_eq_bind, Option.bind_some] at ok
      obtain ⟨retained, prior⟩ := ih (retains seen step) ok
      refine ⟨retained, fun p m => ?_⟩
      rcases List.mem_cons.mp m with h | h
      · subst item
        cases given : instantiateValue? v d 0 [] with
        | none => simp [reconcileRootResult?,seen,given] at step
        | some a =>
          by_cases eq : a = p
          · rw [eq]
          · simp [reconcileRootResult?,seen,given,eq] at step
      · exact prior p h

theorem extendRoot?_reserved (seen : lookup before x = some v)
    (bound : v.dependencies ≠ [])
    (ok : extendRoot? spec d before results = some after) :
    ∀ p, (x,p) ∉ results := by
  intro p h
  have projection := (extendRoot?_agreement seen ok).2 p h
  simp [instantiateValue?] at projection
  exact bound (List.length_eq_zero_iff.mp projection.2.1.symm)

private def captured : Assignment := [("x",⟨[.base "Term"],0,.bvar 0⟩)]
private def signature : RuleBindingSpec := { dependencies := [("x",[.base "Term"]),("y",[])] }

example : extendRoot? signature 0 captured [("y",.apply "B" [])] =
    some (("y",⟨[],0,.apply "B" []⟩) :: captured) := by decide +kernel

example : extendRoot? signature 0 captured [("y",.apply "B" []), ("x",.apply "B" [])] = none :=
  by decide +kernel

#print axioms extendRoot?_agreement
#print axioms extendRoot?_reserved

/-- A scoped equation matcher already returned each body in its
dependency telescope. The conditions exchange these same bodies with
the matcher, including the ones that mention a local binder. -/
def bodies (captured : Assignment) : Bindings :=
  captured.map fun (name,value) => (name,value.body)

theorem bodies_lookup (captured : Assignment) (x : String) :
    (bodies captured).lookup x = (lookup captured x).map (·.body) := by
  induction captured with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨y, v⟩ := first
    by_cases h : y = x
    · simp [bodies,lookup,Bindings.lookup,h]
    · simpa [bodies,lookup,Bindings.lookup,h,beq_eq_false_iff_ne.mpr h] using ih

/-- Each return must fit the declared telescope and current ambient
context. A repeated name has to denote the previously assigned body. -/
def assignBody? (spec : RuleBindingSpec) (d : Nat) (asgn : Assignment)
    (entry : String × Pattern) : Option Assignment := do
  let ds ← dependencies? spec entry.1
  guard (entry.2.isWellScopedAt (ds.length + d))
  assign asgn entry.1 ⟨ds,d,entry.2⟩

def extendBodies? (spec : RuleBindingSpec) (d : Nat) (captured : Assignment)
    (answers : Bindings) : Option Assignment :=
  answers.foldlM (assignBody? spec d) captured

private theorem assignBody_spec {item : String × Pattern}
    (h : assignBody? spec d before item = some after) :
    (∀ y w, lookup before y = some w → lookup after y = some w) ∧
    ∃ ds, dependencies? spec item.1 = some ds ∧ item.2.isWellScopedAt (ds.length + d) = true ∧
      lookup after item.1 = some ⟨ds,d,item.2⟩ := by
  obtain ⟨ds,declared,checked⟩ := Option.bind_eq_some_iff.mp h
  by_cases ok : item.2.isWellScopedAt (ds.length + d) = true
  · have assigned : assign before item.1 ⟨ds,d,item.2⟩ = some after := by
      simpa [ok] using checked
    unfold assign at assigned
    cases previous : lookup before item.1 with
    | none =>
      simp [previous] at assigned
      subst after
      refine ⟨?_,ds,declared,ok,by simp [lookup]⟩
      intro y w seen
      have diff : item.1 ≠ y := by rintro rfl; rw [previous] at seen; contradiction
      simpa [lookup,diff] using seen
    | some old =>
      simp [previous] at assigned
      obtain ⟨rfl, rfl⟩ := assigned
      exact ⟨fun _ _ seen => seen, ds,declared,ok,previous⟩
  · simp [ok] at checked

/-- The extension preserves everything it inherited. Every returned
body agrees exactly with its final value, even across repeated uses. -/
theorem extendBodies?_agreement (h : extendBodies? spec d before results = some after) :
    (∀ y w, lookup before y = some w → lookup after y = some w) ∧
    ∀ y t, (y,t) ∈ results → ∃ ds, dependencies? spec y = some ds ∧
      t.isWellScopedAt (ds.length + d) = true ∧ lookup after y = some ⟨ds,d,t⟩ := by
  unfold extendBodies? at h
  induction results generalizing before with
  | nil =>
    simp at h
    subst after
    exact ⟨fun _ _ seen => seen,by simp⟩
  | cons item rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨mid,bind,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨kept,seen⟩ := assignBody_spec bind
    obtain ⟨later,more⟩ := ih tail
    refine ⟨fun y w prev => later y w (kept y w prev),?_⟩
    intro y t hit
    rcases List.mem_cons.mp hit with rfl | m
    · obtain ⟨ds,decl,typed,stored⟩ := seen
      exact ⟨ds,decl,typed,later y _ stored⟩
    · exact more y t m

example : extendBodies? signature 0 captured [("x",.bvar 0)] = some captured := by decide +kernel
example : extendBodies? signature 0 captured [("x",.apply "B" [])] = none := by decide +kernel
example : extendBodies? signature 0 [] [("x",.bvar 1)] = none := by decide +kernel

#print axioms bodies_lookup
#print axioms extendBodies?_agreement

end Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching
