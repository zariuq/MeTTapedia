module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Nodup
public import Mettapedia.Languages.MeTTa.HE.Spec.Match.Merge

/-! A matching key keeps the full assignment list and the first occurrence
of each directed equality edge. Repeated copies cannot change the actual
values read by reconciliation, or the constraint orders it may choose.
This is a key for matching queries, not an exact result record. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawBindingKey

open Spec.Match.Merge (Constraint constraints hasLoop_eq_of_relation_membership_iff)

def key (record : Bindings) : Bindings := { record with equalities := record.equalities.eraseDups }

theorem eraseDups_snoc {A : Type*} [BEq A] [LawfulBEq A] (xs : List A) (x : A) :
    (xs ++ [x]).eraseDups = if x ∈ xs then xs.eraseDups else xs.eraseDups ++ [x] := by
  rw [List.eraseDups_append]
  by_cases stored : x ∈ xs <;> simp [List.removeAll, stored, List.eraseDups_cons]

private theorem eraseDups_fixed {A : Type*} [BEq A] [LawfulBEq A] (xs : List A) : xs.eraseDups.eraseDups = xs.eraseDups := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [eraseDups_snoc]
    split
    · exact ih
    · rename_i fresh
      rw [eraseDups_snoc, ite_eq_right (fun listed => fresh (List.mem_eraseDups.mp listed)), ih]

theorem eraseDups_nodup {A : Type*} [BEq A] [LawfulBEq A] (xs : List A) : xs.eraseDups.Nodup := by
  induction xs using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton xs x ih =>
    rw [eraseDups_snoc]
    split
    · exact ih
    · rename_i fresh
      apply ih.append (by simp)
      rw [List.disjoint_iff_ne]
      intro left kept right last same
      obtain rfl := List.mem_singleton.mp last
      exact fresh (same ▸ List.mem_eraseDups.mp kept)

@[simp] theorem key_key (record : Bindings) : key (key record) = key record := by
  cases record with
  | mk assignments equalities =>
    change Bindings.mk assignments equalities.eraseDups.eraseDups = Bindings.mk assignments equalities.eraseDups
    rw [eraseDups_fixed]

@[simp] theorem key_assignments (record : Bindings) : (key record).assignments = record.assignments := rfl

@[simp] theorem mem_key_edges (record : Bindings) (edge : String × String) :
    edge ∈ (key record).equalities ↔ edge ∈ record.equalities := List.mem_eraseDups

theorem key_addEquality (record : Bindings) (left right : String) :
    key (record.addEquality left right) =
      if (left, right) ∈ record.equalities then key record else (key record).addEquality left right := by
  have same : (record.equalities ++ [(left, right)]).eraseDups =
      if (left, right) ∈ record.equalities then record.equalities.eraseDups else record.equalities.eraseDups ++ [(left, right)] :=
    eraseDups_snoc _ _
  by_cases stored : (left, right) ∈ record.equalities
  · simp only [stored, ite_true] at same ⊢
    exact congrArg (Bindings.mk record.assignments) same
  · simp only [stored, ite_false] at same ⊢
    exact congrArg (Bindings.mk record.assignments) same

theorem key_addEquality_key (record : Bindings) (left right : String) :
    key ((key record).addEquality left right) = key (record.addEquality left right) := by
  simp only [key_addEquality, mem_key_edges, key_key]

theorem key_assign_key (record : Bindings) (name : String) (atom : OSLFCore.Atom) :
    key ((key record).assign name atom) = key (record.assign name atom) := by
  simp only [key, Bindings.assign, Bindings.isBound, Bindings.lookup, eraseDups_fixed]
  rfl

private def see (prior : List String) (edge : String × String) : List String :=
  let grown := if prior.contains edge.1 then prior else prior ++ [edge.1]
  if grown.contains edge.2 then grown else grown ++ [edge.2]

private theorem order_step (record : Bindings) (left right : String) :
    (record.addEquality left right).eqVarsInOrder = see record.eqVarsInOrder (left, right) := by
  simp only [Bindings.eqVarsInOrder, Bindings.addEquality, List.foldl_append, List.foldl_cons, List.foldl_nil, see]
  rfl

private theorem see_length (prior : List String) (edge : String × String) :
    (see prior edge).length ≤ prior.length + 2 := by
  unfold see
  dsimp only
  split <;> split <;> (try simp only [List.length_append, List.length_singleton]) <;> omega

theorem order_length (record : Bindings) : record.eqVarsInOrder.length ≤ 2 * record.equalities.length := by
  obtain ⟨assignments, edges⟩ := record
  induction edges using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton edges edge ih =>
    obtain ⟨left, right⟩ := edge
    let base : Bindings := ⟨assignments, edges⟩
    change (base.addEquality left right).eqVarsInOrder.length ≤ 2 * (edges ++ [(left, right)]).length
    rw [order_step]
    have grows := see_length base.eqVarsInOrder (left, right)
    change base.eqVarsInOrder.length ≤ 2 * edges.length at ih
    simp only [List.length_append, List.length_singleton]
    omega

theorem values_length (record : Bindings) (root : String) : (record.classValues root).length ≤ 2 * record.equalities.length + 1 := by
  have bound : (record.eqClassOrdered root).length ≤ 2 * record.equalities.length + 1 := by
    unfold Bindings.eqClassOrdered
    cases exactOrder : (record.eqVarsInOrder.filter (fun name => (record.eqClass root).contains name)) with
    | nil => simp
    | cons head tail =>
      have filtered := List.length_filter_le (l := record.eqVarsInOrder) (fun name => (record.eqClass root).contains name)
      rw [exactOrder] at filtered
      have small := order_length record
      change (head :: tail).length ≤ 2 * record.equalities.length + 1
      omega
  exact (List.length_filterMap_le _ _).trans bound

@[simp] theorem key_order (record : Bindings) : (key record).eqVarsInOrder = record.eqVarsInOrder := by
  obtain ⟨assignments, edges⟩ := record
  induction edges using List.reverseRecOn with
  | nil => rfl
  | append_singleton edges edge ih =>
    obtain ⟨left, right⟩ := edge
    let base : Bindings := ⟨assignments, edges⟩
    change (key (base.addEquality left right)).eqVarsInOrder = (base.addEquality left right).eqVarsInOrder
    by_cases stored : (left, right) ∈ base.equalities
    · rw [key_addEquality, ite_eq_left stored, EqualityClosure.eqVarsInOrder_addEquality_of_mem stored]
      exact ih
    · rw [key_addEquality, ite_eq_right stored, order_step, order_step]
      exact congrArg (fun names => see names (left, right)) ih

@[simp] theorem key_class (record : Bindings) (root : String) :
    (key record).eqClassOrdered root = record.eqClassOrdered root := by
  have same : record.eqVarsInOrder.filter (fun name => ((key record).eqClass root).contains name) =
      record.eqVarsInOrder.filter (fun name => (record.eqClass root).contains name) := by
    apply List.filter_congr
    intro name _
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact EqualityClosure.eqClass_membership_iff_of_equalities_membership_iff (mem_key_edges record) root name
  simp only [Bindings.eqClassOrdered, key_order, same]

@[simp] theorem key_values (record : Bindings) (root : String) :
    (key record).classValues root = record.classValues root := by
  have read : (key record).lookup = record.lookup := rfl
  simp only [Bindings.classValues, key_class, read]

@[simp] theorem key_loop (record : Bindings) : (key record).hasLoop = record.hasLoop :=
  hasLoop_eq_of_relation_membership_iff (fun _ => Iff.rfl) (mem_key_edges record)

private theorem edge_constraint_mem (record : Bindings) (left right : String) :
    Constraint.equality left right ∈ constraints record ↔ (left, right) ∈ record.equalities := by
  simp only [constraints, List.mem_eraseDups, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨⟨_, _⟩, _, equation⟩ | ⟨⟨_, _⟩, member, equation⟩)
    · cases equation
    · cases equation
      exact member
  · intro member
    exact Or.inr ⟨(left, right), member, rfl⟩

private theorem constraints_step (record : Bindings) (left right : String) :
    constraints (record.addEquality left right) =
      if (left, right) ∈ record.equalities then constraints record else constraints record ++ [Constraint.equality left right] := by
  simp only [constraints, Bindings.addEquality, List.map_append, List.map_singleton]
  rw [← List.append_assoc, eraseDups_snoc]
  have occurs : Constraint.equality left right ∈
      record.assignments.map (fun relation => Constraint.value relation.1 relation.2) ++
        record.equalities.map (fun relation => Constraint.equality relation.1 relation.2) ↔
      (left, right) ∈ record.equalities := by
    simpa only [constraints, List.mem_eraseDups] using edge_constraint_mem record left right
  simp only [occurs]

@[simp] theorem key_constraints (record : Bindings) : constraints (key record) = constraints record := by
  obtain ⟨assignments, edges⟩ := record
  induction edges using List.reverseRecOn with
  | nil => rfl
  | append_singleton edges edge ih =>
    obtain ⟨left, right⟩ := edge
    let base : Bindings := ⟨assignments, edges⟩
    change constraints (key (base.addEquality left right)) = constraints (base.addEquality left right)
    by_cases stored : (left, right) ∈ base.equalities
    · rw [key_addEquality, ite_eq_left stored, constraints_step, ite_eq_left stored]
      exact ih
    · have missing : (left, right) ∉ (key base).equalities := fun seen => stored ((mem_key_edges _ _).mp seen)
      rw [key_addEquality, ite_eq_right stored, constraints_step, constraints_step, ite_eq_right missing, ite_eq_right stored]
      exact congrArg (· ++ [Constraint.equality left right]) ih

end Mettapedia.Languages.MeTTa.HE.RawBindingKey
