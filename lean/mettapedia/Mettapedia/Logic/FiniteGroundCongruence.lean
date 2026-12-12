module

public import Mettapedia.Logic.LP.PropositionalChainer
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Ground congruence on a finite subterm inventory

An application records its ordered children, including the operator when
it is itself a term. Atomic vertices have no application shape. The
declarative congruence is independent of representatives, orientation
preferences and the algorithm used by the engine's normalizer.

For an independent executable reference, compile the equality rules to
the existing finite positive chainer. This is intentionally a small
reference, not the signature-table algorithm an engine needs on large
graphs. The result is a relation on this inventory, not on invented nodes.
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.Logic.FiniteGroundCongruence

open Mettapedia.Logic.LP

variable {V : Type} [DecidableEq V]

abbrev Shape (α : Type) := α → Option (List α)

inductive Entails (shape : Shape V) (equations : Finset (V × V)) : V → V → Prop where
  | given {a b} : (a, b) ∈ equations → Entails shape equations a b
  | refl (a) : Entails shape equations a a
  | symm {a b} : Entails shape equations a b → Entails shape equations b a
  | trans {a b c} : Entails shape equations a b → Entails shape equations b c → Entails shape equations a c
  | application {a b xs ys} : shape a = some xs → shape b = some ys → xs.length = ys.length →
      (∀ p : V × V, p ∈ xs.zip ys → Entails shape equations p.1 p.2) → Entails shape equations a b

def respectsApplications {K : Type} (shape : Shape V) (color : V → K) (a b : V) : Prop :=
  ∀ xs ys, shape a = some xs → shape b = some ys → xs.length = ys.length →
    (∀ p ∈ xs.zip ys, color p.1 = color p.2) → color a = color b

omit [DecidableEq V] in
theorem entails_respects {K : Type} {shape : Shape V} {equations : Finset (V × V)}
    (color : V → K) (seeds : ∀ p ∈ equations, color p.1 = color p.2)
    (constructors : ∀ a b, respectsApplications shape color a b)
    {a b : V} (proof : Entails shape equations a b) : color a = color b := by
  induction proof with
  | given h => exact seeds _ h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | @application a b xs ys left right arity _ ih =>
    exact constructors a b xs ys left right arity ih

def symRule (p : V × V) : PropRule (V × V) := ⟨{p}, (p.2, p.1)⟩

def transRule (t : V × V × V) : PropRule (V × V) :=
  ⟨{(t.1, t.2.1), (t.2.1, t.2.2)}, (t.1, t.2.2)⟩

def applicationRules (shape : Shape V) (p : V × V) : PropProgram (V × V) :=
  match shape p.1, shape p.2 with
  | some xs, some ys =>
      if xs.length = ys.length then {⟨(xs.zip ys).toFinset, p⟩} else ∅
  | _, _ => ∅

variable [Fintype V]

def seeds (equations : Finset (V × V)) : Finset (V × V) :=
  equations ∪ Finset.univ.image fun a : V => (a, a)

def program (shape : Shape V) : PropProgram (V × V) :=
  (Finset.univ.image symRule ∪ Finset.univ.image transRule) ∪
    Finset.univ.biUnion (applicationRules shape)

def decidePairs (shape : Shape V) (equations : Finset (V × V)) : Finset (V × V) :=
  saturate (program shape) (seeds equations)

omit [Fintype V] in
private theorem applicationRules_inv (shape : Shape V) (p : V × V) (r : PropRule (V × V))
    (member : r ∈ applicationRules shape p) :
    ∃ xs ys, shape p.1 = some xs ∧ shape p.2 = some ys ∧ xs.length = ys.length ∧
      r = ⟨(xs.zip ys).toFinset, p⟩ := by
  cases l : shape p.1 <;> cases h : shape p.2 <;> simp [applicationRules, l, h] at member ⊢
  rename_i xs ys
  by_cases same : xs.length = ys.length <;> simp_all

private theorem derivation_entails {shape : Shape V} {equations : Finset (V × V)}
    {p : V × V} (derivation : Derivable (program shape) (seeds equations) p) :
    Entails shape equations p.1 p.2 := by
  induction derivation with
  | fact membership =>
    rcases Finset.mem_union.mp membership with old | reflexive
    · exact .given old
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp reflexive
      exact .refl a
  | @rule r membership _ ih =>
    rcases Finset.mem_union.mp membership with composed | nested
    · rcases Finset.mem_union.mp composed with symmetric | transitive
      · obtain ⟨pair, _, rfl⟩ := Finset.mem_image.mp symmetric
        exact .symm (ih pair (by simp [symRule]))
      · obtain ⟨⟨a, b, c⟩, _, rfl⟩ := Finset.mem_image.mp transitive
        exact .trans (ih (a, b) (by simp [transRule])) (ih (b, c) (by simp [transRule]))
    · obtain ⟨pair, _, app⟩ := Finset.mem_biUnion.mp nested
      obtain ⟨xs, ys, left, right, arity, rfl⟩ := applicationRules_inv shape pair r app
      exact .application left right arity (fun p hp => ih p (List.mem_toFinset.mpr hp))

private theorem entails_in_decision {shape : Shape V} {equations : Finset (V × V)}
    {a b : V} (proof : Entails shape equations a b) : (a, b) ∈ decidePairs shape equations := by
  induction proof with
  | given binding =>
    exact saturate_contains_facts _ _ (Finset.mem_union_left _ binding)
  | refl a =>
    apply saturate_contains_facts
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  | @symm a b _ ih =>
    change (symRule (a, b)).head ∈ _
    apply rule_closed_saturate
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · change { (a, b) } ⊆ decidePairs shape equations
      exact Finset.singleton_subset_iff.mpr ih
  | @trans a b c _ _ left right =>
    change (transRule (a, b, c)).head ∈ _
    apply rule_closed_saturate
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    · intro p item
      simp only [transRule, Finset.mem_insert, Finset.mem_singleton] at item
      rcases item with rfl | rfl
      · exact left
      · exact right
  | @application a b xs ys left right arity _ ih =>
    let rule : PropRule (V × V) := ⟨(xs.zip ys).toFinset, (a, b)⟩
    change rule.head ∈ _
    apply rule_closed_saturate
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_univ _, by simp [applicationRules, left, right, arity, rule]⟩
    · exact fun p hp => ih p (List.mem_toFinset.mp hp)

theorem decidePairs_iff (shape : Shape V) (equations : Finset (V × V)) (a b : V) :
    (a, b) ∈ decidePairs shape equations ↔ Entails shape equations a b := by
  exact ⟨fun h => derivation_entails (saturate_sound _ _ _ h), entails_in_decision⟩

section Controls

/-- Nodes 0 and 1 are atomic heads equated to applications with the same
operator (4) and different arguments. Equating the arguments joins the heads. -/
theorem compound_bridge_between_atomic_heads :
    let shapes : Shape (Fin 7) := fun v =>
      if v = 2 then some [4, 5] else if v = 3 then some [4, 6] else none
    let given : Finset (Fin 7 × Fin 7) := {(0, 2), (1, 3)}
    (0, 1) ∉ decidePairs shapes given ∧ (0, 1) ∈ decidePairs shapes (insert (5, 6) given) := by
  intro shapes given
  rw [decidePairs_iff, decidePairs_iff]
  constructor
  · intro equality
    let color := fun v : Fin 7 => if v = 2 then 0 else if v = 3 then 1 else v.val
    have seeds : ∀ p ∈ given, color p.1 = color p.2 := by decide
    have compatible : ∀ a b, respectsApplications shapes color a b := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [respectsApplications, shapes, color]
      · exact ⟨5, 6, Or.inr ⟨rfl, rfl⟩, by decide⟩
      · exact ⟨6, 5, Or.inr ⟨rfl, rfl⟩, by decide⟩
    have wrong := entails_respects color seeds compatible equality
    nomatch wrong
  · refine .trans (.given (a := 0) (b := 2) (by decide))
      (.trans (b := 3) (.application (xs := [4, 5]) (ys := [4, 6]) rfl rfl rfl ?_)
        (.symm (.given (by decide))))
    intro p member
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl
    · exact .refl _
    · exact .given (by decide)

end Controls
end Mettapedia.Logic.FiniteGroundCongruence
