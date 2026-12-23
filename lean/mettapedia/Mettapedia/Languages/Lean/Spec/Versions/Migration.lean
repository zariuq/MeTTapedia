module

public import Mettapedia.Languages.Lean.Spec.Versions.Accessibility
public import Mettapedia.Languages.Lean.Spec.Versions.Quotient
public import Mettapedia.Algorithms.WellFoundedServices.DependencyAnalysis

/-!
# Reusing a dependency fold across a change of recursion principles

A source declaration can change code and still preserve its observable
output. Away from the changed items, require the same ordered list
of inputs, and a commuting square for combining their values. The
result can be reused outside the reverse reach of the changed items,
even if the dependency graph, value representation, rebuild order and
recursor all change.

The two recursors model which recursion principle is used, not a
claim that a declaration elaborates under another toolchain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Mettapedia.Algorithms.WellFoundedServices

universe u v w

/-- Two implementations of the same propositional unfolding law. -/
noncomputable def recursion (p : Revision) {α : Sort u} (r : α → α → Prop) :
    InertRecursor.{u,v} r :=
  match p with
  | .v436 => InertRecursor.ofAcc r
  | .v438 => Accessibility.byGraph r

namespace Migration

variable {α : Type u} [DecidableEq α] {β : Type v} {γ : Type w}

def inputs (c : Catalogue α) (a : α) : List α := if a ∈ c.items then c.deps a else []

theorem mem_inputs {c : Catalogue α} {x y : α} : y ∈ inputs c x ↔ c.Uses x y := by
  by_cases h : x ∈ c.items <;> simp [inputs,h,Catalogue.Uses]

noncomputable def build (p : Revision) {c : Catalogue α} (A : c.Acyclic)
    (F : α → List β → β) (x : α) : β :=
  c.depFoldAcc A (p.recursion _) F x

/-- The measured implementation computes the result of either
recursion principle, even if it is opaque to reduction. -/
theorem executable (p : Revision) {c : Catalogue α} (A : c.Acyclic)
    (F : α → List β → β) (x : α) :
    build p A F x = c.depFold A F x :=
  c.depFoldAcc_eq A _ F x

theorem unfold (p : Revision) {c : Catalogue α} (A : c.Acyclic)
    (F : α → List β → β) (x : α) :
    build p A F x = F x ((inputs c x).map (build p A F)) := by
  have whole := funext (executable p A F)
  rw [whole,c.depFold_eq]
  by_cases h : x ∈ c.items <;> simp [inputs,h]

/-- Relation on the old and new results may vary by declaration.
The same input can occur more than once. -/
structure Preserves (c d : Catalogue α) (F : α → List β → β) (G : α → List γ → γ)
    (R : α → β → γ → Prop) (changed : List α) : Prop where
  reads : ∀ x, x ∉ changed → inputs c x = inputs d x
  step : ∀ x, x ∉ changed → ∀ f g, (∀ y ∈ inputs c x, R y (f y) (g y)) →
    R x (F x ((inputs c x).map f)) (G x ((inputs c x).map g))

variable {c d : Catalogue α} {F : α → List β → β} {G : α → List γ → γ}
  {R : α → β → γ → Prop} {changed : List α} {x : α}

/-- Equality of inputs outside the edit set makes the two reverse
affected sets extensionally equal. Dependency changes inside the edit
set need not be inspected. -/
theorem affected_subset
    (same : ∀ x, x ∉ changed → inputs c x = inputs d x) :
    c.affected changed ⊆ d.affected changed := by
  intro a hit
  obtain ⟨b,inEdit,reach⟩ := (c.mem_affected changed a).mp hit
  clear hit
  induction reach using Relation.ReflTransGen.head_induction_on with
  | refl => exact (d.mem_affected changed b).mpr ⟨b,inEdit,.refl⟩
  | @head a child edge _ ih =>
    by_cases edit : a ∈ changed
    · exact (d.mem_affected changed a).mpr ⟨a,edit,.refl⟩
    · have also : d.Uses a child := mem_inputs.mp (same a edit ▸ mem_inputs.mpr edge)
      obtain ⟨target,member,tail⟩ := (d.mem_affected changed child).mp ih
      exact (d.mem_affected changed a).mpr ⟨target,member,.head also tail⟩

theorem Preserves.affected_iff (h : Preserves c d F G R changed) :
    x ∈ c.affected changed ↔ x ∈ d.affected changed :=
  ⟨fun m => affected_subset h.reads m,fun m =>
    affected_subset (fun x hx => (h.reads x hx).symm) m⟩

theorem Preserves.reuse (h : Preserves c d F G R changed) (A : c.Acyclic) (B : d.Acyclic)
    (clean : x ∉ c.affected changed) :
    R x (build .v436 A F x) (build .v438 B G x) := by
  revert clean
  apply A.accCode x (fun a =>
    a ∉ c.affected changed → R a (build .v436 A F a) (build .v438 B G a))
  intro a ih clean
  have stable : a ∉ changed := fun edit =>
    clean ((c.mem_affected changed a).mpr ⟨a,edit,.refl⟩)
  rw [unfold .v436,unfold .v438,← h.reads a stable]
  apply h.step a stable
  intro y reads
  have uses := mem_inputs.mp reads
  apply ih y uses
  intro stale
  obtain ⟨z,member,tail⟩ := (c.mem_affected changed y).mp stale
  exact clean ((c.mem_affected changed a).mpr ⟨z,member,.head uses tail⟩)

theorem projection (φ : β → γ)
    (same : ∀ x, x ∉ changed → inputs c x = inputs d x)
    (commute : ∀ x, x ∉ changed → ∀ vs, φ (F x vs) = G x (vs.map φ)) :
    Preserves c d F G (fun _ left right => φ left = right) changed where
  reads := same
  step a ok f g pointwise := by
    rw [commute _ ok,List.map_map]
    exact congrArg (G a) (List.map_congr_left pointwise)

end Migration

end Mettapedia.Languages.Lean.Spec.Revision
