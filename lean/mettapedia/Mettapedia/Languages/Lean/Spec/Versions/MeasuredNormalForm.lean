module

public import Mettapedia.Algorithms.WellFoundedServices.MeasuredLoop
public import Mettapedia.Logic.Relation.Normalization

/-!
# Reduction of a measured selector

A complete selection procedure and a rank decreasing on its chosen
edges suffice to compute a certified normal form by structural recursion.
The bound concerns only the chosen steps. If the relation is confluent,
the result agrees with normalization by accessibility, even when that
second procedure has no judgmental computation rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.RecursorTransport.Normalization

open Mettapedia.Logic.Relation Mettapedia.Algorithms.WellFoundedServices
open _root_.Relation

universe u

variable {α : Type u} {r : α → α → Prop}

def Decreases (choose : CompleteStepSelector r) (μ : α → Nat) : Prop :=
  ∀ x y, choose.step x = some y → μ y.val < μ x

variable (choose : CompleteStepSelector r) (μ : α → Nat) (drops : Decreases choose μ)

def body (x : α) (next : ∀ y, μ y < μ x → NormalizationResult r y) :
    NormalizationResult r x :=
  match found : choose.step x with
  | none => ⟨x,.refl,(choose.none_iff_normal x).mp found⟩
  | some y =>
    let out := next y.val (drops x y found)
    ⟨out.normalForm,.head y.property out.reduces,out.irreducible⟩

def compute : ∀ x, NormalizationResult r x :=
  recMeasure μ (C := NormalizationResult r) (body choose μ drops)

/-- A single step, justified at its actual selected edge. -/
theorem step {x : α} {y : {a // r x a}} (chosen : choose.step x = some y) :
    (compute choose μ drops x).normalForm = (compute choose μ drops y.val).normalForm := by
  unfold compute
  rw [recMeasure_eq]
  simp only [body]
  split
  · rename_i h
    rw [chosen] at h
    contradiction
  · rename_i z h
    cases Option.some.inj (h.symm.trans chosen)
    rfl

theorem stop {x : α} (normal : IsNormal r x) :
    (compute choose μ drops x).normalForm = x := by
  unfold compute
  rw [recMeasure_eq]
  simp only [body]
  split
  · rfl
  · rename_i h
    rw [(choose.none_iff_normal x).mpr normal] at h
    contradiction

theorem agree (confluent : Confluent r) (another : CompleteStepSelector r) (x : α)
    (accessible : Acc (fun y z => r z y) x) :
    (another.normalize x accessible).normalForm = (compute choose μ drops x).normalForm :=
  (another.normalize x accessible).eq_of_eqvGen confluent (compute choose μ drops x)
    (.refl x)

/-- A choice cycle precludes any such rank. -/
theorem no_fixed_point {x : α} (edge : r x x) (chosen : choose.step x = some ⟨x,edge⟩)
    (rank : Decreases choose μ) : False :=
  Nat.lt_irrefl _ (rank x _ chosen)

end Mettapedia.Languages.Lean.Spec.Revision.RecursorTransport.Normalization
