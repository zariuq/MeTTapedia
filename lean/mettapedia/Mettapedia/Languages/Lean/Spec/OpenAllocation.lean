module

public import Mettapedia.Languages.Lean.Spec.OpenRegistry

/-!
# Assigning stable names to two scopes

Search the existing rows by opened domain, optional value and ordinal.
On a miss add one row. The construction works for arbitrary lists of
declarations, with no premise that one list extends the other.
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms

inductive Extends (r : Registry) : Registry → Prop where
  | here : Extends r r
  | next {s} : Extends r s → ∀ d k, Extends r (s.insert d k)

variable {r s : Registry} {Γ Δ : List LocalDecl} {ρ : Nat → Nat}

theorem Extends.length (more : Extends r s) : r.context.length ≤ s.context.length := by
  induction more with
  | here => exact Nat.le_refl _
  | next _ _ _ ih => exact Nat.le_succ_of_le ih

/-- Count from the newest row for the mathematical expression. An old
name moves by exactly the number of rows appended to the registry. -/
def relocate (r s : Registry) (ρ : Nat → Nat) (i : Nat) :=
  ρ i + (s.context.length - r.context.length)

theorem Extends.earlier (more : Extends r s) (w : Assigned r Γ ρ) :
    Assigned s Γ (relocate r s ρ) := by
  induction more with
  | here =>
    rw [show relocate r r ρ = ρ by funext i; simp [relocate]]
    exact w
  | @next s prev d k ih =>
    have eq : relocate r (s.insert d k) ρ = shifted (relocate r s ρ) := by
      funext i
      have := prev.length
      simp only [relocate, Registry.insert, List.length_cons, shifted]
      omega
    rw [eq]
    exact ih.grow _ _

/-- Equivalently, numbering from the oldest end preserves the numerical
name itself. -/
theorem Extends.same_number (more : Extends r s) (i : Nat) (inside : i < r.context.length) :
    s.context.length - 1 - relocate r s id i = r.context.length - 1 - i := by
  have := more.length
  simp only [relocate, id]
  omega

def Registry.find (r : Registry) (m : Meaning) (ordinal : Nat) :=
  (List.range r.context.length).find? fun i =>
    decide (opened id r.context i = some m ∧ r.ordinal i = ordinal)

def enter (s : Registry) (Γ : List LocalDecl) (ρ : Nat → Nat) (d : LocalDecl) :
    Registry × (Nat → Nat) :=
  match s.find (meaning ρ d) (ordinal ρ Γ d) with
  | some i => (s, cons i ρ)
  | none => (s.insert (move ρ d) (ordinal ρ Γ d), up ρ)

theorem enter_spec (more : Extends r s) (w : Assigned s Γ ρ) (d : LocalDecl) :
    Extends r (enter s Γ ρ d).1 ∧ Assigned (enter s Γ ρ d).1 (d :: Γ) (enter s Γ ρ d).2 := by
  unfold enter
  split
  · next i found =>
    unfold Registry.find at found
    have check := List.find?_some found
    obtain ⟨hit, rank⟩ := of_decide_eq_true check
    exact ⟨more, w.use d i hit rank⟩
  · exact ⟨more.next _ _, w.allocate d⟩

def assign (r : Registry) : List LocalDecl → Registry × (Nat → Nat)
  | [] => (r, fun i => r.context.length + i)
  | d :: Γ =>
    let previous := assign r Γ
    enter previous.1 Γ previous.2 d

theorem assignment_spec (r : Registry) (Γ : List LocalDecl) :
    Extends r (assign r Γ).1 ∧ Assigned (assign r Γ).1 Γ (assign r Γ).2 := by
  induction Γ with
  | nil =>
    refine ⟨.here, ⟨?_, ?_, ?_⟩⟩
    · intro i
      change opened id r.context (r.context.length + i) = _
      simp [opened]
    · intro i h; cases h
    · intro i _
      simp [assign]
  | cons d Γ ih => exact enter_spec ih.1 ih.2 d

structure Names where
  table : Registry
  left : Nat → Nat
  right : Nat → Nat

/-- Place both contexts into a single vocabulary. -/
def together (Γ Δ : List LocalDecl) : Names :=
  let first := assign (register []) Γ
  let second := assign first.1 Δ
  ⟨second.1, relocate first.1 second.1 first.2, second.2⟩

theorem joint (Γ Δ : List LocalDecl) :
    Assigned (together Γ Δ).table Γ (together Γ Δ).left ∧
    Assigned (together Γ Δ).table Δ (together Γ Δ).right := by
  have first := assignment_spec (register []) Γ
  have second := assignment_spec (assign (register []) Γ).1 Δ
  exact ⟨second.1.earlier first.2, second.2⟩

end Mettapedia.Languages.Lean.Spec.OpenTerms
