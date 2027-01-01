module

public import Mettapedia.Languages.Lean.Spec.Inductive
import all Lean.Level

/-!
# Projection guards under level substitution

The exact condition on a pair of universes is pointwise. When the record
is a proposition the field must be a proposition. This can be checked by
one ordinary comparison of universe expressions.

This is the largest part of the semantic field guard closed under all
substitutions. On the declared levels of well-formed constructors it
has exactly the strength of the semantic field guard. The two results
refer to the field and the record together. A record considered alone
can change from a data sort to a proposition after substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean

namespace FieldGuard

/-- At each valuation a projection out of a proof returns a proof. -/
def Pointwise (s f : VLevel) : Prop := ∀ ρ, s.eval ρ = 0 → f.eval ρ = 0

variable {s f a b : VLevel}

theorem pointwise_iff : Pointwise s f ↔ VLevel.imax f s ≈ VLevel.max f s := by
  rw [VLevel.equiv_def]
  constructor
  · intro h ρ
    by_cases zero : s.eval ρ = 0
    · simp [VLevel.eval, Lean.Nat.imax, zero, h ρ zero]
    · simp [VLevel.eval, Lean.Nat.imax, zero]
  · intro h ρ zero
    have same := h ρ
    simpa [VLevel.eval, Lean.Nat.imax, zero] using same.symm

theorem of_strict (h : projFieldAllowed .strictNeverZero s f) : Pointwise s f := by
  intro ρ zero
  rcases h with data | proof
  · exact (data ρ zero).elim
  · exact VLevel.equiv_def.mp proof ρ

theorem Pointwise.of_le (h : f ≤ s) : Pointwise s f := by
  intro ρ hz
  exact Nat.eq_zero_of_le_zero (Nat.le_trans (h ρ) (Nat.le_of_eq hz))

theorem Pointwise.congr (h : Pointwise s f) (sEq : a ≈ s) (fEq : b ≈ f) : Pointwise a b := by
  intro ρ
  rw [VLevel.equiv_def.mp sEq, VLevel.equiv_def.mp fEq]
  exact h ρ

theorem Pointwise.inst (h : Pointwise s f) (us : List VLevel) :
    Pointwise (s.inst us) (f.inst us) := by
  intro ρ
  rw [VLevel.eval_inst, VLevel.eval_inst]
  exact h _

theorem Pointwise.semantic (h : Pointwise s f) : projFieldAllowed .semEqZero s f := by
  by_cases eq : s ≈ .zero
  · exact .inr (VLevel.equiv_def.mpr fun ρ => h ρ (VLevel.equiv_def.mp eq ρ))
  · exact .inl eq

private def numeral : Nat → VLevel
  | 0 => .zero
  | i + 1 => .succ (numeral i)

private theorem numeral_eval (ρ : List Nat) (i : Nat) : (numeral i).eval ρ = i := by
  induction i <;> simp [numeral, VLevel.eval, *]

private theorem at_numerals (s : VLevel) (xs ρ : List Nat) :
    (s.inst (xs.map numeral)).eval ρ = s.eval xs := by
  rw [VLevel.eval_inst, List.map_map]
  have idEq : VLevel.eval ρ ∘ numeral = id := funext (numeral_eval ρ)
  rw [idEq, List.map_id]

/-- Testing closed substitutions suffices for the converse. -/
theorem pointwise_iff_instances : Pointwise s f ↔
    ∀ us, projFieldAllowed .semEqZero (s.inst us) (f.inst us) := by
  refine ⟨fun h us => (h.inst us).semantic, ?_⟩
  intro all ρ zero
  rcases all (ρ.map numeral) with data | proof
  · exact (data (VLevel.equiv_def.mpr fun η => (at_numerals s ρ η).trans zero)).elim
  · exact (at_numerals f ρ []).symm.trans (VLevel.equiv_def.mp proof [])

theorem maximal {P : VLevel → VLevel → Prop}
    (admissible : ∀ {s f}, P s f → projFieldAllowed .semEqZero s f)
    (stable : ∀ {s f}, P s f → ∀ us, P (s.inst us) (f.inst us))
    (h : P s f) : Pointwise s f :=
  pointwise_iff_instances.mpr (fun us => admissible (stable h us))

/-- The non-propositional branch of the block check bounds each field
universe. A block defined in Prop may have unbounded hidden data. -/
theorem of_field_bound (bound : s ≈ .zero ∨ f ≤ s)
    (allowed : projFieldAllowed .semEqZero s f) : Pointwise s f := by
  rcases bound with prop | le
  · have eq := allowed.resolve_left (fun h => h prop)
    exact fun ρ _ => VLevel.equiv_def.mp eq ρ
  · exact .of_le le

theorem field_bound_inst (bound : s ≈ .zero ∨ f ≤ s) (us : List VLevel) :
    s.inst us ≈ .zero ∨ f.inst us ≤ s.inst us := by
  rcases bound with prop | le
  · exact .inl (VLevel.inst_congr_l prop)
  · right
    intro ρ
    rw [VLevel.eval_inst,VLevel.eval_inst]
    exact le _

end FieldGuard

namespace Block

variable {J JT : Judgment} {inEnv : InductDecl → Prop} {marked : Bool}
  {decl : InductDecl} {Γ : List Expr} {fs : List Field}
  {t : InductiveType} {dc : Nat × Constructor} {f : Field}

theorem FieldsWF.field_bound (h : FieldsWF J decl Γ fs marked) (mem : f ∈ fs) :
    decl.resultLevel ≈ .zero ∨ f.level ≤ decl.resultLevel := by
  induction fs generalizing Γ with
  | nil => cases mem
  | cons g fs ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact h.1.2.2.1
    · exact ih h.2 later

theorem WF.field_bound (h : WF J inEnv JT decl marked)
    (ty : t ∈ decl.types) (ctor : dc ∈ decl.ctors) (mem : f ∈ dc.2.fields) :
    t.level ≈ .zero ∨ f.level ≤ t.level := by
  have eq := (h.2.2.2.1 t ty).2.1
  rcases FieldsWF.field_bound (h.2.2.2.2 dc ctor).1 mem with prop | le
  · exact .inl ((VLevel.equiv_congr_left eq).mpr prop)
  · right
    intro ρ
    rw [VLevel.equiv_def.mp eq ρ]
    exact le ρ

theorem WF.projection_stable (h : WF J inEnv JT decl marked)
    (ty : t ∈ decl.types) (ctor : dc ∈ decl.ctors) (mem : f ∈ dc.2.fields)
    (us : List VLevel) :
    projFieldAllowed .semEqZero (t.level.inst us) (f.level.inst us) ↔
      FieldGuard.Pointwise (t.level.inst us) (f.level.inst us) :=
  ⟨FieldGuard.of_field_bound (FieldGuard.field_bound_inst (h.field_bound ty ctor mem) us),
    FieldGuard.Pointwise.semantic⟩

end Block

end Mettapedia.Languages.Lean.Spec
