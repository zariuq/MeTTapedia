module

public import Mettapedia.GSLT.Core.InferenceQuotient
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mettapedia.OSLF.Syntax.NominalAtoms

/-!
# Equivariance and the choice of a fresh binder in open deductions

If the rules are equivariant, a uniform permutation transports both the
proof and all its assumptions. The name of one abstraction can be changed
when the surrounding judgment and the assumptions are fixed by the required
swaps. An observable occurrence of the name outside the abstraction can
invalidate precisely this condition.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.InferenceTheory

open Mettapedia.OSLF.Binding.Nominal
open scoped Pointwise

variable {σ : Type} [DecidableEq σ] (R : InferenceTheory) [MulAction (Perm σ) R.Judgment]

/-- Every finite sort-preserving permutation carries a rule to a rule. -/
def EquivariantRules : Prop :=
  ∀ π ∈ Perm.finitary σ, ∀ x ps, R.rule x ps → R.rule (π • x) (ps.map (π • ·))

namespace EquivariantRules

variable {R} (rules : EquivariantRules (σ := σ) R)
include rules

omit [DecidableEq σ] in
theorem derives (π : Perm σ) (hπ : π ∈ Perm.finitary σ) (Γ : Set R.Judgment) (a : R.Judgment) :
    R.Derives (· ∈ (π • Γ : Set R.Judgment)) (π • a) ↔
      R.Derives (· ∈ Γ) a := by
  refine R.equivariant (MulAction.toPerm π) ?_ ?_ a
  · intro x ps
    refine ⟨fun h => ?_, rules π hπ x ps⟩
    have d := rules π⁻¹ ((Perm.finitary σ).inv_mem hπ) _ _ h
    simpa [List.map_map, Function.comp_def] using d
  · intro x
    change π • x ∈ π • Γ ↔ x ∈ Γ
    rw [Set.mem_smul_set]
    exact ⟨by rintro ⟨y, hy, e⟩; exact smul_left_cancel π e ▸ hy,
      fun hx => ⟨x, hx, rfl⟩⟩

/-- Only atoms from the support of the assumptions can be required to
support their entire deductive closure. -/
theorem supports {Γ : Set R.Judgment} {A : Set (Atom σ)} (h : Supports A Γ) :
    Supports A {a | R.Derives (· ∈ Γ) a} := by
  intro s i j hi hj
  let π := Perm.swap s i j
  have inv (x : R.Judgment) : R.Derives (· ∈ Γ) (π • x) ↔ R.Derives (· ∈ Γ) x := by
    have d := rules.derives π (Perm.swap_mem_finitary s i j) Γ x
    rw [show π • Γ = Γ from h s i j hi hj] at d
    exact d
  ext a
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (inv x).mpr hx
  · intro ha
    exact ⟨π • a, (inv a).mpr ha, Perm.swap_smul_swap_smul _ _ _ a⟩

/-- Local change of a fresh binder follows from global equivariance when
the other data of the judgment and the hypotheses are supported away from
both names. The proof uses a single common fresh witness. -/
theorem fresh_abstraction {X : Type} [MulAction (Perm σ) X]
    {Γ : Set R.Judgment} (A : Finset (Atom σ)) (hΓ : Supports (↑A : Set (Atom σ)) Γ)
    {s : σ} (form : ℕ → X → R.Judgment)
    (action : ∀ i j, (⟨s, i⟩ : Atom σ) ∉ A → (⟨s, j⟩ : Atom σ) ∉ A → ∀ t,
      Perm.swap s i j • form i t = form j (Perm.swap s i j • t))
    {m n : ℕ} {x y : X} (hm : (⟨s, m⟩ : Atom σ) ∉ A) (hn : (⟨s, n⟩ : Atom σ) ∉ A)
    (he : AbsEq s (m, x) (n, y)) :
    R.Derives (· ∈ Γ) (form m x) ↔ R.Derives (· ∈ Γ) (form n y) := by
  obtain ⟨L, eq⟩ := he
  obtain ⟨c, hc⟩ := Atom.exists_notMem (A ∪ L.image (fun i => (⟨s, i⟩ : Atom σ))) s
  rw [Finset.mem_union, not_or] at hc
  have same := eq c (fun h => hc.2 (Finset.mem_image_of_mem _ h))
  have move (i : ℕ) (hi : (⟨s, i⟩ : Atom σ) ∉ A) (t : X) :
      R.Derives (· ∈ Γ) (form c (Perm.swap s i c • t)) ↔ R.Derives (· ∈ Γ) (form i t) := by
    have d := rules.derives _ (Perm.swap_mem_finitary s i c) Γ (form i t)
    rwa [hΓ s i c hi hc.1, action i c hi hc.1] at d
  rw [← move m hm x, ← move n hn y, same]

end EquivariantRules

namespace BinderExample

/-- The different spellings of the identity abstraction, before quotienting. -/
def identity (s : σ) : ℕ ↪ ℕ × Atom σ where
  toFun i := (i, ⟨s, i⟩)
  inj' _ _ h := congrArg Prod.fst h

omit [DecidableEq σ] in
theorem identity_uniform (s : σ) (π : Perm σ) (x : ℕ × Option (ℕ × Atom σ)) :
    (theory (identity s)).Holds (rename (π s) (Equiv.prodCongr (π s) (Perm.toAtomPerm π)) x) ↔
      (theory (identity s)).Holds x :=
  uniform (identity s) _ _ (fun _ => rfl) x

theorem identity_separation (s : σ) (a b : ℕ) (ne : a ≠ b) :
    let read := Prod.map (id : ℕ → ℕ) (Option.map (Quot.mk (AbsEq (X := Atom σ) s)))
    ((theory (identity s)).pushforward read).Holds (a, none) ∧
      ¬ ∃ x, (theory (identity s)).Holds x ∧ read x = (a, none) := by
  apply separation (identity s) _ ne
  apply Quot.sound
  exact ⟨∅, fun c _ => (Perm.swap_smul_left s a c).trans (Perm.swap_smul_left s b c).symm⟩

end BinderExample

end Mettapedia.GSLT.InferenceTheory
