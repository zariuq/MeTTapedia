module

public import Mathlib.Order.Heyting.Basic
public import Mettapedia.Logic.HOL.CanonicalTheory

/-!
# Lindenbaum–Tarski Heyting algebra of a closed HOL theory set

Constructs the Lindenbaum–Tarski quotient `LindenbaumSet T` of closed higher-order
formulas modulo provable equivalence over a `ClosedTheorySet`, equipping it with
its `PartialOrder`, `GeneralizedHeytingAlgebra`, and `HeytingAlgebra` structures.

## References

- H. Rasiowa and R. Sikorski, *The Mathematics of Metamathematics*, PWN, Warsaw, 1963
  (Ch. VI, Lindenbaum–Tarski algebras).
- L. Henkin, *Completeness in the Theory of Types*, Journal of Symbolic Logic
  15(2):81–91, 1950.
- J. Lambek and P. J. Scott, *Introduction to Higher-Order Categorical Logic*,
  Cambridge University Press, 1986.
-/

@[expose] public section

namespace Mettapedia.Logic.HOL

universe u v

variable {Base : Type u} {Const : Ty Base → Type v}

namespace ClosedTheorySet

/-- Closed provable equivalence over a fixed closed HOL theory set. -/
def ProvablyEquivalent (T : ClosedTheorySet Const)
    (φ ψ : ClosedFormula Const) : Prop :=
  Provable (Const := Const) T (.imp φ ψ) ∧
    Provable (Const := Const) T (.imp ψ φ)

namespace Provable

variable {T U : ClosedTheorySet Const} {φ ψ χ ξ : ClosedFormula Const}

/-- Lift a theorem provable from the empty closed context into any `ClosedTheorySet`. -/
private theorem of_empty (T : ClosedTheorySet Const) {φ : ClosedFormula Const}
    (hφ : ClosedTheory.Provable (Const := Const) [] φ) :
    Provable (Const := Const) T φ :=
  provable_of_closedTheory (Const := Const) (T := T) (Δ := [])
    (hΔ := fun h => nomatch h) (hφ := hφ)

/-- Combine two finite-subtheory derivations over their concatenated context. -/
private theorem lift₂ {φ₁ φ₂ ψ : ClosedFormula Const}
    (h₁ : Provable (Const := Const) T φ₁)
    (h₂ : Provable (Const := Const) T φ₂)
    (comb : ∀ {Γ : ClosedTheory Const},
      ClosedTheory.Provable (Const := Const) Γ φ₁ →
      ClosedTheory.Provable (Const := Const) Γ φ₂ →
      ClosedTheory.Provable (Const := Const) Γ ψ) :
    Provable (Const := Const) T ψ := by
  rcases h₁ with ⟨Γ₁, hΓ₁, h₁⟩
  rcases h₂ with ⟨Γ₂, hΓ₂, h₂⟩
  refine ⟨Γ₁ ++ Γ₂, fun ζ hζ => (List.mem_append.mp hζ).elim (hΓ₁ ζ) (hΓ₂ ζ), comb ?_ ?_⟩
  · exact ClosedTheory.Provable.mono (fun h => List.mem_append.mpr (.inl h)) h₁
  · exact ClosedTheory.Provable.mono (fun h => List.mem_append.mpr (.inr h)) h₂

theorem mono
    (hTU : ∀ {ζ : ClosedFormula Const}, ζ ∈ T → ζ ∈ U) :
    Provable (Const := Const) T φ →
      Provable (Const := Const) U φ :=
  provable_mono (Const := Const) hTU

theorem top (T : ClosedTheorySet Const) :
    Provable (Const := Const) T (.top : ClosedFormula Const) :=
  provable_top (Const := Const) T

theorem imp_refl (T : ClosedTheorySet Const) (φ : ClosedFormula Const) :
    Provable (Const := Const) T (.imp φ φ) :=
  provable_imp_refl (Const := Const) T φ

theorem imp_top (T : ClosedTheorySet Const) (φ : ClosedFormula Const) :
    Provable (Const := Const) T (.imp φ (.top : ClosedFormula Const)) :=
  of_empty T (ClosedTheory.Provable.imp_top (Δ := []) (Const := Const) (φ := φ))

theorem bot_imp (T : ClosedTheorySet Const) (φ : ClosedFormula Const) :
    Provable (Const := Const) T (.imp (.bot : ClosedFormula Const) φ) :=
  of_empty T (ClosedTheory.Provable.bot_imp (Δ := []) (Const := Const) (φ := φ))

theorem imp_mp
    (hImp : Provable (Const := Const) T (.imp φ ψ))
    (hφ : Provable (Const := Const) T φ) :
    Provable (Const := Const) T ψ :=
  provable_mp (Const := Const) hImp hφ

theorem imp_trans
    (hφψ : Provable (Const := Const) T (.imp φ ψ))
    (hψχ : Provable (Const := Const) T (.imp ψ χ)) :
    Provable (Const := Const) T (.imp φ χ) :=
  lift₂ hφψ hψχ ClosedTheory.Provable.imp_trans

theorem and_left (T : ClosedTheorySet Const) (φ ψ : ClosedFormula Const) :
    Provable (Const := Const) T (.imp (.and φ ψ) φ) :=
  of_empty T (ClosedTheory.Provable.and_left (Δ := []) (Const := Const) (φ := φ) (ψ := ψ))

theorem and_right (T : ClosedTheorySet Const) (φ ψ : ClosedFormula Const) :
    Provable (Const := Const) T (.imp (.and φ ψ) ψ) :=
  of_empty T (ClosedTheory.Provable.and_right (Δ := []) (Const := Const) (φ := φ) (ψ := ψ))

theorem and_intro
    (hφ : Provable (Const := Const) T (.imp χ φ))
    (hψ : Provable (Const := Const) T (.imp χ ψ)) :
    Provable (Const := Const) T (.imp χ (.and φ ψ)) :=
  lift₂ hφ hψ ClosedTheory.Provable.and_intro

theorem or_intro_left (T : ClosedTheorySet Const) (φ ψ : ClosedFormula Const) :
    Provable (Const := Const) T (.imp φ (.or φ ψ)) :=
  of_empty T (ClosedTheory.Provable.or_intro_left (Δ := []) (Const := Const) (φ := φ) (ψ := ψ))

theorem or_intro_right (T : ClosedTheorySet Const) (φ ψ : ClosedFormula Const) :
    Provable (Const := Const) T (.imp ψ (.or φ ψ)) :=
  of_empty T (ClosedTheory.Provable.or_intro_right (Δ := []) (Const := Const) (φ := φ) (ψ := ψ))

theorem or_elim
    (hφ : Provable (Const := Const) T (.imp φ χ))
    (hψ : Provable (Const := Const) T (.imp ψ χ)) :
    Provable (Const := Const) T (.imp (.or φ ψ) χ) :=
  lift₂ hφ hψ ClosedTheory.Provable.or_elim

theorem imp_uncurry
    (h : Provable (Const := Const) T (.imp φ (.imp ψ χ))) :
    Provable (Const := Const) T (.imp (.and φ ψ) χ) :=
  let ⟨Γ, hΓ, h⟩ := h; ⟨Γ, hΓ, ClosedTheory.Provable.imp_uncurry h⟩

theorem imp_curry
    (h : Provable (Const := Const) T (.imp (.and φ ψ) χ)) :
    Provable (Const := Const) T (.imp φ (.imp ψ χ)) :=
  let ⟨Γ, hΓ, h⟩ := h; ⟨Γ, hΓ, ClosedTheory.Provable.imp_curry h⟩

theorem not_congr
    (hφψ : Provable (Const := Const) T (.imp φ ψ)) :
    Provable (Const := Const) T (.imp (.not ψ) (.not φ)) :=
  let ⟨Γ, hΓ, hφψ⟩ := hφψ; ⟨Γ, hΓ, ClosedTheory.Provable.not_congr hφψ⟩

theorem imp_congr
    (hφφ' : Provable (Const := Const) T (.imp φ φ'))
    (hφ'φ : Provable (Const := Const) T (.imp φ' φ))
    (hψψ' : Provable (Const := Const) T (.imp ψ ψ'))
    (hψ'ψ : Provable (Const := Const) T (.imp ψ' ψ)) :
    ProvablyEquivalent (Const := Const) T (.imp φ ψ) (.imp φ' ψ') := by
  rcases hφφ' with ⟨Γ₁, hΓ₁, hφφ'⟩
  rcases hφ'φ with ⟨Γ₂, hΓ₂, hφ'φ⟩
  rcases hψψ' with ⟨Γ₃, hΓ₃, hψψ'⟩
  rcases hψ'ψ with ⟨Γ₄, hΓ₄, hψ'ψ⟩
  let Γ : ClosedTheory Const := (Γ₁ ++ Γ₂) ++ (Γ₃ ++ Γ₄)
  have hΓ : ∀ ζ ∈ Γ, ζ ∈ T := fun ζ hζ =>
    (List.mem_append.mp hζ).elim
      (fun h => (List.mem_append.mp h).elim (hΓ₁ ζ) (hΓ₂ ζ))
      (fun h => (List.mem_append.mp h).elim (hΓ₃ ζ) (hΓ₄ ζ))
  have hEq := ClosedTheory.Provable.imp_congr
    (ClosedTheory.Provable.mono (fun h => List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h)))) hφφ')
    (ClosedTheory.Provable.mono (fun h => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h)))) hφ'φ)
    (ClosedTheory.Provable.mono (fun h => List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))) hψψ')
    (ClosedTheory.Provable.mono (fun h => List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h)))) hψ'ψ)
  exact ⟨⟨Γ, hΓ, hEq.1⟩, ⟨Γ, hΓ, hEq.2⟩⟩

end Provable

namespace ProvablyEquivalent

variable {T : ClosedTheorySet Const} {φ ψ χ ξ : ClosedFormula Const}

theorem refl (T : ClosedTheorySet Const) (φ : ClosedFormula Const) :
    ProvablyEquivalent (Const := Const) T φ φ :=
  ⟨Provable.imp_refl (T := T) φ, Provable.imp_refl (T := T) φ⟩

theorem symm :
    ProvablyEquivalent (Const := Const) T φ ψ →
      ProvablyEquivalent (Const := Const) T ψ φ
  | ⟨h₁, h₂⟩ => ⟨h₂, h₁⟩

theorem trans
    (hφψ : ProvablyEquivalent (Const := Const) T φ ψ)
    (hψχ : ProvablyEquivalent (Const := Const) T ψ χ) :
    ProvablyEquivalent (Const := Const) T φ χ :=
  ⟨Provable.imp_trans hφψ.1 hψχ.1, Provable.imp_trans hψχ.2 hφψ.2⟩

theorem and_congr
    (hφ : ProvablyEquivalent (Const := Const) T φ ψ)
    (hχ : ProvablyEquivalent (Const := Const) T χ ξ) :
    ProvablyEquivalent (Const := Const) T (.and φ χ) (.and ψ ξ) :=
  ⟨Provable.and_intro
      (Provable.imp_trans (Provable.and_left (T := T) φ χ) hφ.1)
      (Provable.imp_trans (Provable.and_right (T := T) φ χ) hχ.1),
   Provable.and_intro
      (Provable.imp_trans (Provable.and_left (T := T) ψ ξ) hφ.2)
      (Provable.imp_trans (Provable.and_right (T := T) ψ ξ) hχ.2)⟩

theorem or_congr
    (hφ : ProvablyEquivalent (Const := Const) T φ ψ)
    (hχ : ProvablyEquivalent (Const := Const) T χ ξ) :
    ProvablyEquivalent (Const := Const) T (.or φ χ) (.or ψ ξ) :=
  ⟨Provable.or_elim
      (Provable.imp_trans hφ.1 (Provable.or_intro_left (T := T) ψ ξ))
      (Provable.imp_trans hχ.1 (Provable.or_intro_right (T := T) ψ ξ)),
   Provable.or_elim
      (Provable.imp_trans hφ.2 (Provable.or_intro_left (T := T) φ χ))
      (Provable.imp_trans hχ.2 (Provable.or_intro_right (T := T) φ χ))⟩

theorem imp_congr
    (hφ : ProvablyEquivalent (Const := Const) T φ ψ)
    (hχ : ProvablyEquivalent (Const := Const) T χ ξ) :
    ProvablyEquivalent (Const := Const) T (.imp φ χ) (.imp ψ ξ) :=
  Provable.imp_congr hφ.1 hφ.2 hχ.1 hχ.2

theorem provable_iff_top
    (T : ClosedTheorySet Const) (φ : ClosedFormula Const) :
    Provable (Const := Const) T φ ↔
      ProvablyEquivalent (Const := Const) T φ (.top : ClosedFormula Const) :=
  ⟨fun ⟨Γ, hΓ, hφ⟩ =>
      ⟨Provable.imp_top (T := T) φ,
       ⟨Γ, hΓ, ExtDerivation.impI (ExtDerivation.mono (fun h => by simp [h]) hφ)⟩⟩,
   fun hEq => Provable.imp_mp hEq.2 (Provable.top T)⟩

/-- Closed provable equivalence over a theory set is an equivalence relation. -/
def setoid (T : ClosedTheorySet Const) : Setoid (ClosedFormula Const) where
  r := ProvablyEquivalent (Const := Const) T
  iseqv := ⟨refl (Const := Const) T, symm, trans⟩

abbrev LindenbaumSet (T : ClosedTheorySet Const) :=
  Quotient (setoid (Const := Const) T)

namespace LindenbaumSet

variable (T : ClosedTheorySet Const)

noncomputable instance : DecidableEq (ClosedFormula Const) := by
  classical
  infer_instance

lemma eq_iff {φ ψ : ClosedFormula Const} :
    (⟦φ⟧ : LindenbaumSet (Const := Const) T) = ⟦ψ⟧ ↔
      ProvablyEquivalent (Const := Const) T φ ψ :=
  Quotient.eq

instance : Top (LindenbaumSet (Const := Const) T) := ⟨⟦(.top : ClosedFormula Const)⟧⟩
instance : Bot (LindenbaumSet (Const := Const) T) := ⟨⟦(.bot : ClosedFormula Const)⟧⟩

instance : Min (LindenbaumSet (Const := Const) T) :=
  ⟨Quotient.lift₂ (fun φ ψ => ⟦(.and φ ψ : ClosedFormula Const)⟧)
      (fun _ _ _ _ hφ hψ => Quotient.sound (ProvablyEquivalent.and_congr hφ hψ))⟩

instance : Max (LindenbaumSet (Const := Const) T) :=
  ⟨Quotient.lift₂ (fun φ ψ => ⟦(.or φ ψ : ClosedFormula Const)⟧)
      (fun _ _ _ _ hφ hψ => Quotient.sound (ProvablyEquivalent.or_congr hφ hψ))⟩

instance : LE (LindenbaumSet (Const := Const) T) :=
  ⟨Quotient.lift₂
      (fun φ ψ => Provable (Const := Const) T (.imp φ ψ))
      (fun _ _ _ _ hφ hψ =>
        let hEq := ProvablyEquivalent.imp_congr hφ hψ
        propext ⟨Provable.imp_mp hEq.1, Provable.imp_mp hEq.2⟩)⟩

lemma le_def {φ ψ : ClosedFormula Const} :
    (⟦φ⟧ : LindenbaumSet (Const := Const) T) ≤ ⟦ψ⟧ ↔
      Provable (Const := Const) T (.imp φ ψ) :=
  iff_of_eq rfl

lemma top_def :
    (⊤ : LindenbaumSet (Const := Const) T) = ⟦(.top : ClosedFormula Const)⟧ := rfl

lemma bot_def :
    (⊥ : LindenbaumSet (Const := Const) T) = ⟦(.bot : ClosedFormula Const)⟧ := rfl

lemma inf_def (φ ψ : ClosedFormula Const) :
    (⟦φ⟧ : LindenbaumSet (Const := Const) T) ⊓ ⟦ψ⟧ =
      ⟦(.and φ ψ : ClosedFormula Const)⟧ := rfl

lemma sup_def (φ ψ : ClosedFormula Const) :
    (⟦φ⟧ : LindenbaumSet (Const := Const) T) ⊔ ⟦ψ⟧ =
      ⟦(.or φ ψ : ClosedFormula Const)⟧ := rfl

lemma provable_iff_eq_top {φ : ClosedFormula Const} :
    Provable (Const := Const) T φ ↔
      (⟦φ⟧ : LindenbaumSet (Const := Const) T) = ⊤ := by
  rw [top_def, eq_iff]
  exact ProvablyEquivalent.provable_iff_top (Const := Const) T φ

instance : PartialOrder (LindenbaumSet (Const := Const) T) where
  le := (· ≤ ·)
  le_refl a := Quotient.inductionOn a fun φ => (le_def (T := T)).2 (Provable.imp_refl (T := T) φ)
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ =>
    (le_def (T := T)).2 (Provable.imp_trans h₁ h₂)
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h₁ h₂ => (eq_iff (T := T)).2 ⟨h₁, h₂⟩

instance : HImp (LindenbaumSet (Const := Const) T) :=
  ⟨Quotient.lift₂ (fun φ ψ => ⟦(.imp φ ψ : ClosedFormula Const)⟧)
      (fun _ _ _ _ hφ hψ => Quotient.sound (ProvablyEquivalent.imp_congr hφ hψ))⟩

instance : Compl (LindenbaumSet (Const := Const) T) :=
  ⟨Quotient.lift (fun φ => ⟦(.imp φ (.bot : ClosedFormula Const) : ClosedFormula Const)⟧)
      (fun _ _ hφ => Quotient.sound
        (ProvablyEquivalent.imp_congr hφ
          (ProvablyEquivalent.refl (Const := Const) T (.bot : ClosedFormula Const))))⟩

lemma himp_def (φ ψ : ClosedFormula Const) :
    (⟦φ⟧ : LindenbaumSet (Const := Const) T) ⇨ ⟦ψ⟧ =
      ⟦(.imp φ ψ : ClosedFormula Const)⟧ := rfl

lemma compl_def (φ : ClosedFormula Const) :
    (⟦φ⟧ : LindenbaumSet (Const := Const) T)ᶜ =
      ⟦(.imp φ (.bot : ClosedFormula Const) : ClosedFormula Const)⟧ := rfl

instance : GeneralizedHeytingAlgebra (LindenbaumSet (Const := Const) T) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le := (· ≤ ·)
  top := ⊤
  himp := (· ⇨ ·)
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm
  inf_le_left a b := Quotient.inductionOn₂ a b fun φ ψ => (le_def (T := T)).2 (Provable.and_left (T := T) φ ψ)
  inf_le_right a b := Quotient.inductionOn₂ a b fun φ ψ => (le_def (T := T)).2 (Provable.and_right (T := T) φ ψ)
  le_inf a b c := Quotient.inductionOn₃ a b c fun _ _ _ hφ hψ => (le_def (T := T)).2 (Provable.and_intro hφ hψ)
  le_sup_left a b := Quotient.inductionOn₂ a b fun φ ψ => (le_def (T := T)).2 (Provable.or_intro_left (T := T) φ ψ)
  le_sup_right a b := Quotient.inductionOn₂ a b fun φ ψ => (le_def (T := T)).2 (Provable.or_intro_right (T := T) φ ψ)
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ hφ hψ => (le_def (T := T)).2 (Provable.or_elim hφ hψ)
  le_top a := Quotient.inductionOn a fun φ => (le_def (T := T)).2 (Provable.imp_top (T := T) φ)
  le_himp_iff a b c := Quotient.inductionOn₃ a b c fun _ _ _ =>
    ⟨fun h => (le_def (T := T)).2 (Provable.imp_uncurry ((le_def (T := T)).1 h)),
     fun h => (le_def (T := T)).2 (Provable.imp_curry ((le_def (T := T)).1 h))⟩

instance : HeytingAlgebra (LindenbaumSet (Const := Const) T) where
  bot := ⊥
  bot_le a := Quotient.inductionOn a fun φ => (le_def (T := T)).2 (Provable.bot_imp (T := T) φ)
  himp_bot a := Quotient.inductionOn a fun _ => by rw [compl_def, bot_def, himp_def]
  __ := (inferInstance : GeneralizedHeytingAlgebra (LindenbaumSet (Const := Const) T))

end LindenbaumSet

end ProvablyEquivalent

end ClosedTheorySet

end Mettapedia.Logic.HOL
