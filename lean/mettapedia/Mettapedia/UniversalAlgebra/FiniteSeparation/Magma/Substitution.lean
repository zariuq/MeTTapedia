module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Basics

/-!
# Derivability is closed under substitution

A lemma derived with variables can be used at any
instance (`derives_subst_all`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Magma

theorem subst_subst (θ σ : ℕ → MagmaTerm) :
    ∀ t : MagmaTerm, (t.subst θ).subst σ = t.subst (fun n => (θ n).subst σ)
  | .var _ => rfl
  | .ap a b => by simp only [MagmaTerm.subst, subst_subst θ σ a, subst_subst θ σ b]

/-- Derivations survive substitution. -/
theorem derives_subst_all {E : List (MagmaTerm × MagmaTerm)} {s t : MagmaTerm} (h : Derives E s t) (σ : ℕ → MagmaTerm) :
    Derives E (s.subst σ) (t.subst σ) := by
  induction h with
  | ax hr θ =>
      rw [subst_subst, subst_subst]
      exact Derives.ax hr _
  | refl t => exact Derives.refl _
  | symm _ ih => exact Derives.symm ih
  | trans _ _ ih1 ih2 => exact Derives.trans ih1 ih2
  | cong _ _ ih1 ih2 => exact Derives.cong ih1 ih2

end Mettapedia.UniversalAlgebra.FiniteSeparation.Magma
