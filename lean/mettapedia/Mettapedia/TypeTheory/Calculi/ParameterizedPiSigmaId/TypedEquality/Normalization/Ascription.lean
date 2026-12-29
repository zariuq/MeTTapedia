module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenDomains

/-!
# Type ascription by a written identity

The ascription checks both the type and the term. The administrative
redex then returns the original term, including all its annotations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {H : Type} {n : ℕ}

def ATm.ascribe (A t : ATm H n) : ATm H n :=
  .app (.lamTyped A (.var 0)) t

theorem ATm.ascribe_step (R : Rules H) (A t : ATm H n) :
    ATm.Step R.computation R.headEq (ATm.ascribe A t) t :=
  .betaTyped _ _ _

open TypedEquality TypedEquality.Normalization
open UniverseLevel (LevelOrder)
variable {L : Type} [LevelOrder L] {S : Setting H L}
variable {Γ : Ctx H n} {A t : ATm H n} {T : Tm H n}

theorem ATm.ascribe_equal (S : Setting H L) {u : H} (hu : S.R.isUniverse u)
    (domain : ATyped S.R Γ A (.head u)) (term : ATyped S.R Γ t A.erase) :
    AEqual S.R Γ (ATm.ascribe A t) t A.erase := by
  obtain ⟨w, join⟩ := S.levels.join_exists hu hu
  have arrow : Typed S.R Γ (.pi A.erase (Presentation.rename wk A.erase)) (.head w) :=
    .piForm domain.erase hu domain.erase.weaken hu join
  have check : ATyped S.R Γ (.lamTyped A (.var 0)) (.pi A.erase (Presentation.rename wk A.erase)) :=
    .lamTyped domain hu (.refl domain.erase) arrow (S.levels.join_level join).1 (.var 0)
  refine ⟨?_,term,?_⟩
  · simpa only [ascribe, inst0_rename_wk] using ATyped.appElim check term
  · have beta := Derivable.betaPi arrow (S.levels.join_level join).1 (.var 0) term.erase
    rw [inst0_rename_wk,inst0_var_zero] at beta
    exact beta

theorem ATm.ascribe_typed (S : Setting H L) {u : H} (hu : S.R.isUniverse u)
    (domain : ATyped S.R Γ A (.head u)) (term : ATyped S.R Γ t A.erase) :
    ATyped S.R Γ (ATm.ascribe A t) A.erase :=
  (ATm.ascribe_equal S hu domain term).1

theorem ATm.ascribe_inv (facts : FormFacts S.R S.roles) (formed : CtxFormed S.R Γ)
    (check : ATyped S.R Γ (ATm.ascribe A t) T) :
    (∃ u, S.R.isUniverse u ∧ ATyped S.R Γ A (.head u)) ∧
      ATyped S.R Γ t A.erase ∧ ATyped S.R Γ t T := by
  obtain ⟨_, _, fn, arg, _⟩ := check.generation
  obtain ⟨domain, eq, _⟩ := ATyped.lamTyped_inv facts fn formed
  exact ⟨domain, ATyped.convTypeEq arg eq.symm, ATyped.betaTyped_preserve facts formed check⟩

theorem ATm.ascribe_iff (facts : FormFacts S.R S.roles) (formed : CtxFormed S.R Γ) :
    (∃ T, ATyped S.R Γ (ATm.ascribe A t) T) ↔
      (∃ u, S.R.isUniverse u ∧ ATyped S.R Γ A (.head u)) ∧ ATyped S.R Γ t A.erase := by
  constructor
  · rintro ⟨_, check⟩
    obtain ⟨domain, term, _⟩ := ATm.ascribe_inv facts formed check
    exact ⟨domain, term⟩
  · rintro ⟨⟨_, hu, domain⟩, term⟩
    exact ⟨_, ATm.ascribe_typed S hu domain term⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
