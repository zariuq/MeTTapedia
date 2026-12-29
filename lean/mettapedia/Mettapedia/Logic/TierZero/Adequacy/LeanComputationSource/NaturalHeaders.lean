module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeaderContributions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadReductionModel

/-!
# Restoring the natural equations to a ranked signature

The formation of types and proof fields can only gain derivations
when the equations are restored. Every earlier rank is preserved.
If precisely the natural recursor becomes active and its full
declaration is present, this supplies the arithmetic model.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)

namespace IndependentSignatures

open InertShapeInversion (PropStructTheory)
open NatIffInversion (LargeNatPropStructTheory)
open NatWeakHead (natTheory natRecZeroEq natRecSuccEq)

variable {t : Theory}

theorem natural_headers (valid : t.Valid) (ranked : PropStructTheory (headers t))
    (installed : Grows natTheory t)
    (laws : ∀ df, t.equations df ↔ df = natRecZeroEq ∨ df = natRecSuccEq) :
    LargeNatPropStructTheory t := by
  obtain ⟨r,k,bound,types,fields⟩ := ranked.ranked
  have grow := IndependentSignatures.ranked (q := r) (r := r)
    (header_subset t) ranked.revision (fun ⦃_ _⦄ _ => Nat.le_refl _)
  refine ⟨valid.revision,installed,valid.hidden,ranked.no_delta,laws,r,k,bound,?_,?_⟩
  · intro n ci U ls hit legal scope size _ _ _ _
    exact TypeFormation.grow (types hit legal scope size) (grow _)
  · intro n _ _ _ _ _ _ _ _ _ ctor _ _ _ _ _ _ _ _ grant head make width i wf size
    obtain ⟨scope,typed⟩ := fields grant head make width i wf size
    exact ⟨scope,typed.weakenTheory (grow _)⟩

theorem optional_naturals (valid : t.Valid) (ranked : PropStructTheory (headers t))
    {active : Prop} (installed : active → Grows natTheory t)
    (laws : ∀ df, t.equations df ↔ active ∧ (df = natRecZeroEq ∨ df = natRecSuccEq)) :
    PropStructTheory t ∨ LargeNatPropStructTheory t := by
  by_cases used : active
  · exact .inr (natural_headers valid ranked (installed used)
      (fun df => (laws df).trans (and_iff_right used)))
  have none : ∀ df, ¬ t.equations df := fun df h => used ((laws df).mp h).1
  rw [fixed valid none] at ranked
  exact .inl ranked

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
