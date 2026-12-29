module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleGeneration

/-!
# Product inversion for the three declared telescopes

A quotient lift consumes five arguments before its final input.
Equivalence formation and introduction each consume their own
declared prefix. Recovering those domains requires product inversion
only in the context of the question. Sort inversion and injectivity
of the equivalence former suffice separately for arithmetic.
Universe observations remove the injectivity requirement.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open _root_.Lean (Name)
open ReadbackTerms (Entered)
open TypeGeneration (Inversion Path Splits ShapeLaws Visibility Generation ProofRecords)
open NameCoverage (Active)
open EquivalenceRecord (carrier)

namespace BranchSchedule

noncomputable section

variable {xs : List Command} {U : Nat} {P : Name → Prop}

variable {large : Bool}

theorem SpineConditions.after_splits {t : Theory} (good : ordered [] xs = true)
    (more : Grows (finalTheory large xs) t) (ok : Generation t .safe)
    (numbers : Entry.standard .natural ∈ published xs →
      CommonCalls.Agreement t U .safe (Active t))
    (products : Entry.standard .quotient ∈ published xs ∨ Entry.standard .equivalence ∈ published xs →
      ∀ ⦃Γ⦄, Entered .introduced U P t .safe Γ →
        Splits t U .safe Γ) : SpineConditions large xs U t := by
  refine ⟨numbers,?_,?_⟩
  · intro used Γ u v ctx _ _
    have issued : Entered .introduced U P t .safe Γ := NameCoverage.retarget ctx
    have installed := (authorized_quotient large good used).1
    have hit := (QuotientReduction.installed_visible_quot installed).2.2.1
    exact ok.declared issued (products (.inl used) issued) (more.visible.lookup hit)
  · intro used Γ ctx
    have issued : Entered .introduced U P t .safe Γ := NameCoverage.retarget ctx
    have split := products (.inr used) issued
    have installed := iff_installed large good used
    exact ⟨ok.declared issued split (more.visible.lookup installed.1),
      ok.declared issued split (more.visible.lookup installed.2)⟩

theorem SpineConditions.of_splits (good : ordered [] xs = true)
    (numbers : Entry.standard .natural ∈ published xs →
      CommonCalls.Agreement (finalTheory large xs) U .safe (Active (finalTheory large xs)))
    (products : Entry.standard .quotient ∈ published xs ∨ Entry.standard .equivalence ∈ published xs →
      ∀ ⦃Γ⦄, Entered .introduced U P (finalTheory large xs) .safe Γ →
        Splits (finalTheory large xs) U .safe Γ) : SpineConditions large xs U :=
  .after_splits (P := P) good (.refl _) (generation large good) numbers products

theorem SpineConditions.without_numbers (good : ordered [] xs = true)
    (absent : Entry.standard .natural ∉ published xs)
    (products : ∀ ⦃Γ⦄, Entered .introduced U P (finalTheory large xs) .safe Γ →
      Splits (finalTheory large xs) U .safe Γ) : SpineConditions large xs U :=
  .of_splits (P := P) good (fun used => (absent used).elim) (fun _ => products)

theorem SpineConditions.of_mixed_inversion (good : ordered [] xs = true)
    (inversion : Inversion (finalTheory large xs) U .safe P)
    (domain : Entry.standard .quotient ∈ published xs ∨ Entry.standard .equivalence ∈ published xs →
      ∀ ⦃Γ A B C D⦄, Entered .introduced U P (finalTheory large xs) .safe Γ →
        Path (finalTheory large xs) U .safe Γ (.forallE A B) (.forallE C D) →
        Path (finalTheory large xs) U .safe Γ A C)
    (injective : Entry.standard .natural ∈ published xs → Entry.standard .equivalence ∈ published xs →
      ∀ ⦃Γ p q p' q'⦄, Entered .introduced U P (finalTheory large xs) .safe Γ →
        Path (finalTheory large xs) U .safe Γ (carrier p q) (carrier p' q') →
        Path (finalTheory large xs) U .safe Γ p p' ∧ Path (finalTheory large xs) U .safe Γ q q') :
    SpineConditions large xs U := by
  refine .of_splits (P := P) good ?_ ?_
  · intro used
    exact .inl fun _ ctx => (generation large good).unique (field_agreement large good (injective used))
      inversion (NameCoverage.retarget ctx)
  · intro used Γ ctx A B C D path
    exact ⟨domain used ctx path,inversion.products ctx path⟩

theorem SpineConditions.after_shape_laws {t : Theory} (good : ordered [] xs = true)
    (more : Grows (finalTheory large xs) t) (ok : Generation t .safe) (proofs : ProofRecords t)
    (laws : ShapeLaws t U .safe P) : SpineConditions large xs U t := by
  refine .after_splits (P := P) good more ok ?_ (fun _ ⦃_⦄ ctx => laws.split ctx)
  intro _
  refine .inr ⟨ok,proofs,⟨⟨?_,?_⟩,?_,?_⟩⟩
  · intro _ _ _ ctx
    exact laws.inversion.sorts (NameCoverage.retarget ctx)
  · intro _ _ _ _ _ ctx
    exact laws.inversion.products (NameCoverage.retarget ctx)
  · intro _ _ _ _ _ ctx
    exact laws.domain (NameCoverage.retarget ctx)
  · intro _ _ _ _ ctx
    exact laws.levels (NameCoverage.retarget ctx)

theorem SpineConditions.of_shape_laws (good : ordered [] xs = true)
    (laws : ShapeLaws (finalTheory large xs) U .safe P) : SpineConditions large xs U :=
  .after_shape_laws good (.refl _) (generation large good)
    (equivalence_only large good).proof_records laws

theorem SpineConditions.of_visibility (good : ordered [] xs = true)
    (inversion : Inversion (finalTheory large xs) U .safe P)
    (domain : ∀ ⦃Γ A B C D⦄, Entered .introduced U P (finalTheory large xs) .safe Γ →
      Path (finalTheory large xs) U .safe Γ (.forallE A B) (.forallE C D) →
      Path (finalTheory large xs) U .safe Γ A C)
    (view : Visibility (finalTheory large xs) U .safe P) : SpineConditions large xs U :=
  .of_shape_laws good (.observable (generation large good) (equivalence_only large good).proof_records
    inversion domain view)

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
