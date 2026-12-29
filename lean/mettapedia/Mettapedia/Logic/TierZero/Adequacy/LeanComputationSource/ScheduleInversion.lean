module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleSubmitted
public import Mettapedia.Logic.TierZero.Adequacy.EliminationInversion

/-!
# Where type inversion enters scheduled comparisons

For a schedule without record projections, the inversion of sorts
and product codomains supplies natural typing uniqueness. If the
quotient is present, domain inversion is additionally sufficient for
partial lifts. Both natural theories supply their inversion independently of
every assignment of source addresses.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open CodedDerivations (Places)
open Lean4Lean (VLevel)
open _root_.Lean (Name)
open ReadbackTerms (Entered)
open NameCoverage (Active)
open TypeGeneration (Inversion Path)
open EliminationInversion (naturalElimTheory naturalEliminationInversion typedSpine_domains_of_inversion)
open SelectedSpine (Host)

namespace BranchSchedule

noncomputable section

variable {N : Type} {xs : List Command} {large : Bool} {U : Nat}
    {P : Name → Prop} {Γ : List LocalDecl} {t : Theory}

theorem SpineConditions.of_inversion
    (good : ordered [] xs = true) (absent : Entry.standard .equivalence ∉ published xs)
    (inversion : Inversion (finalTheory large xs) U .safe P)
    (domain : Entry.standard .quotient ∈ published xs →
      ∀ ⦃Γ A B C D⦄, Entered .introduced U P (finalTheory large xs) .safe Γ →
        Path (finalTheory large xs) U .safe Γ (.forallE A B) (.forallE C D) →
        Path (finalTheory large xs) U .safe Γ A C) :
    SpineConditions large xs U := by
  have generation := regular large good absent
  refine ⟨fun _ => .inl fun _ issued => generation.unique inversion (NameCoverage.retarget issued),?_,
    fun h => (absent h).elim⟩
  intro used Γ u v entered _ _
  have ctx : Entered .introduced U P (finalTheory large xs) .safe Γ := NameCoverage.retarget entered
  exact (typedSpine_domains_of_inversion generation inversion (domain used) ctx).declared

abbrev natural : List Command := [.publish (.standard .natural)]

theorem natural_theory (large : Bool) : finalTheory large natural = naturalElimTheory large := by
  change Revision.Core.result .empty [.family (CanonicalSchedule.numbers large).request] = _
  rw [Revision.Core.result,List.foldl_cons,Revision.Core.Event.next_eq]
  cases large <;> rfl

theorem natural_conditions (large : Bool) (U : Nat) : SpineConditions large natural U := by
  have issued : published natural = [Entry.standard .natural] := rfl
  refine .of_inversion (P := Active (naturalElimTheory large)) rfl (by rw [issued]; simp) ?_
    (by rw [issued]; simp)
  rw [natural_theory]
  exact naturalEliminationInversion large U _

theorem natural_question [DecidableEq N] {D : Index N} {f : Key → N}
    (M : Places N) (assigned : Labels D f natural)
    (large : Bool) (U : Nat) (x y A : Expr) (F : Host N) :
    Question M D f large natural U x y A F ↔
      Revision.Derives (naturalElimTheory large) U .safe [] x y A := by
  rw [← natural_theory]
  exact question M D assigned large rfl (natural_conditions large U) x y A F

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
