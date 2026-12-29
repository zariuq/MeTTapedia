module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleSubmitted
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingFieldPaths
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingPrincipal

/-!
# Structural typing after a schedule with active projections

Every permitted projection selects a field of the equivalence
record. Recover its parameters and field type before conversion
without any assumption of injectivity. Comparing two independent
typings of the same projection is a separate use of injectivity.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open _root_.Lean (Name)
open ReadbackTerms (Entered)
open TypeGeneration (Path Generation FieldAgreement EquivalenceOnly component)
open EquivalenceRecord (carrier)

namespace BranchSchedule

noncomputable section

variable {xs : List Command} {U i : Nat} {n : Name} {P : Name → Prop} {Γ : List LocalDecl}
    {x y T : Expr}

variable (large : Bool) (good : ordered [] xs = true)
include good

theorem generation : Generation (finalTheory large xs) .safe := by
  have history := (library large good).2.1
  exact .of_history history (stable large good) (.of_history rfl history)

theorem equivalence_only : EquivalenceOnly (finalTheory large xs) := by
  intro owner allowed
  obtain ⟨used,rfl⟩ := fields large good (.inl allowed)
  exact ⟨rfl,iff_installed large good used⟩

theorem projection_origin (ctx : Entered .introduced U P (finalTheory large xs) .safe Γ)
    (typed : Revision.Derives (finalTheory large xs) U .safe Γ (.proj n i x) y T) :
    Entry.standard .equivalence ∈ published xs ∧ n = iffName ∧ i < 2 ∧
      ∃ p q, Revision.Derives (finalTheory large xs) U .safe Γ x x (carrier p q) ∧
        Path (finalTheory large xs) U .safe Γ (component i p q) T := by
  obtain ⟨S,A,pick,path⟩ := (generation large good).projection ctx typed
  obtain ⟨name,grant,inside,p,q,rfl,rfl⟩ := pick.iff (equivalence_only large good)
  exact ⟨(fields large good (.inl grant)).1,name,inside,p,q,pick.subject,path⟩

theorem invalid_field (ctx : Entered .introduced U P (finalTheory large xs) .safe Γ)
    (invalid : n ≠ iffName ∨ 2 ≤ i) :
    ¬ Revision.Derives (finalTheory large xs) U .safe Γ (.proj n i x) y T := by
  intro typed
  obtain ⟨_,rfl,size,_⟩ := projection_origin large good ctx typed
  exact Nat.not_le_of_lt size (invalid.resolve_left (by simp))

theorem field_agreement
    (injective : Entry.standard .equivalence ∈ published xs →
      ∀ ⦃Γ p q p' q'⦄, Entered .introduced U P (finalTheory large xs) .safe Γ →
        Path (finalTheory large xs) U .safe Γ (carrier p q) (carrier p' q') →
        Path (finalTheory large xs) U .safe Γ p p' ∧ Path (finalTheory large xs) U .safe Γ q q') :
    FieldAgreement (finalTheory large xs) U .safe P := by
  intro Γ n i x S T A B ctx first second common
  have ok := generation large good
  have only := equivalence_only large good
  have enabled := (first.iff only).2.1
  have used := (fields large good (.inl enabled)).1
  exact TypeGeneration.Selection.path ok.closed ok.types (TypeFormation.entered ok.closed ok.types ctx)
    only (fun ⦃_ _ _ _⦄ => injective used ctx) first second common

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
