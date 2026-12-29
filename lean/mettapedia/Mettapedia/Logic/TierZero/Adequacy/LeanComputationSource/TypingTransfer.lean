module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ObservationTheories
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingLaws

/-!
# Transporting type inversion and sort uniqueness

A forward morphism alone transports two sort assignments for the
same term. Reflection of product components uses the retraction.
No compatibility of the translation with substitution is required
for the sort argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (Name)

namespace TypeGeneration

variable {t : Theory} {U : Nat} {Γ : List LocalDecl} {P : Name → Prop}

open InversionTransfer (SortMorphism ConservativeRetraction mapCtx)
open InertShapeInversion (InertCtx PropStructTheory propStruct_sort_inv propStruct_forallE_inv)
open EliminationInversion (toSpecPath ofSpecPath naturalElimTheory)
open UniverseObservation (generation entered proofRecords)

variable {u : Theory} {τ : Expr → Expr} {Q : Name → Prop}

theorem entered_of_context (ctx : InertCtx t U Γ) : Entered .introduced U P t .safe Γ := by
  induction ctx with
  | nil => exact .initial
  | cdecl _ typed ih => exact .formed ih typed
  | ldecl _ _ term ih => exact .defined ih term

theorem translated (mor : SortMorphism t u U τ)
    (ctx : Entered .introduced U P t .safe Γ) : Entered .introduced U Q u .safe (mapCtx τ Γ) := by
  generalize eq : ReadbackTerms.LocalRule.introduced = rule at ctx
  induction ctx with
  | initial => exact .initial
  | external bad => cases eq.trans bad
  | formed _ ty ih =>
    have h := mor.map_derives ty
    rw [mor.map_sort] at h
    exact .formed ih h
  | inhabited _ term ih => exact .inhabited ih (mor.map_derives term)
  | domain _ fn ih =>
    have h := mor.map_derives fn
    rw [mor.map_forallE] at h
    exact .domain ih h
  | defined _ term ih => exact .defined ih (mor.map_derives term)

theorem SortsUnique.pullback (mor : SortMorphism t u U τ) (levels : SortsUnique u U .safe Q) :
    SortsUnique t U .safe P := by
  intro Γ x l m ctx left right
  have a := mor.map_derives left
  have b := mor.map_derives right
  rw [mor.map_sort] at a b
  exact levels (translated mor ctx) a b

theorem ShapeLaws.pullback (ret : ConservativeRetraction t u U τ) (ok : Generation t .safe)
    (laws : ShapeLaws u U .safe Q) : ShapeLaws t U .safe P := by
  have products : ∀ ⦃Γ⦄, Entered .introduced U P t .safe Γ → Splits t U .safe Γ := by
    intro Γ ctx A B C D path
    obtain ⟨dom,body⟩ := ret.transfer_forallE (fun localCtx h => by
      obtain ⟨d,b⟩ := laws.split (entered_of_context localCtx) (ofSpecPath h)
      exact ⟨toSpecPath d,toSpecPath b⟩) (entered ok ctx) (toSpecPath path)
    exact ⟨ofSpecPath dom,ofSpecPath body⟩
  refine ⟨⟨?_,fun ⦃_ _ _ _ _⦄ ctx h => (products ctx h).2⟩,
    fun ⦃_ _ _ _ _⦄ ctx h => (products ctx h).1,laws.levels.pullback ret.forward⟩
  intro Γ l m ctx path
  exact ret.transfer_sorts (fun localCtx h => laws.inversion.sorts (entered_of_context localCtx)
    (ofSpecPath h)) (entered ok ctx) (toSpecPath path)

theorem ShapeLaws.records (ht : PropStructTheory t) (proofs : ProofRecords t)
    (U : Nat) (P : Name → Prop) : ShapeLaws t U .safe P := by
  have ok := generation ht
  have products : ∀ ⦃Γ⦄, Entered .introduced U P t .safe Γ → Splits t U .safe Γ := by
    intro Γ ctx A B C D path
    obtain ⟨dom,body⟩ := propStruct_forallE_inv ht (entered ok ctx) (toSpecPath path)
    exact ⟨ofSpecPath dom,ofSpecPath body⟩
  exact .observable ok proofs
    ⟨fun ⦃_ _ _⦄ ctx h => propStruct_sort_inv ht (entered ok ctx) (toSpecPath h),
      fun ⦃_ _ _ _ _⦄ ctx h => (products ctx h).2⟩
    (fun ⦃_ _ _ _ _⦄ ctx h => (products ctx h).1) (proofRecords ht U P).visibility

theorem ShapeLaws.natural (large : Bool) (U : Nat) (P : Name → Prop) :
    ShapeLaws (naturalElimTheory large) U .safe P := by
  have regular := EliminationInversion.naturalElimination_regular large
  have proofs := ProofRecords.inactive regular.quiet
  refine .observable regular.generation proofs
    (EliminationInversion.naturalEliminationInversion large U P)
    (fun ⦃_ _ _ _ _⦄ ctx h => EliminationInversion.naturalElimination_product_domain large ctx h) ?_
  cases large
  · exact (proofRecords EliminationInversion.smallNat_inert.toPropStruct U P).visibility
  · exact (UniverseObservation.natural U P).visibility

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
