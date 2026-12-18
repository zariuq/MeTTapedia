module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ValueKeys

/-!
# Conversion-class addresses: substitutivity without unrestricted transport

An extensional key is a conversion class of terms, used only at the ground
sort by admitted insertions and withdrawals. This construction is semantic:
deciding equality of all such classes is not supplied. In a fixed context
replacement by convertible terms works through arbitrary typed programs.
Changing contexts is different: identifying two distinct classes can change
a lookup or remove a different entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ConversionKeys

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeIndexedFamilies
open Mettapedia.Languages.MeTTa.PrimeCandidates
open Presentation ScopedComputation NativeExamples
open SharedJudgmentFragment LedgerService
open Mettapedia.GSLT.Dynamics ContextualEffectHandlers IsolatedExecution

open Mettapedia.Logic.WorldModel SaturatedLedger
open Budget
open LedgerBudget LedgerPublication
open TypedLedgerMemory
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeLambdaConservativity
open ConvertedLedgerMemory
open LedgerVisibility
open LedgerReindexing Mettapedia.Algebra.FocusedAccess
open ValueKeys

variable {m k : ℕ}

def keys (m : ℕ) : Setoid (Tower.Tm m) :=
  Relation.EqvGen.setoid (StepCore common.rules.computation common.rules.headEq)

abbrev Key (m : ℕ) := Quotient (keys m)

def address (x : Tower.Tm m) : Key m := Quotient.mk _ x

theorem same {x y : Tower.Tm m} : address x = address y ↔ converts x y :=
  Quotient.eq

def transport (σ : Sub Tower.Head m k) : Key m → Key k :=
  Quotient.map (subst σ) (fun _ _ (h : converts _ _) => h.substitute σ)

theorem transport_address (σ : Sub Tower.Head m k) (x : Tower.Tm m) :
    transport σ (address x) = address (subst σ x) := rfl

theorem address_pair (x y : Tower.Tm m) :
    address (Tm.fst (.pair x y)) = address x :=
  same.mpr (.rel _ _ (.betaSigmaFst x y))

theorem respects (Δ : Tower.Ctx m) : Compatible address Δ :=
  fun _ _ _ _ eq => same.mpr eq

theorem injective_iff (σ : Sub Tower.Head m k) :
    Function.Injective (transport σ) ↔
      ∀ x y, converts (subst σ x) (subst σ y) → converts x y := by
  constructor
  · intro inj x y h
    exact same.mp (inj (a₁ := address x) (a₂ := address y) (same.mpr h))
  rintro h a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y e
  exact same.mpr (h x y (same.mp e))

theorem reflect_iff (σ : Sub Tower.Head m k) :
    Reflects address (transport σ) ↔ Function.Injective (transport σ) := by
  constructor
  · intro h a b
    refine Quotient.inductionOn a ?_
    exact fun x => h x b
  intro h x y eq
  exact h eq

theorem section_injective {σ : Sub Tower.Head m k} (ρ : Sub Tower.Head k m)
    (inverse : ∀ i, converts (subst ρ (σ i)) (.var i)) :
    Function.Injective (transport σ) := by
  rw [injective_iff]
  intro x y h
  have returnTerm (u : Tower.Tm m) : converts (subst ρ (subst σ u)) u := by
    rw [subst_subComp]
    have t := Conv.substitutePointwise (source := subComp ρ σ) (target := ids) inverse u
    rwa [subst_ids] at t
  exact .trans _ _ _ (.symm _ _ (returnTerm x)) (.trans _ _ _ (h.substitute ρ) (returnTerm y))

section WithDecision

variable [DecidableEq (Key m)] [DecidableEq (Key k)]

theorem all_programs (Δ : Tower.Ctx m) :
    TypedSimulation.Programs common.rules serviceSignature Δ Eq (op address) (op address) :=
  programs address Δ (respects Δ)

theorem reindex (σ : Sub Tower.Head m k) :
    (∀ (p : Code Tower.Head ServiceOp m) s path,
      p.worlds (op address) σ (act (transport σ) s) path =
        (p.worlds (op address) ids s path).map (reindexWorld σ (act (transport σ)))) ↔
      Function.Injective (transport σ) := by
  rw [reindex_iff,reflect_iff]
  exact and_iff_right (fun x => (transport_address σ x).symm)

end WithDecision

/-- A fresh variable is harmless, and is allowed even if the
    context previously had no variables. -/
theorem weakening :
    Function.Injective (transport (renSub (Head := Tower.Head) (wk : Ren m (m+1)))) := by
  apply section_injective (consSub ground ids)
  intro i
  exact .refl _

/-- Syntactic inequality is not required: the added key and the
    projection used by the read may be different representatives. -/
theorem pair_lookup [DecidableEq (Key m)] (x y : Tower.Tm m) :
    ValueKeys.read address (false,{address x}) (.pair x y) = .fst (.pair x y) := by
  simp [ValueKeys.read,address_pair]

theorem contraction : ¬ Function.Injective (transport identify) := by
  intro inj
  exact distinct ((injective_iff identify).mp inj newer older (.refl _))

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ConversionKeys
