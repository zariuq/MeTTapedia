module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerVisibility
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerReindexing

/-!
# A limit on substituting convertible terms in a syntax-indexed service

All calls starting from one state may replace convertible requests by one
another without changing their public results exactly when the ledger
itself is undetectable. This is specific to the syntax-keyed lookup and
its available pair constructor. It is not a no-go result for services that
name cells separately or store equivalence classes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerConversion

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

variable {m : ℕ} (Δ : SharedJudgmentInterpretation.Context common m)

/-- The starting state is identical, not merely related, and the compared
    answers are compared by conversion, not raw term equality. -/
def respects : Prop :=
  ∀ {n : ℕ} {Γ : Tower.Ctx n} {A : Tower.Tm n} (p : Code Tower.Head ServiceOp n)
    (σ τ : Sub Tower.Head n m) (s : ServiceState m),
    Judgment common.rules serviceSignature Γ p A →
    FormationSensitive.CtxMor common.rules Γ Δ.raw σ →
    FormationSensitive.CtxMor common.rules Γ Δ.raw τ →
    (∀ i, converts (σ i) (τ i)) →
    List.Forall₂ (fun x y : Letter m =>
        x.1 = y.1 ∧ converts x.2.1 y.2.1 ∧ x.2.2 = y.2.2)
      ((p.worlds servicePrimitive σ s []).map Budget.record)
      ((p.worlds servicePrimitive τ s []).map Budget.record)

def projected (x y : Tower.Tm m) : Tower.Tm m := .fst (.pair x y)

theorem projected_typed {x y : Tower.Tm m} (u : Ground Δ x) (v : Ground Δ y) :
    Ground Δ (projected x y) := by
  have pairFormed : FormationSensitive.Typing Tower.rules Δ.raw
      (.sigma ground ground) (.head (.sort (.max Tower.zero Tower.zero))) :=
    .sigmaForm (.headType .legacyGround) (.sort Tower.zero)
      (.headType .legacyGround) (.sort Tower.zero) (.sorts Tower.zero Tower.zero)
  have f := (pairFormed.includeSignature IntrinsicRelator.rawSignature).includeSignature common.declarations
  apply FormationSensitive.Typing.fstElim
    (B := ground) (A := ground)
  exact .pairIntro f (.sort _) u v

theorem pointwise (x y : Tower.Tm m) (i : Fin 2) :
    converts (offer x y i) (offer (projected x y) y i) := by
  have either : i = 0 ∨ i = 1 := by omega
  rcases either with rfl|rfl
  · exact .refl _
  exact .symm _ _ (.rel _ _ (.betaSigmaFst x y))

theorem respects_iff : respects Δ ↔ ¬ twoChoices Δ := by
  constructor
  · rintro ok ⟨x,y,u,v,ne⟩
    have d := ok _ _ _ (false,{x}) (experiment_typed 0) (offer_typed Δ u v)
      (offer_typed Δ (projected_typed Δ u v) v) (pointwise x y)
    change List.Forall₂ _ (reply (experiment 0) _ _) (reply (experiment 0) _ _) at d
    rw [experiment_direct,experiment_direct,List.forall₂_cons] at d
    have miss : decide (0 < Multiset.count (offer (projected x y) y 1) {x}) = false := by
      change decide (0 < Multiset.count (Tm.fst (.pair x y)) {x}) = false
      simp [(LedgerReindexing.ne_fst_pair x y).symm]
    have hit : decide (0 < Multiset.count (offer x y 1) {x}) = true := by
      change decide (0 < Multiset.count x {x}) = true
      simp
    rw [hit,miss] at d
    have p := d.1.2.1
    exact ne (proof_pair.mp
      (.trans _ _ _ (.symm _ _ (reduction (offer x y) true))
        (.trans _ _ _ p (reduction (offer (projected x y) y) false))))
  intro no n Γ A p σ τ s ok l r eq
  have related := TypedSimulation.lift _ _ _ _ _ _ (preserves Δ) (preserves Δ)
    (unobservable_step Δ no) p σ τ s s [] ok.typing l r eq rfl
  exact List.rel_map (fun _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩) related

theorem conflict (b : ℕ) :
    respects Δ ↔ ¬ detectable Δ b := by rw [respects_iff,detectable_iff]

theorem fails_here : ¬ respects ctx := fun h => (respects_iff _).mp h available

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerConversion
