module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.AddressTransport
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerSemanticReindexing

/-!
# Transport of typed observations along a pair substitution

A typed map can be injective on syntax and surjective but not injective
on conversion classes. For maps whose ground image represents every
target value, semantic transport for the syntax-keyed ledger has a sharp
criterion: the typed syntactic conditions, or no detectable ledger in
the target context. These are different from class-keyed addresses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.GroundTransport

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation ScopedComputation
open NativeExamples
open Mettapedia.Languages.MeTTa.PrimeCandidates SharedJudgmentFragment
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeIndexedFamilies
open LedgerReindexing PairKeyTransport LedgerSemanticReindexing LedgerTypedReindexing
open TypedLedgerMemory ConvertedLedgerMemory ConversionKeys

variable {m n : ℕ} (Γ : Tower.Ctx n) (Δ : SharedJudgmentInterpretation.Context common m)
    (σ : Sub Tower.Head n m)

def covers :=
  ∀ y, Ground Δ y → ∃ x, FormationSensitive.Typing common.rules Γ x ground ∧
    converts (subst σ x) y

theorem poor_iff (typed : FormationSensitive.CtxMor common.rules Γ Δ.raw σ)
    (all : covers Γ Δ σ) :
    PoorImage common.rules Γ σ ↔ ¬ twoChoices Δ := by
  constructor
  · rintro poor ⟨x,y,hx,hy,no⟩
    obtain ⟨a,ok,eq⟩ := all x hx
    obtain ⟨b,good,matchUp⟩ := all y hy
    exact no (.trans _ _ _ (.symm _ _ eq) (.trans _ _ _ (poor a b ok good) matchUp))
  intro sparse x y hx hy
  exact Classical.byContradiction fun diff =>
    sparse ⟨_,_,hx.substitute typed,hy.substitute typed,diff⟩

theorem semantic_iff (formed : FormationSensitive.ContextFormation common.rules Γ)
    (typed : FormationSensitive.CtxMor common.rules Γ Δ.raw σ)
    (all : covers Γ Δ σ) (budget : ℕ) :
    SemanticallyCommutes common.rules Γ σ ↔
      AnswersCommute common.rules Γ σ ∨ ¬ LedgerVisibility.detectable Δ budget := by
  rw [common_semantic_commute_iff formed,common_answers_commute_iff formed,
    LedgerVisibility.detectable_iff,poor_iff Γ Δ σ typed all]

theorem retract {ρ : Sub Tower.Head m n} (sectionMap : FormationSensitive.CtxMor common.rules Δ.raw Γ ρ)
    (identity : ∀ i, converts (subst σ (ρ i)) (.var i)) :
    covers Γ Δ σ ∧ Function.Surjective (transport σ) := by
  have back (u : Tower.Tm m) : converts (subst σ (subst ρ u)) u := by
    rw [subst_subComp]
    have eq := Conv.substitutePointwise (source := subComp σ ρ) (target := ids) identity u
    rwa [subst_ids] at eq
  constructor
  · intro y good
    exact ⟨_,good.substitute sectionMap,back y⟩
  intro key
  refine Quotient.inductionOn key ?_
  intro x
  exact ⟨address (subst ρ x), same.mpr (back x)⟩

namespace Controls

def here : SharedJudgmentInterpretation.Context common 3 :=
  ⟨targetCtx,(target_formed.includeSignature IntrinsicRelator.rawSignature).includeSignature common.declarations⟩

def back : Sub Tower.Head 3 2 :=
  ![.var 0,.snd pairVar,.fst pairVar]

theorem retraction : FormationSensitive.CtxMor common.rules here.raw sourceCtx back := by
  intro i
  fin_cases i
  · exact .var 0
  · exact .sndElim (A := ground) (B := ground) (.var 1)
  exact .fstElim (B := ground) (.var 1)

theorem identity (i : Fin 3) : converts (subst fill (back i)) (.var i) := by
  fin_cases i
  · exact .refl _
  · exact .rel _ _ (.betaSigmaSnd (.var 2) (.var 1))
  exact .rel _ _ (.betaSigmaFst (.var 2) (.var 1))

theorem represented_all :
    covers sourceCtx here fill ∧ Function.Surjective (transport fill) :=
  retract sourceCtx here fill retraction identity

theorem typed : FormationSensitive.CtxMor common.rules sourceCtx here.raw fill := by
  intro i
  exact ((fill_typed i).includeSignature IntrinsicRelator.rawSignature).includeSignature common.declarations

theorem contrast : twoChoices here := by
  have a := (raw_ground.includeSignature IntrinsicRelator.rawSignature).includeSignature common.declarations
  have b := (other_ground.includeSignature IntrinsicRelator.rawSignature).includeSignature common.declarations
  exact ⟨_,_,a.substitute typed,b.substitute typed,separates⟩

theorem fails : ¬ SemanticallyCommutes common.rules sourceCtx fill := by
  intro works
  have report := (semantic_iff sourceCtx here fill admitted.context typed represented_all.1 0).mp works
  have yes := (LedgerVisibility.detectable_iff here 0).mpr contrast
  have cond := (common_answers_commute_iff admitted.context).mp
    (report.resolve_right (fun no => no yes))
  exact cond.2 1 (.var 1) ⟨.var 2,.var 1,rfl⟩

theorem transport_contrast :
    Function.Injective (subst fill) ∧ Function.Surjective (transport fill) ∧
    ¬ Function.Injective (transport fill) ∧
    ¬ SemanticallyCommutes common.rules sourceCtx fill :=
  ⟨AddressTransport.syntax_injective,represented_all.2,not_injective,fails⟩

end Controls

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.GroundTransport
