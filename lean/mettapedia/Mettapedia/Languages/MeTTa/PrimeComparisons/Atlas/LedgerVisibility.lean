module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ConvertedLedgerMemory
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ScopedComputationCongruence

/-!
# Exactly when a context can expose a hidden ledger

Compare only branch, intents and the interpreted value at the admitted
annotation. If all inhabited ground terms convert to one another,
preservation under arbitrary later typed uses makes the entire ledger
invisible at a fixed native bit. Two distinguishable ground terms recover
all bounded copy counts. No test for decidable conversion is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerVisibility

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

variable {m : ℕ} (Δ : SharedJudgmentInterpretation.Context common m)

def sameBit (s t : ServiceState m) := s.1 = t.1

theorem preserves :
    PrimitivePreserves common.rules serviceSignature Δ.raw servicePrimitive :=
  service_qualified_common m .nativeResults (by simp [ImplementationStudy.specification]) Δ.raw

theorem unobservable_step (no : ¬ twoChoices Δ) :
    TypedSimulation.Primitives common.rules serviceSignature Δ.raw sameBit
      servicePrimitive servicePrimitive := by
  intro op x y s t path formed tx ty eq bits
  rcases s with ⟨i,X⟩
  rcases t with ⟨j,Y⟩
  obtain rfl : i = j := bits
  cases op with
  | inl o =>
    cases o with
    | markTrue | markFalse => exact .cons ⟨rfl,eq,rfl,rfl⟩ .nil
    | reflexivity =>
      exact .cons ⟨rfl,Conv.mapCompatible Tm.refl (fun e => .congRefl e) eq,rfl,rfl⟩ .nil
  | inr o =>
    cases o with
    | add | withdraw => exact .cons ⟨rfl,eq,rfl,rfl⟩ .nil
    | read =>
      refine .cons ⟨rfl,?_,rfl,rfl⟩ .nil
      have typedX : Ground Δ (readAnswer X x) :=
        preserves Δ (.inr .read) x (i,X) path ⟨path,readAnswer X x,(i,X),[]⟩ formed tx (List.mem_singleton_self _)
      have typedY : Ground Δ (readAnswer Y y) :=
        preserves Δ (.inr .read) y (i,Y) path ⟨path,readAnswer Y y,(i,Y),[]⟩ formed ty (List.mem_singleton_self _)
      exact Classical.byContradiction fun diff => no ⟨_,_,typedX,typedY,diff⟩

theorem hidden (no : ¬ twoChoices Δ) (b : ℕ) {s t : ServiceState m} (bits : sameBit s t) :
    indistinguishable Δ b s t := by
  intro n Γ A p σ typed ok _
  have related := TypedSimulation.lift _ _ _ _ _ _ (preserves Δ) (preserves Δ)
    (unobservable_step Δ no) p σ σ s t [] typed.typing ok ok (fun _ => .refl _) bits
  refine List.rel_map ?_ (TypedSimulation.strengthen related)
  intro w z matchUp
  obtain ⟨left,right,loc,conv,intents,_⟩ := matchUp
  exact ⟨loc,intents,represented Δ
    ⟨Δ.formed,typed.typing.worlds_preserve ok (preserves Δ) left⟩
    ⟨Δ.formed,typed.typing.worlds_preserve ok (preserves Δ) right⟩ conv⟩

variable (b : ℕ) (s t : ServiceState m)

/-- A read of the native bit through the reflexivity intent needs
    one admissible argument, not two distinguishable arguments. -/
theorem native_bit (any : ∃ x, Ground Δ x)
    (h : indistinguishable Δ b s t) : sameBit s t := by
  obtain ⟨x,ok⟩ := any
  have observed := h (experiment 0) (offer x x) (experiment_typed _)
    (offer_typed Δ ok ok) (by rw [charges]; exact Nat.zero_le _)
  change List.Forall₂ _ (reply (experiment 0) _ s) (reply (experiment 0) _ t) at observed
  rw [experiment_direct,experiment_direct,List.forall₂_cons] at observed
  have same := observed.1.2.1
  unfold sameBit
  cases h₁ : s.1 <;> cases h₂ : t.1 <;> simp [h₁,h₂] at same ⊢

theorem classification (any : ∃ x, Ground Δ x)
    (left : admissible Δ s) (right : admissible Δ t) :
    indistinguishable Δ b s t ↔
      sameBit s t ∧ (twoChoices Δ → clip b s.2 = clip b t.2) := by
  refine ⟨fun h => ⟨native_bit Δ b s t any h,?_⟩,?_⟩
  · intro sep
    exact congrArg Prod.snd ((precise Δ b s t sep left right).mp h)
  rintro ⟨same,e⟩
  by_cases sep : twoChoices Δ
  · exact (precise Δ b s t sep left right).mpr (Prod.ext same (e sep))
  exact hidden Δ sep b same

/-- Existence of even one detectable ledger distinction at a fixed
    native bit. This statement does not assume any ground inhabitant. -/
def detectable := ∃ x y, admissible Δ x ∧ admissible Δ y ∧
  sameBit x y ∧ ¬ indistinguishable Δ b x y

theorem detectable_iff : detectable Δ b ↔ twoChoices Δ := by
  constructor
  · rintro ⟨_,_,_,_,same,no⟩
    exact Classical.byContradiction fun only => no (hidden Δ only b same)
  intro choices
  obtain ⟨u,v,ok,tv,apart⟩ := choices
  let s : ServiceState m := (false,0)
  let t : ServiceState m := (false,{u})
  have hs : admissible Δ s := by simp [admissible,s]
  have ht : admissible Δ t := by simpa [admissible,t] using ok
  refine ⟨s,t,hs,ht,rfl,fun indist => ?_⟩
  have eq := congrArg Prod.snd ((precise Δ b s t ⟨u,v,ok,tv,apart⟩ hs ht).mp indist)
  change clip b (0 : Multiset (Tower.Tm m)) = clip b {u} at eq
  have counts := congrFun ((clip_eq_iff ..).mp eq) u
  simp only [QuestionLedger.capped,Multiset.count_zero,Multiset.count_singleton_self] at counts
  omega

namespace Controls

def equivalentKey : Tower.Tm 2 := .fst (.pair older newer)

theorem key_ground : Ground ctx equivalentKey := by
  have pairFormed : FormationSensitive.Typing Tower.rules NativeExamples.context
      (.sigma ground ground) (.head (.sort (.max Tower.zero Tower.zero))) :=
    .sigmaForm (.headType .legacyGround) (.sort Tower.zero)
      (.headType .legacyGround) (.sort Tower.zero) (.sorts Tower.zero Tower.zero)
  have raw : FormationSensitive.Typing Tower.rules NativeExamples.context equivalentKey ground :=
    .fstElim (.pairIntro pairFormed (.sort _) (.var 1) (.var 0))
  exact (raw.includeSignature IntrinsicRelator.rawSignature).includeSignature common.declarations

def offered : Sub Tower.Head 2 2 := offer older newer
def reduced : Sub Tower.Head 2 2 := offer equivalentKey newer

theorem pointwise (i : Fin 2) : converts (offered i) (reduced i) := by
  have either : i = 0 ∨ i = 1 := by omega
  rcases either with rfl|rfl
  · exact .refl _
  exact .symm _ _ (.rel _ _ (.betaSigmaFst older newer))

/-- The contexts agree pointwise in conversion. A single syntactic
    key test nevertheless returns different semantic values. -/
theorem observable_input :
    FormationSensitive.CtxMor common.rules NativeExamples.context ctx.raw offered ∧
    FormationSensitive.CtxMor common.rules NativeExamples.context ctx.raw reduced ∧
    ¬ List.Forall₂ (sameValue ctx response)
      (reply (experiment 0) offered (false,{older}))
      (reply (experiment 0) reduced (false,{older})) := by
  refine ⟨offer_typed _ (.var 1) (.var 0),offer_typed _ key_ground (.var 0),?_⟩
  rw [experiment_direct,experiment_direct,List.forall₂_cons]
  intro shared
  have share : converts (payload offered true) (payload reduced false) :=
    reflected ctx shared.1.2.2
  have bad : converts older newer := proof_pair.mp
    (.trans _ _ _ (.symm _ _ (reduction offered true))
      (.trans _ _ _ share (reduction reduced false)))
  exact distinct (.symm _ _ bad)

theorem visible : detectable ctx b := (detectable_iff ..).mpr available

end Controls

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerVisibility
