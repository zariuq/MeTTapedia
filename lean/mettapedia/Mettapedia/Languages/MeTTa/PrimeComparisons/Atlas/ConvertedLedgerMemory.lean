module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.TypedLedgerMemory
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeLambdaConservativity

/-!
# Do semantic answers need fewer ledger distinctions?

A dependent answer is compared through the existing quotient model, at its
admitted annotation. A probe that uses a duplicate fallback can separate
raw answers while failing semantically. Two nonconvertible ground terms in
the context suffice to recover the full bounded ledger invariant.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ConvertedLedgerMemory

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

variable {m : ℕ}

abbrev converts (x y : Tower.Tm m) :=
  Conv common.rules.headEq x y common.rules.computation

theorem distinct : ¬ converts newer older := fun h =>
  separate_names ((OpaqueRelatorExtension.conversion_iff HOLNativeRelatorCompatibility.opacity).mp h)

def withProof (x : Tower.Tm m) : Tower.Tm m := .pair x (.refl x)

theorem proof_pair {x y : Tower.Tm m} :
    converts (withProof x) (withProof y) ↔ converts x y := by
  refine ⟨fun h => ?_,fun h => Conv.congPair h (Conv.mapCompatible Tm.refl (fun e => .congRefl e) h)⟩
  exact .trans _ _ _ (.symm _ _ (.rel _ _ (.betaSigmaFst x (.refl x))))
    (.trans _ _ _ (Conv.mapCompatible Tm.fst (fun e => .congFst e) h)
      (.rel _ _ (.betaSigmaFst y (.refl y))))

def selected (σ : Sub Tower.Head 2 m) (b : Bool) := if b then σ 1 else σ 0

theorem reduction (σ : Sub Tower.Head 2 m) (b : Bool) :
    converts (payload σ b) (withProof (selected σ b)) := by
  cases b
  · exact proof_pair.mpr (.rel _ _ (.betaSigmaSnd _ _))
  exact proof_pair.mpr (.rel _ _ (.betaSigmaFst _ _))

theorem payload_iff (σ : Sub Tower.Head 2 m) (i j : Bool) :
    converts (payload σ i) (payload σ j) ↔ i = j ∨ converts (σ 1) (σ 0) := by
  have eq : converts (payload σ i) (payload σ j) ↔ converts (selected σ i) (selected σ j) := by
    rw [← proof_pair (x := selected σ i) (y := selected σ j)]
    exact ⟨fun h => .trans _ _ _ (.symm _ _ (reduction σ i)) (.trans _ _ _ h (reduction σ j)),
      fun h => .trans _ _ _ (reduction σ i) (.trans _ _ _ h (.symm _ _ (reduction σ j)))⟩
  rw [eq]
  cases i <;> cases j
  · exact iff_of_true (.refl _) (.inl rfl)
  · exact ⟨fun h => .inr (.symm _ _ h),fun h => .symm _ _ (h.resolve_left (by decide))⟩
  · exact ⟨fun h => .inr h,fun h => h.resolve_left (by decide)⟩
  exact iff_of_true (.refl _) (.inl rfl)

theorem duplicate (x : Tower.Tm m) :
    payload (fun _ => x) true ≠ payload (fun _ => x) false ∧
    converts (payload (fun _ => x) true) (payload (fun _ => x) false) :=
  ⟨fun eq => (by decide : true ≠ false) (payload_inj _ eq), (payload_iff ..).mpr (.inr (.refl _))⟩

open FormationSensitiveContextual
open SharedJudgmentQuotientInterpretation (data)
variable (Δ : SharedJudgmentInterpretation.Context common m)

/-- These are the semantic values in the admitted dependent interpretation,
    not equivalence classes of Booleans or projections chosen for the test. -/
def jointValue (A x y : Tower.Tm m) :=
  ∃ a, (data common).ty Δ A a ∧
    ∃ v, (data common).term Δ x A a v ∧ (data common).term Δ y A a v

theorem reflected {A x y : Tower.Tm m} (h : jointValue Δ A x y) : converts x y := by
  obtain ⟨_,_,_,⟨_,_,u,eu,_,hu⟩,⟨_,_,v,ev,_,hv⟩⟩ := h
  subst x y
  exact ((QTerm.mk_eq_iff u v).mp (hu.trans hv.symm)).2

theorem represented {A x y : Tower.Tm m}
    (first : FormationSensitive.Judgment common.rules Δ.raw x A)
    (second : FormationSensitive.Judgment common.rules Δ.raw y A)
    (eq : converts x y) : jointValue Δ A x y := by
  obtain ⟨a,ok,v,meaning⟩ :=
    SharedJudgmentQuotientInterpretation.admitted_total _ Δ x A first
  exact ⟨a,ok,v,meaning,(SharedJudgmentQuotientInterpretation.term_conversion_invariant _
    Δ A ⟨x,first⟩ ⟨y,second⟩ a v eq).mp meaning⟩

abbrev Letter (m : ℕ) := BranchTrace × Tower.Tm m × List ℕ

def sameValue (A : Tower.Tm m) (x y : Letter m) :=
  x.1 = y.1 ∧ x.2.2 = y.2.2 ∧ jointValue Δ A x.2.1 y.2.1

variable (b : ℕ) (s t : ServiceState m)

def indistinguishable := ∀ {n : ℕ} {Γ : Tower.Ctx n} {A : Tower.Tm n}
    (p : Code Tower.Head ServiceOp n) (σ : Sub Tower.Head n m),
    Judgment common.rules serviceSignature Γ p A →
    FormationSensitive.CtxMor common.rules Γ Δ.raw σ → charge price p ≤ b →
    List.Forall₂ (sameValue Δ (subst σ A))
      ((p.worlds servicePrimitive σ s []).map Budget.record)
      ((p.worlds servicePrimitive σ t []).map Budget.record)

theorem forget (h : Same Δ b s t) : indistinguishable Δ b s t := by
  intro n Γ A p σ admitted typed fits
  rw [← h p σ admitted typed fits,List.forall₂_same]
  intro z mem
  obtain ⟨w,out,rfl⟩ := List.mem_map.mp mem
  have judge := ImplementationStudy.qualified_interpretation _
    (service_qualified_common m) admitted Δ.formed typed (state := s) (branch := [])
    (output := w) (by rw [ImplementationStudy.qualified_worlds _ (service_qualified_common m)]; exact out)
  exact ⟨rfl,rfl,represented Δ judge judge (.refl _)⟩

def offer (x y : Tower.Tm m) : Sub Tower.Head 2 m := fun i => if i = 1 then x else y

theorem offer_typed {x y : Tower.Tm m} (keyOK : Ground Δ x) (fallbackOK : Ground Δ y) :
    FormationSensitive.CtxMor common.rules NativeExamples.context Δ.raw (offer x y) := by
  intro i
  have split : i = 0 ∨ i = 1 := by omega
  rcases split with rfl|rfl
  · exact fallbackOK
  exact keyOK

theorem test (h : indistinguishable Δ b s t) {x y : Tower.Tm m}
    (keyOK : Ground Δ x) (fallbackOK : Ground Δ y) (separate : ¬ converts x y)
    (k : ℕ) (fits : k ≤ b) :
    (k < s.2.count x ↔ k < t.2.count x) ∧ s.1 = t.1 := by
  let σ := offer x y
  have result := h (experiment k) σ (experiment_typed k)
    (offer_typed Δ keyOK fallbackOK) ((charges k).le.trans fits)
  change List.Forall₂ _ (reply (experiment k) σ s) (reply (experiment k) σ t) at result
  rw [experiment_direct,experiment_direct,List.forall₂_cons] at result
  have conv := reflected Δ result.1.2.2
  have eq := ((payload_iff σ _ _).mp conv).resolve_right separate
  constructor
  · rw [decide_eq_decide] at eq
    exact eq
  have bits := result.1.2.1
  cases h₁ : s.1 <;> cases h₂ : t.1 <;> simp [h₁,h₂] at bits ⊢

def twoChoices := ∃ u v, Ground Δ u ∧ Ground Δ v ∧ ¬ converts u v

/-- Two fixed fallback choices suffice. No decision procedure for
    conversion is needed in the client. -/
theorem recover (choices : twoChoices Δ) (h : indistinguishable Δ b s t) :
    agreement Δ b s t := by
  obtain ⟨u,v,hu,hv,apart⟩ := choices
  intro x ok k le
  have cmp : (k < s.2.count x ↔ k < t.2.count x) ∧ s.1 = t.1 := by
    by_cases one : converts x u
    · exact test Δ b s t h ok hv (fun bad => apart (.trans _ _ _ (.symm _ _ one) bad)) k le
    exact test Δ b s t h ok hu one k le
  rw [experiment_direct,experiment_direct,cmp.2,decide_eq_decide.mpr cmp.1]

theorem precise (choices : twoChoices Δ) (left : admissible Δ s) (right : admissible Δ t) :
    indistinguishable Δ b s t ↔ compressed b s = compressed b t := by
  have existsGround : ∃ x, Ground Δ x := by
    obtain ⟨u,_,ok,_⟩ := choices
    exact ⟨u,ok⟩
  exact ⟨fun h => necessary Δ b s t existsGround left right (recover Δ b s t choices h),
    fun eq => forget Δ b s t (sufficient Δ b s t eq)⟩

theorem available : twoChoices ctx := ⟨newer,older,.var 0,.var 1,distinct⟩

open TypedLedgerMemory.Controls (copies ok)

theorem one_more :
    indistinguishable ctx b (copies (b+1)) (copies (b+2)) ∧
    ¬ indistinguishable ctx (b+1) (copies (b+1)) (copies (b+2)) := by
  obtain ⟨same,diff⟩ := TypedLedgerMemory.Controls.one_more b
  refine ⟨forget _ _ _ _ same,fun bad => diff ?_⟩
  exact sufficient _ _ _ _ ((precise _ _ _ _ available (ok _) (ok _)).mp bad)

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.ConvertedLedgerMemory
