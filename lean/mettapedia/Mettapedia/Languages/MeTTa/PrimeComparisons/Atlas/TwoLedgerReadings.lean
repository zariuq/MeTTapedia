module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.GroundTransport
public import Mettapedia.TypeTheory.BubbleQuestionLedger

/-!
# One stock of commitments, two independently defined experiments

A stock is a finite multiset of labels with arbitrary multiplicities.
In one reading a label supplies a pair of private symbols. In the other
it supplies an admitted open ground term in a fixed context. Compare
logical entailment after edits with the output of a typed program after
withdrawals. Neither operation calls the other.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.TwoLedgerReadings

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation ScopedComputation
open NativeExamples
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeIndexedFamilies
open Mettapedia.Languages.MeTTa.PrimeCandidates SharedJudgmentFragment
open Mettapedia.Logic.WorldModel Mettapedia.Logic.TheoryModel
open Mettapedia.TypeTheory
open LedgerService LedgerBudget LedgerPublication TypedLedgerMemory ConvertedLedgerMemory
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

abbrev Stock := Multiset ℕ

variable {m : ℕ}

structure Alphabet (Δ : SharedJudgmentInterpretation.Context common m) where
  name : ℕ → Tower.Tm m
  typed : ∀ i, Ground Δ (name i)
  different : Function.Injective name
  absent : Tower.Tm m
  typedAbsent : Ground Δ absent
  contrast : ∀ i, ¬ converts (name i) absent

variable {Δ : SharedJudgmentInterpretation.Context common m} (a : Alphabet Δ)

def state (x : Stock) : ServiceState m := (false,x.map a.name)

theorem legal (x : Stock) : admissible Δ (state a x) := by
  intro t h
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
  exact a.typed i

theorem copies (x : Stock) (i : ℕ) :
    (state a x).2.count (a.name i) = x.count i :=
  Multiset.count_map_eq_count' a.name x a.different i

def submitted (i : ℕ) := offer (a.name i) a.absent

theorem submission (i : ℕ) :
    FormationSensitive.CtxMor common.rules context Δ.raw (submitted a i) :=
  offer_typed Δ (a.typed i) a.typedAbsent

def letters (x : Stock) (i k : ℕ) :=
  reply (experiment k) (submitted a i) (state a x)

def selected (x : Stock) (i k : ℕ) :=
  (letters a x i k).any fun w => decide (w.2.1 = payload (submitted a i) true)

theorem direct (x : Stock) (i k : ℕ) :
    letters a x i k = [([],payload (submitted a i) (decide (k < x.count i)),[40])] := by
  rw [letters,experiment_direct]
  have e : submitted a i 1 = a.name i := rfl
  rw [e,copies]
  rfl

theorem selected_iff (x : Stock) (i k : ℕ) : selected a x i k = true ↔ k < x.count i := by
  simp [selected,direct,(payload_inj (submitted a i)).eq_iff]

open scoped Classical

def tested (x : Stock) (i k : ℕ) :=
  Entails BubbleWeakness.strictSat (CommitmentLedger.support
    (LedgerWithdrawal.run (BubbleQuestionLedger.experiment i k)
      (BubbleQuestionLedger.ledger x))) BubbleCatalogueCapacity.question

theorem agrees (x : Stock) (i k : ℕ) : selected a x i k = true ↔ tested x i k :=
  (selected_iff ..).trans (BubbleQuestionLedger.experiment_iff ..).symm

def represents (x : Stock) (i k : ℕ) :=
  ∃ w ∈ letters a x i k, jointValue Δ (subst (submitted a i) response) w.2.1
    (payload (submitted a i) true)

theorem legal_letter (x : Stock) (i k : ℕ) :
    FormationSensitive.Judgment common.rules Δ.raw
      (payload (submitted a i) (decide (k < x.count i))) (subst (submitted a i) response) := by
  have found : ([],payload (submitted a i) (decide (k < x.count i)),[40]) ∈ letters a x i k :=
    by rw [direct]; exact List.mem_singleton_self _
  obtain ⟨w,member,out⟩ := List.mem_map.mp found
  have judged := (experiment_typed k).typing.worlds_preserve (submission a i)
    (LedgerVisibility.preserves Δ) member
  have code := congrArg (fun z : Letter m => z.2.1) out
  change w.answer = payload (submitted a i) (decide (k < x.count i)) at code
  rw [← code]
  exact ⟨Δ.formed,judged⟩

theorem semantic (x : Stock) (i k : ℕ) : represents a x i k ↔ tested x i k := by
  rw [represents,direct]
  have ok := legal_letter a {i} i 0
  have yes : decide (0 < Multiset.count i ({i} : Stock)) = true := by simp
  rw [yes] at ok
  have apart : ¬ converts (submitted a i 1) (submitted a i 0) := a.contrast i
  constructor
  · rintro ⟨_,mem,value⟩
    rw [List.mem_singleton] at mem
    subst mem
    have e := ((payload_iff _ _ _).mp (reflected Δ value)).resolve_right apart
    exact (BubbleQuestionLedger.experiment_iff ..).mpr (of_decide_eq_true e)
  intro h
  have proof := decide_eq_true ((BubbleQuestionLedger.experiment_iff ..).mp h)
  rw [proof]
  exact ⟨_,List.mem_singleton_self _,represented Δ ok ok (.refl _)⟩

/-- Agreement after *all* legal edits, not just the two bridges. -/
def logical (b : ℕ) (x y : Stock) :=
  QuestionLedger.within BubbleWeakness.strictSat BubbleCatalogueCapacity.question
    (Set.range BubbleQuestionLedger.fact) b (BubbleQuestionLedger.ledger x)
      (BubbleQuestionLedger.ledger y)

theorem code_iff (b : ℕ) (x y : Stock) :
    compressed b (state a x) = compressed b (state a y) ↔
      QuestionLedger.capped b x = QuestionLedger.capped b y := by
  change ((false,SaturatedLedger.clip b (state a x).2) =
    (false,SaturatedLedger.clip b (state a y).2)) ↔ _
  rw [Prod.mk.injEq,eq_self,true_and,SaturatedLedger.clip_eq_iff]
  constructor
  · intro eq
    funext i
    simpa only [QuestionLedger.capped,copies] using congrFun eq (a.name i)
  intro eq
  funext t
  by_cases inside : t ∈ Set.range a.name
  · obtain ⟨i,rfl⟩ := inside
    rw [QuestionLedger.capped,QuestionLedger.capped,copies,copies]
    exact congrFun eq i
  have none (w : Stock) : t ∉ (state a w).2 := by
    intro mem
    obtain ⟨j,_,e⟩ := Multiset.mem_map.mp mem
    exact inside ⟨_,e⟩
  rw [QuestionLedger.capped,QuestionLedger.capped,Multiset.count_eq_zero.mpr (none x),
    Multiset.count_eq_zero.mpr (none y)]

theorem full (b : ℕ) (x y : Stock) :
    Same Δ b (state a x) (state a y) ↔ logical b x y := by
  rw [exact_memory _ _ _ _ ⟨_,a.typedAbsent⟩ (legal a x) (legal a y),code_iff,logical]
  exact (BubbleQuestionLedger.sharp_cap b x y).symm

theorem interpreted (b : ℕ) (x y : Stock) :
    indistinguishable Δ b (state a x) (state a y) ↔ logical b x y := by
  rw [precise _ _ _ _ ⟨_,_,a.typed 0,a.typedAbsent,a.contrast 0⟩ (legal a x) (legal a y),code_iff,logical]
  exact (BubbleQuestionLedger.sharp_cap b x y).symm

namespace Controls

/-- Distinct syntax in just two bound ground variables. The address
    spelling is observable to a literal read, even when convertibility
    identifies every member of this sequence with its first member. -/
def keyCode : ℕ → Tower.Tm 2
  | 0 => older
  | n+1 => LedgerConversion.projected (keyCode n) newer

theorem formed (i : ℕ) : Ground ctx (keyCode i) := by
  induction i with
  | zero => exact .var 1
  | succ i ih => exact LedgerConversion.projected_typed ctx ih (.var 0)

theorem spelled : Function.Injective keyCode := by
  intro i
  induction i with
  | zero =>
    intro j h
    cases j with
    | zero => rfl
    | succ j => cases h
  | succ i ih =>
    intro j h
    cases j with
    | zero => cases h
    | succ j => exact congrArg Nat.succ (ih (Tm.pair.inj (Tm.fst.inj h)).1)

theorem coincident (i : ℕ) : converts (keyCode i) older := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact .trans _ _ _ (.rel _ _ (.betaSigmaFst (keyCode i) newer)) ih

def names : Alphabet ctx where
  name := keyCode
  typed := formed
  different := spelled
  absent := newer
  typedAbsent := .var 0
  contrast i eq := distinct (.trans _ _ _ (.symm _ _ eq) (coincident i))

theorem duplicate (i : ℕ) :
    represents names {i,i} i 1 ∧ ¬ represents names {i} i 1 := by
  rw [semantic,semantic,tested,BubbleQuestionLedger.experiment_iff,tested,
    BubbleQuestionLedger.experiment_iff]
  simp

def byValue (x : Stock) := x.map (fun i => ConversionKeys.address (keyCode i))

theorem value_iff (x y : Stock) : byValue x = byValue y ↔ x.card = y.card := by
  constructor
  · intro eq
    simpa only [byValue,Multiset.card_map] using congrArg Multiset.card eq
  have plain (s : Stock) :
      byValue s = Multiset.replicate s.card (ConversionKeys.address older) := by
    rw [← Multiset.map_const']
    exact Multiset.map_congr rfl fun i _ => ConversionKeys.same.mpr (coincident i)
  intro eq
  rw [plain,plain,eq]

theorem public_separation :
    byValue {0} = byValue {1} ∧
    ¬ indistinguishable ctx 0 (state names {0}) (state names {1}) := by
  refine ⟨(value_iff ..).mpr rfl,?_⟩
  rw [interpreted,logical,BubbleQuestionLedger.sharp_cap]
  intro eq
  have bad := congrFun eq 0
  simp [QuestionLedger.capped] at bad

end Controls

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.TwoLedgerReadings
