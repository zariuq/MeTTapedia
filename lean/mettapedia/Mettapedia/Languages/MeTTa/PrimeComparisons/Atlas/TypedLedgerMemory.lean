module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerBudget

/-!
# Exact memory for a typed community of ledger clients

Clients use two open ground variables in the retained language.
Their environments can instantiate the variables by any ground terms
of a fixed formed context. The store contains only such terms.
Even clients returning a dependent pair suffice for the lower bound.
The public record exposes branch, raw answer and intents, never the store.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.TypedLedgerMemory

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

def pull : ℕ → Source
  | 0 => .returnValue keyTerm
  | k+1 => .sequence (pull k) (.call (.inr .withdraw) (.var 0))

def lookup (k : ℕ) : Source :=
  .sequence (pull k) (.call (.inr .read) (.pair (.var 0) (.var 1)))

def experiment (k : ℕ) : Source := .sequenceSigma (lookup k) (body.relabel Sum.inl)

theorem pull_typed (k : ℕ) : Typing Tower.rules serviceSignature context (pull k) ground := by
  induction k with
  | zero => exact .returnValue (.var 1)
  | succ k ih =>
    exact .sequence (.headType .legacyGround) (.sort Tower.zero)
      (.headType .legacyGround) (.sort Tower.zero)
      ih (.call (formation .withdraw) (.var 0))

theorem lookup_typed (k : ℕ) :
    Typing Tower.rules serviceSignature context (lookup k) ground := by
  have pairFormed : FormationSensitive.Typing Tower.rules (.snoc context ground)
      (.sigma ground ground) (.head (.sort (.max Tower.zero Tower.zero))) :=
    .sigmaForm (.headType .legacyGround) (.sort Tower.zero)
      (.headType .legacyGround) (.sort Tower.zero) (.sorts Tower.zero Tower.zero)
  exact .sequence (.headType .legacyGround) (.sort Tower.zero)
    (.headType .legacyGround) (.sort Tower.zero) (pull_typed k)
    (.call (formation .read)
      (.pairIntro pairFormed (.sort _) (.var 0) (.var 1)))

theorem experiment_typed (k : ℕ) :
    Judgment common.rules serviceSignature context (experiment k) response := by
  have base : Judgment Tower.rules serviceSignature context (experiment k) response :=
    ⟨context_formed,.sequenceSigma sigma_formed (.sort _) (lookup_typed k)
      (old_typing_iff.mpr body_typing)⟩
  exact (base.includeSignature IntrinsicRelator.rawSignature).includeSignature common.declarations

theorem charges (k : ℕ) : charge price (experiment k) = k := by
  have last : charge price (pull k) = k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pull,charge,ih]; rfl
  change charge price (pull k) + 0 + 0 = k
  exact last

variable {m : ℕ}

open Mettapedia.Logic.WorldModel.LedgerWithdrawal (withdrawList count_run_withdrawList)

/-- The residual is the same ledger as in the withdrawal semantics. -/
def residual (k : ℕ) (x : Tower.Tm m) (L : Multiset (Tower.Tm m)) :=
  LedgerWithdrawal.run (withdrawList (List.replicate k x)) L

theorem residual_succ (k : ℕ) (x : Tower.Tm m) (L : Multiset (Tower.Tm m)) :
    residual (k+1) x L = (residual k x L).erase x := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih => exact ih (L.erase x)

theorem pull_direct (σ : Sub Tower.Head 2 m) (s : ServiceState m) (k : ℕ) (path : BranchTrace) :
    (pull k).worlds servicePrimitive σ s path =
      [⟨path,σ 1,(s.1,residual k (σ 1) s.2),[]⟩] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pull,Code.worlds,ih,residual_succ]
    rfl

def payload (σ : Sub Tower.Head 2 m) (present : Bool) : Tower.Tm m :=
  let u := Tm.pair (σ 1) (σ 0)
  let a := if present then u.fst else u.snd
  .pair a (.refl a)

abbrev reply (p : Source) (σ : Sub Tower.Head 2 m) (s : ServiceState m) :=
  (p.worlds servicePrimitive σ s []).map Budget.record

theorem experiment_direct (σ : Sub Tower.Head 2 m) (s : ServiceState m) (k : ℕ) :
    reply (experiment k) σ s =
      [([],payload σ (decide (k < s.2.count (σ 1))),[if s.1 then 30 else 40])] := by
  let L := residual k (σ 1) s.2
  have present : σ 1 ∈ L ↔ k < s.2.count (σ 1) := by
    rw [← Multiset.count_pos]
    unfold L residual
    rw [count_run_withdrawList]
    simp
  rw [reply,experiment,Code.worlds,lookup,Code.worlds,pull_direct]
  let a := readAnswer L (Tm.pair (σ 1) (σ 0))
  change [([],Tm.pair a (.refl a),[if s.1 then 30 else 40])] = _
  by_cases h : k < s.2.count (σ 1) <;> simp [a,readAnswer,key,payload,present,h]

theorem payload_inj (σ : Sub Tower.Head 2 m) : Function.Injective (payload σ) := by
  intro i j
  cases i <;> cases j <;> simp [payload]

variable (Δ : SharedJudgmentInterpretation.Context common m)
    (b : ℕ) (s t : ServiceState m)

abbrev Ground (x : Tower.Tm m) := FormationSensitive.Typing common.rules Δ.raw x ground

def admissible := ∀ x ∈ s.2, Ground Δ x

def Same := ∀ {n : ℕ} {Γ : Tower.Ctx n} {A : Tower.Tm n}
    (p : Code Tower.Head ServiceOp n) (σ : Sub Tower.Head n m),
    Judgment common.rules serviceSignature Γ p A →
    FormationSensitive.CtxMor common.rules Γ Δ.raw σ → charge price p ≤ b →
    (p.worlds servicePrimitive σ s []).map Budget.record =
      (p.worlds servicePrimitive σ t []).map Budget.record

def agreement := ∀ x, Ground Δ x → ∀ k ≤ b,
  reply (experiment k) (fun _ => x) s = reply (experiment k) (fun _ => x) t

theorem sufficient (eq : compressed b s = compressed b t) : Same Δ b s t := by
  intro _ _ _ p σ _ _ fits
  exact same_public b p σ s [] fits t eq

theorem tests (h : Same Δ b s t) : agreement Δ b s t := by
  intro x ok k le
  refine h (experiment k) (fun _ => x) (experiment_typed k) ?_ ((charges k).le.trans le)
  intro i
  have split : i = 0 ∨ i = 1 := by omega
  rcases split with rfl|rfl <;> exact ok

theorem probes (h : agreement Δ b s t) (x : Tower.Tm m) (ok : Ground Δ x)
    (k : ℕ) (fits : k ≤ b) :
    (k < s.2.count x ↔ k < t.2.count x) ∧ s.1 = t.1 := by
  have eq := h x ok k fits
  rw [experiment_direct,experiment_direct] at eq
  simp only [List.cons.injEq,Prod.mk.injEq,true_and,and_true] at eq
  have answers := payload_inj _ eq.1
  constructor
  · simpa using answers
  have bits := eq.2
  cases h₁ : s.1 <;> cases h₂ : t.1 <;> simp [h₁,h₂] at bits ⊢

theorem necessary (available : ∃ x, Ground Δ x)
    (left : admissible Δ s) (right : admissible Δ t) (h : agreement Δ b s t) :
    compressed b s = compressed b t := by
  obtain ⟨w,ok⟩ := available
  refine Prod.ext (probes Δ b s t h w ok 0 (Nat.zero_le _)).2 ?_
  change clip b s.2 = clip b t.2
  rw [clip_eq_iff]
  funext x
  by_cases good : Ground Δ x
  · have cut := probes Δ b s t h x good
    have threshold (k : ℕ) (u : k ≤ b) := (cut k u).1
    unfold QuestionLedger.capped
    have check := threshold (min (s.2.count x) b) (by omega)
    have check' := threshold (min (t.2.count x) b) (by omega)
    omega
  have l : x ∉ s.2 := fun m => good (left x m)
  have r : x ∉ t.2 := fun m => good (right x m)
  rw [QuestionLedger.capped,QuestionLedger.capped,
    Multiset.count_eq_zero.mpr l,Multiset.count_eq_zero.mpr r]

/-- Every public observation by a typed bounded client can be tested
    for equivalence using just the indicated two-variable family. -/
theorem exact_memory (available : ∃ x, Ground Δ x)
    (left : admissible Δ s) (right : admissible Δ t) :
    Same Δ b s t ↔ compressed b s = compressed b t :=
  ⟨fun h => necessary Δ b s t available left right (tests Δ b s t h),sufficient Δ b s t⟩

theorem single_family (available : ∃ x, Ground Δ x)
    (left : admissible Δ s) (right : admissible Δ t) :
    Same Δ b s t ↔ agreement Δ b s t :=
  ⟨tests Δ b s t,fun h => sufficient Δ b s t (necessary Δ b s t available left right h)⟩

namespace Controls

def copies (n : ℕ) : ServiceState 2 := (false, Multiset.replicate n older)

theorem older_typed : Ground ctx older := .var 1

theorem ok (n : ℕ) : admissible ctx (copies n) := by
  intro x mem
  rw [((Multiset.mem_replicate.mp mem).2)]
  exact older_typed

theorem copies_iff (b i j : ℕ) :
    Same ctx b (copies i) (copies j) ↔ min i (b+1) = min j (b+1) := by
  rw [exact_memory _ _ _ _ ⟨_,older_typed⟩ (ok _) (ok _)]
  simp only [compressed,copies,Prod.mk.injEq,true_and,clip_eq_iff]
  constructor
  · intro h
    simpa only [QuestionLedger.capped,Multiset.count_replicate_self] using congrFun h older
  intro h
  funext x
  rw [QuestionLedger.capped,QuestionLedger.capped,Multiset.count_replicate,Multiset.count_replicate]
  split <;> first | exact h | rfl

theorem one_more (b : ℕ) :
    Same ctx b (copies (b+1)) (copies (b+2)) ∧
    ¬ Same ctx (b+1) (copies (b+1)) (copies (b+2)) := by
  rw [copies_iff,copies_iff]
  omega

end Controls

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.TypedLedgerMemory
