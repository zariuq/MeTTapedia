module

public import Mettapedia.Coalgebra.InventoryUpdates
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerCompletion

/-!
# Realizing independent resource machines by completed program records

The interface asks one key question, withdraws, and issues one copy.
A realization preserves the answers to finite probes and both update
actions. The exact criterion is stated on the source machine without
assuming any numerical implementation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.InventoryRealization

open _root_.CategoryTheory Opposite
open Mettapedia.CategoryTheory.ObservationPresheaf
open Mettapedia.Coalgebra StreamFinality ExhaustibleStream
open Mettapedia.Coalgebra.WithdrawalMachine InventoryUpdates
open Mettapedia.Logic.WorldModel LedgerLimit QuestionLedger
open Mettapedia.Languages.MeTTa.PrimeCandidates SharedJudgmentFragment
open TwoLedgerReadings LedgerTrinity LedgerCompletion

variable {m : ℕ} {Δ : SharedJudgmentInterpretation.Context common m}
    (a : Alphabet Δ)

abbrev Process := Limits.limit (records (program a)).toFunctor

noncomputable def ask (z : Process a) (i k : ℕ) :=
  ((present (program a) k (Limits.limit.π (records (program a)).toFunctor (op k) z))
    (request a k i k le_rfl)).any
      (fun w => decide (w.2.1 = TypedLedgerMemory.payload (submitted a i) true))

def entails (z : Limits.limit (records logic).toFunctor) (i k : ℕ) :=
  let now := present logic k (Limits.limit.π (records logic).toFunctor (op k) z)
  ∃ e ∈ now, e.val = Mettapedia.TypeTheory.BubbleQuestionLedger.experiment i k

theorem observable (n : ℕ∞) (k : ℕ) : test n k = true ↔ k < shadow k n := by
  induction n using ENat.recTopCoe with
  | top => simp
  | coe n =>
    rw [test_nat,decide_eq_true_iff,shadow_coe]
    omega

theorem program_answer (z : Process a) (i k : ℕ) :
    ask a z i k = test ((programLimit a z).val i) k := by
  apply Bool.eq_iff_iff.mpr
  rw [observable,at_program,ask]
  obtain ⟨x,eq⟩ := onto (program a) (op k)
    (Limits.limit.π (records (program a)).toFunctor (op k) z)
  rw [← eq,present_mk,computed]
  change TwoLedgerReadings.selected a x i k = true ↔ k < capped k x i
  rw [selected_iff,capped]
  omega

theorem logical_answer (z : Limits.limit (records logic).toFunctor) (i k : ℕ) :
    entails z i k ↔ test ((logicalLimit z).val i) k = true := by
  rw [observable,at_logic]
  obtain ⟨x,eq⟩ := onto logic (op k) (Limits.limit.π (records logic).toFunctor (op k) z)
  unfold entails
  rw [← eq,present_mk,entailed]
  change (∃ e ∈ logic k x, e.val =
    Mettapedia.TypeTheory.BubbleQuestionLedger.experiment i k) ↔ k < capped k x i
  rw [capped]
  constructor
  · rintro ⟨⟨l,_⟩,yes,e⟩
    dsimp only at e
    subst l
    have low := (Mettapedia.TypeTheory.BubbleQuestionLedger.experiment_iff x i k).mp yes
    omega
  intro low
  exact ⟨⟨_,Mettapedia.TypeTheory.BubbleQuestionLedger.can_probe i k,
    (Mettapedia.TypeTheory.BubbleQuestionLedger.experiment_cost i k).le⟩,
    (Mettapedia.TypeTheory.BubbleQuestionLedger.experiment_iff x i k).mpr (by omega),rfl⟩

theorem shared_answer (z : Process a) (i k : ℕ) :
    ask a z i k = true ↔ entails (logicalLimit.symm (programLimit a z)) i k := by
  rw [logical_answer,program_answer,Equiv.apply_symm_apply]

def push (probe : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => probe n

theorem pay_test (z : ℕ → ℕ∞) (j i k : ℕ) :
    test (pay j z i) k = if i = j then test (z i) (k+1) else test (z i) k := by
  by_cases same : i = j
  · subst i
    simp only [pay,Function.update_self,test_next,ite_true]
  simp [pay,same]

theorem add_test (z : ℕ → ℕ∞) (j i k : ℕ) :
    test (inc j z i) k = if i = j then push (test (z i)) k else test (z i) k := by
  by_cases same : i = j
  · subst i
    rw [ite_eq_left rfl]
    cases k with
    | zero => exact present_inc _ _
    | succ k =>
      change test _ (k+1) = test _ k
      rw [← test_next]
      have back := congrFun (pay_inc j z) j
      rw [pay,Function.update_self] at back
      rw [back]
  simp [inc,same]

variable {W : Type*} (has : W → ℕ → Bool) (take put : ℕ → W → W)

/-- The contract mentions only the presence bit and the effects
    of issuing and withdrawing one copy on future tests. -/
def realizes (f : W → Process a) :=
  (∀ x i, ask a (f x) i 0 = has x i) ∧
  (∀ j x i k, ask a (f (take j x)) i k =
    if i = j then ask a (f x) i (k+1) else ask a (f x) i k) ∧
  (∀ j x i k, ask a (f (put j x)) i k =
    if i = j then push (ask a (f x) i) k else ask a (f x) i k)

noncomputable def counts (f : W → Process a) (x : W) := (programLimit a (f x)).val

theorem coded (f : W → Process a) :
    realizes a has take put f ↔
      represents has take (counts a f) ∧ ∀ j x, counts a f (put j x) = inc j (counts a f x) := by
  have cmp (x : W) (i : ℕ) : ask a (f x) i = test (counts a f x i) :=
    funext (program_answer a (f x) i)
  simp only [realizes,cmp,← pay_test,← add_test]
  constructor
  · rintro ⟨hit,took,added⟩
    exact ⟨⟨hit,fun j x => funext fun i => test_ext (took j x i)⟩,
      fun j x => funext fun i => test_ext (added j x i)⟩
  rintro ⟨⟨hit,took⟩,added⟩
  exact ⟨hit,fun j x _ _ => by rw [took],fun j x _ _ => by rw [added]⟩

def boundedNames := ∀ x, {i | has x i = true}.Finite

theorem support {f : W → ℕ → ℕ∞} (h : represents has take f) (x : W) :
    Function.support (f x) = {i | has x i = true} := by
  ext i
  rw [Function.mem_support,Set.mem_ofPred,← h.1]
  rw [observable,← Nat.ne_zero_iff_zero_lt,nonzero]

theorem criterion :
    (∃! f, realizes a has take put f) ↔
      boundedNames has ∧ durable has take ∧ independent has take ∧
        visible has put ∧ undo has take put := by
  constructor
  · rintro ⟨f,ok,_⟩
    obtain ⟨h,add⟩ := (coded ..).mp ok
    refine ⟨?_,(necessary h).1,(necessary h).2,(insert_iff _ h).mp add⟩
    intro x
    rw [← support has take h x]
    exact (programLimit a (f x)).property
  rintro ⟨finite,laws⟩
  obtain ⟨f,⟨h,add⟩,unique⟩ :=
    (InventoryUpdates.final (has := has) (take := take) put).mpr laws
  have small (x : W) : (Function.support (f x)).Finite := (support _ _ h x).symm ▸ finite x
  let build (x : W) := (programLimit a).symm ⟨f x,small x⟩
  have recover : counts a build = f := by
    funext x
    simp [counts,build]
  refine ⟨build,(coded ..).mpr (by rw [recover]; exact ⟨h,add⟩),?_⟩
  intro g ok
  have agrees : counts a g = counts a build :=
    (unique _ ((coded ..).mp ok)).trans recover.symm
  exact funext fun x => (programLimit a).injective (Subtype.ext (congrFun agrees x))

theorem existence :
    (∃ f, realizes a has take put f) ↔
      boundedNames has ∧ durable has take ∧ independent has take ∧
        visible has put ∧ undo has take put := by
  constructor
  · rintro ⟨f,ok⟩
    obtain ⟨h,add⟩ := (coded ..).mp ok
    refine ⟨?_,(necessary h).1,(necessary h).2,(insert_iff _ h).mp add⟩
    intro x
    rw [← support has take h x]
    exact (programLimit a (f x)).property
  exact fun laws => ((criterion ..).mpr laws).exists

theorem all_experiments {f : W → Process a} (impl : realizes a has take put f) (x y : W) :
    f x = f y ↔
      ∀ commands i, has (run take put commands x) i = has (run take put commands y) i := by
  obtain ⟨h,add⟩ := (coded ..).mp impl
  obtain ⟨now,later⟩ := (insert_iff _ h).mp add
  constructor
  · intro eq commands i
    have same : counts a f x = counts a f y := by unfold counts; rw [eq]
    rw [← h.1,← h.1,mixed put h now later,mixed put h now later,same]
  intro all
  have takeOnly (w : List ℕ) (s : W) :
      after take w s = run take put (w.map Command.withdraw) s := by
    induction w generalizing s with
    | nil => rfl
    | cons i w ih => exact ih _
  apply (programLimit a).injective
  apply Subtype.ext
  apply (future_iff _ _ h x y).mpr
  intro w i
  rw [takeOnly,takeOnly,all]

namespace Controls

open InventoryUpdates.Controls

theorem multiset :
    ∃! f, realizes a (seen ℕ) (remove ℕ) (append ℕ) f := by
  apply (criterion ..).mpr
  have obs := necessary (finite_counts ℕ)
  refine ⟨?_,obs.1,obs.2,finite_add ℕ⟩
  intro L
  exact L.toFinset.finite_toSet.subset fun i yes => Multiset.mem_toFinset.mpr
    (of_decide_eq_true yes)

theorem no_overwrite :
    ¬ ∃ f, realizes a (seen ℕ) (remove ℕ) (overwrite ℕ) f := by
  intro impl
  exact (controls ℕ 0).2.1 ((existence ..).mp impl).2.2.2.2

end Controls

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.InventoryRealization
