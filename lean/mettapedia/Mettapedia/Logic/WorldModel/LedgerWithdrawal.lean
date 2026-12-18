module

public import Mettapedia.Logic.WorldModel.CommitmentLedger
public import Mettapedia.Logic.TheoryModel.Withdrawal

/-!
# Withdrawing single copies from a ledger: the exact memory

Fix a satisfaction relation and the sentences whose copies may be withdrawn (`K`).  A ledger of
declared sentences may receive any addition and lose one copy of a withdrawable sentence at a time
(`Edit`, `Edit.Permitted`).  Two ledgers are equivalent when every permitted sequence of edits leaves
them with the same models (`SameUnderEdits`); the models determine every answer of the world model of
the satisfaction relation.

* **The exact memory** (`key`, `key_eq_iff`): the models of the permanent part, as in
  `TheoryModel.Withdrawal`, together with the number of copies of each withdrawable sentence that the
  permanent part does not entail (`copies`).  Equal keys give equal models after every permitted
  sequence of edits (`key_run`, `models_support`), and different keys are separated by one: withdraw
  every withdrawable copy to expose the permanent part, or withdraw exactly as many copies of one
  sentence as the smaller ledger holds.
* **It refines the set-valued memory** (`key_support`): forgetting how many copies remain gives
  `TheoryModel.Withdrawal.key` of the support.
* **Not more** (`Control.entailed_count_unobserved`): the count of a withdrawable sentence that the
  permanent part entails is never observed, so the count vector of all withdrawable sentences is not
  minimal.
* **The exact memory within a budget** (`boundedView`, `sameWithin_iff`): under at most `b`
  withdrawals, two ledgers agree exactly when, for every structure, they agree on whether it satisfies
  the permanent part with at most `b` violated withdrawable copies, and if so on which copies it
  violates (`violated`).  A structure violating a permanent sentence is masked for good, and additions
  never reveal a structure sooner.
* **Counts saturate at `b + 1`** (`same_within_of_counts`, `Control.cap_is_budget_plus_one`,
  `Control.bounded_withdrawals_coarsen`): ledgers differing only in the copies of one sentence, both
  above `b`, are never told apart; within one withdrawal, one and two copies of an open sentence are
  told apart, and two and three are not, though the unbounded key separates them.

Scope: additions are arbitrary ledgers, withdrawals unbounded in number, and the observation is the
model class.  A smaller language of questions would coarsen the memory further.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.LedgerWithdrawal

open Set
open Mettapedia.Logic.TheoryModel
open Mettapedia.Logic.WorldModel.CommitmentLedger
open Mettapedia.Logic.TheoryModel.Withdrawal (permanent undetermined)

universe uStr uSent

/-- An edit of a ledger: an addition, or the withdrawal of one copy of a sentence. -/
inductive Edit (Sent : Type uSent) where
  | add (more : Multiset Sent)
  | withdraw (sentence : Sent)

variable {Str : Type uStr} {Sent : Type uSent} [DecidableEq Sent]

/-- Applying an edit. -/
def Edit.apply : Edit Sent → Multiset Sent → Multiset Sent
  | .add more, ledger => ledger + more
  | .withdraw sentence, ledger => ledger.erase sentence

/-- Additions are always permitted; withdrawals only of withdrawable sentences. -/
def Edit.Permitted (K : Set Sent) : Edit Sent → Prop
  | .add _ => True
  | .withdraw sentence => sentence ∈ K

/-- Running a sequence of edits. -/
def run : List (Edit Sent) → Multiset Sent → Multiset Sent
  | [], ledger => ledger
  | edit :: rest, ledger => run rest (edit.apply ledger)

variable (Sat : Str → Sent → Prop) (K : Set Sent)

/-- **Equivalent under edits**: every permitted sequence of edits leaves the two ledgers with the
same models. -/
def SameUnderEdits (first second : Multiset Sent) : Prop :=
  ∀ edits : List (Edit Sent), (∀ edit ∈ edits, edit.Permitted K) →
    models Sat (support (run edits first)) = models Sat (support (run edits second))

/-- The copies that matter: those of a withdrawable sentence that the permanent part does not
entail. -/
noncomputable def copies (ledger : Multiset Sent) (sentence : Sent) : ℕ := by
  classical
  exact if sentence ∈ K ∧ sentence ∉ theoryOf Sat (permanent Sat K (support ledger)) then
    ledger.count sentence else 0

/-- **The ledger key**: the models of the permanent part and the copies that matter. -/
noncomputable def key (ledger : Multiset Sent) : Set Str × (Sent → ℕ) :=
  (permanent Sat K (support ledger), copies Sat K ledger)

theorem copies_of_relevant {ledger : Multiset Sent} {sentence : Sent} (inK : sentence ∈ K)
    (open_ : sentence ∉ theoryOf Sat (permanent Sat K (support ledger))) :
    copies Sat K ledger sentence = ledger.count sentence := by
  unfold copies
  split
  · rfl
  · next irrelevant => exact absurd ⟨inK, open_⟩ irrelevant

theorem copies_of_irrelevant {ledger : Multiset Sent} {sentence : Sent}
    (irrelevant : ¬ (sentence ∈ K ∧ sentence ∉ theoryOf Sat (permanent Sat K (support ledger)))) :
    copies Sat K ledger sentence = 0 := by
  unfold copies
  split
  · next relevant => exact absurd relevant irrelevant
  · rfl

/-- **The models of a ledger, read from its key.** -/
theorem models_support (ledger : Multiset Sent) :
    models Sat (support ledger) =
      (key Sat K ledger).1 ∩ models Sat {k | (key Sat K ledger).2 k ≠ 0} := by
  ext m
  constructor
  · intro holds
    refine ⟨fun φ member => holds member.1, fun k nonzero => ?_⟩
    by_cases relevant : k ∈ K ∧ k ∉ theoryOf Sat (permanent Sat K (support ledger))
    · have counted : ledger.count k ≠ 0 := by
        rw [← copies_of_relevant Sat K relevant.1 relevant.2]
        exact nonzero
      exact holds (Multiset.count_ne_zero.mp counted)
    · exact absurd (copies_of_irrelevant Sat K relevant) nonzero
  · rintro ⟨fixed, relevantHolds⟩ φ member
    by_cases inK : φ ∈ K
    · by_cases entailed : φ ∈ theoryOf Sat (permanent Sat K (support ledger))
      · exact entailed fixed
      · apply relevantHolds
        show copies Sat K ledger φ ≠ 0
        rw [copies_of_relevant Sat K inK entailed]
        exact Multiset.count_ne_zero.mpr member
    · exact fixed ⟨member, inK⟩

/-! ## Equal keys stay equal -/

omit [DecidableEq Sent] in
theorem permanent_add (ledger more : Multiset Sent) :
    permanent Sat K (support (ledger + more)) =
      permanent Sat K (support ledger) ∩ models Sat (support more \ K) := by
  unfold permanent
  rw [support_add, union_sdiff_distrib, models_union]

theorem key_add {first second : Multiset Sent} (same : key Sat K first = key Sat K second)
    (more : Multiset Sent) : key Sat K (first + more) = key Sat K (second + more) := by
  obtain ⟨fixed, counted⟩ := Prod.mk.inj same
  have newFixed : permanent Sat K (support (first + more)) = permanent Sat K (support (second + more)) := by
    rw [permanent_add, permanent_add, fixed]
  refine Prod.ext newFixed (funext fun k => ?_)
  show copies Sat K (first + more) k = copies Sat K (second + more) k
  by_cases relevant : k ∈ K ∧ k ∉ theoryOf Sat (permanent Sat K (support (first + more)))
  · have relevant' : k ∈ K ∧ k ∉ theoryOf Sat (permanent Sat K (support (second + more))) :=
      ⟨relevant.1, newFixed ▸ relevant.2⟩
    have wasOpen : k ∉ theoryOf Sat (permanent Sat K (support first)) := fun entailed =>
      relevant.2 (by rw [permanent_add]; exact theoryOf_anti inter_subset_left entailed)
    have wasOpen' : k ∉ theoryOf Sat (permanent Sat K (support second)) := fixed ▸ wasOpen
    have old := congrFun counted k
    rw [copies_of_relevant Sat K relevant.1 wasOpen, copies_of_relevant Sat K relevant.1 wasOpen'] at old
    rw [copies_of_relevant Sat K relevant.1 relevant.2, copies_of_relevant Sat K relevant'.1 relevant'.2,
      Multiset.count_add, Multiset.count_add, old]
  · have irrelevant' : ¬ (k ∈ K ∧ k ∉ theoryOf Sat (permanent Sat K (support (second + more)))) :=
      newFixed ▸ relevant
    rw [copies_of_irrelevant Sat K relevant, copies_of_irrelevant Sat K irrelevant']

theorem permanent_erase {ledger : Multiset Sent} {sentence : Sent} (withdrawable : sentence ∈ K) :
    permanent Sat K (support (ledger.erase sentence)) = permanent Sat K (support ledger) := by
  unfold permanent
  congr 1
  ext φ
  simp only [support, mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨member, outside⟩
    exact ⟨Multiset.mem_of_mem_erase member, outside⟩
  · rintro ⟨member, outside⟩
    have different : φ ≠ sentence := by
      rintro rfl
      exact outside withdrawable
    exact ⟨(Multiset.mem_erase_of_ne different).mpr member, outside⟩

theorem key_withdraw {first second : Multiset Sent} (same : key Sat K first = key Sat K second)
    {sentence : Sent} (withdrawable : sentence ∈ K) :
    key Sat K (first.erase sentence) = key Sat K (second.erase sentence) := by
  obtain ⟨fixed, counted⟩ := Prod.mk.inj same
  have newFixed : permanent Sat K (support (first.erase sentence)) =
      permanent Sat K (support (second.erase sentence)) := by
    rw [permanent_erase Sat K withdrawable, permanent_erase Sat K withdrawable, fixed]
  refine Prod.ext newFixed (funext fun k => ?_)
  show copies Sat K (first.erase sentence) k = copies Sat K (second.erase sentence) k
  by_cases relevant : k ∈ K ∧ k ∉ theoryOf Sat (permanent Sat K (support first))
  · have relevant' : k ∈ K ∧ k ∉ theoryOf Sat (permanent Sat K (support second)) :=
      ⟨relevant.1, fixed ▸ relevant.2⟩
    have old := congrFun counted k
    rw [copies_of_relevant Sat K relevant.1 relevant.2, copies_of_relevant Sat K relevant'.1 relevant'.2] at old
    rw [copies_of_relevant Sat K relevant.1 (by rw [permanent_erase Sat K withdrawable]; exact relevant.2),
      copies_of_relevant Sat K relevant'.1 (by rw [permanent_erase Sat K withdrawable]; exact relevant'.2)]
    by_cases same : k = sentence
    · subst same
      rw [Multiset.count_erase_self, Multiset.count_erase_self, old]
    · rw [Multiset.count_erase_of_ne same, Multiset.count_erase_of_ne same, old]
  · have irrelevant' : ¬ (k ∈ K ∧ k ∉ theoryOf Sat (permanent Sat K (support second))) := fixed ▸ relevant
    rw [copies_of_irrelevant Sat K (by rw [permanent_erase Sat K withdrawable]; exact relevant),
      copies_of_irrelevant Sat K (by rw [permanent_erase Sat K withdrawable]; exact irrelevant')]

/-- **Equal keys stay equal under every permitted sequence of edits.** -/
theorem key_run {first second : Multiset Sent} (same : key Sat K first = key Sat K second) :
    ∀ edits : List (Edit Sent), (∀ edit ∈ edits, edit.Permitted K) →
      key Sat K (run edits first) = key Sat K (run edits second)
  | [], _ => same
  | edit :: rest, permitted => by
      have head : key Sat K (edit.apply first) = key Sat K (edit.apply second) := by
        cases edit with
        | add more => exact key_add Sat K same more
        | withdraw sentence => exact key_withdraw Sat K same (permitted _ List.mem_cons_self)
      exact key_run head rest fun edit member => permitted edit (List.mem_cons_of_mem _ member)

/-! ## Different keys are separated -/

/-- Withdrawing one copy of each sentence of a list, in turn. -/
def withdrawList (sentences : List Sent) : List (Edit Sent) := sentences.map Edit.withdraw

theorem count_run_withdrawList (sentences : List Sent) (ledger : Multiset Sent) (x : Sent) :
    (run (withdrawList sentences) ledger).count x = ledger.count x - sentences.count x := by
  induction sentences generalizing ledger with
  | nil => simp [withdrawList, run]
  | cons head rest ih =>
      simp only [withdrawList, List.map_cons, run, Edit.apply] at ih ⊢
      rw [ih, List.count_cons]
      by_cases same : x = head
      · subst same
        rw [Multiset.count_erase_self]
        simp only [beq_self_eq_true, ite_true]
        omega
      · rw [Multiset.count_erase_of_ne same]
        have different : (head == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
        rw [different]
        simp

omit [DecidableEq Sent] in
theorem withdrawList_permitted {sentences : List Sent} (inside : ∀ x ∈ sentences, x ∈ K) :
    ∀ edit ∈ withdrawList sentences, edit.Permitted K := by
  intro edit member
  obtain ⟨x, xMember, rfl⟩ := List.mem_map.mp member
  exact inside x xMember

/-- Withdrawing one copy for each element of a multiset. -/
noncomputable def withdrawAll (copiesToWithdraw : Multiset Sent) : List (Edit Sent) := withdrawList copiesToWithdraw.toList

theorem count_run_withdrawAll (copiesToWithdraw ledger : Multiset Sent) (x : Sent) :
    (run (withdrawAll copiesToWithdraw) ledger).count x = ledger.count x - copiesToWithdraw.count x := by
  rw [withdrawAll, count_run_withdrawList, ← Multiset.coe_count, Multiset.coe_toList]

omit [DecidableEq Sent] in
theorem withdrawAll_permitted {copiesToWithdraw : Multiset Sent} (inside : ∀ x ∈ copiesToWithdraw, x ∈ K) :
    ∀ edit ∈ withdrawAll copiesToWithdraw, edit.Permitted K :=
  withdrawList_permitted K fun x member => inside x (Multiset.mem_toList.mp member)

/-- Withdrawing at least every withdrawable copy leaves the permanent part of the support. -/
theorem support_run_expose {copiesToWithdraw ledger : Multiset Sent}
    (covers : ∀ x ∈ K, ledger.count x ≤ copiesToWithdraw.count x)
    (outside : ∀ x, x ∉ K → copiesToWithdraw.count x = 0) :
    support (run (withdrawAll copiesToWithdraw) ledger) = support ledger \ K := by
  ext x
  simp only [support, mem_ofPred_eq, mem_sdiff]
  rw [← Multiset.count_pos, count_run_withdrawAll, ← Multiset.count_pos]
  by_cases inside : x ∈ K
  · have bound := covers x inside
    constructor
    · intro positive
      omega
    · rintro ⟨_, out⟩
      exact absurd inside out
  · rw [outside x inside, Nat.sub_zero]
    exact ⟨fun positive => ⟨positive, inside⟩, fun both => both.1⟩

/-- **Exposing the permanent part**: withdrawing every withdrawable copy of two ledgers leaves each with
the models of its permanent part. -/
theorem models_expose (first second : Multiset Sent) :
    ∃ edits : List (Edit Sent), (∀ edit ∈ edits, edit.Permitted K) ∧
      models Sat (support (run edits first)) = permanent Sat K (support first) ∧
        models Sat (support (run edits second)) = permanent Sat K (support second) := by
  classical
  let withdrawn := (first + second).filter (· ∈ K)
  have counted : ∀ x ∈ K, withdrawn.count x = first.count x + second.count x := fun x inside => by
    rw [Multiset.count_filter_of_pos inside, Multiset.count_add]
  have outside : ∀ x, x ∉ K → withdrawn.count x = 0 := fun _ out => Multiset.count_filter_of_neg out
  refine ⟨withdrawAll withdrawn,
    withdrawAll_permitted K fun x member => (Multiset.mem_filter.mp member).2, ?_, ?_⟩
  · rw [support_run_expose K (fun x inside => by rw [counted x inside]; omega) outside]
    rfl
  · rw [support_run_expose K (fun x inside => by rw [counted x inside]; omega) outside]
    rfl

/-- **Separating one count**: if two ledgers agree under edits, a withdrawable sentence that the
permanent part of the first does not entail has no more copies in the second than in the first. -/
theorem count_le_of_same {first second : Multiset Sent} (same : SameUnderEdits Sat K first second)
    {k : Sent} (inK : k ∈ K) (open_ : k ∉ theoryOf Sat (permanent Sat K (support first))) :
    second.count k ≤ first.count k := by
  classical
  by_contra more
  push Not at more
  let withdrawn := (first + second).filter (fun x => x ∈ K ∧ x ≠ k) + Multiset.replicate (first.count k) k
  have countOther : ∀ x, x ∈ K → x ≠ k → withdrawn.count x = first.count x + second.count x := by
    intro x inside different
    rw [Multiset.count_add, Multiset.count_filter_of_pos ⟨inside, different⟩, Multiset.count_add,
      Multiset.count_replicate]
    simp [Ne.symm different]
  have countSelf : withdrawn.count k = first.count k := by
    rw [Multiset.count_add, Multiset.count_filter_of_neg (fun both => both.2 rfl),
      Multiset.count_replicate_self, Nat.zero_add]
  have countOutside : ∀ x, x ∉ K → withdrawn.count x = 0 := by
    intro x out
    have different : x ≠ k := by
      rintro rfl
      exact out inK
    rw [Multiset.count_add, Multiset.count_filter_of_neg (fun both => out both.1),
      Multiset.count_replicate]
    simp [Ne.symm different]
  have permitted : ∀ edit ∈ withdrawAll withdrawn, edit.Permitted K := by
    apply withdrawAll_permitted K
    intro x member
    rcases Multiset.mem_add.mp member with chosen | repeated
    · exact (Multiset.mem_filter.mp chosen).2.1
    · rw [Multiset.eq_of_mem_replicate repeated]
      exact inK
  have firstSupport : support (run (withdrawAll withdrawn) first) = support first \ K := by
    ext x
    simp only [support, mem_ofPred_eq, mem_sdiff]
    rw [← Multiset.count_pos, count_run_withdrawAll, ← Multiset.count_pos]
    by_cases inside : x ∈ K
    · have zero : first.count x - withdrawn.count x = 0 := by
        by_cases different : x = k
        · subst different
          rw [countSelf, Nat.sub_self]
        · rw [countOther x inside different]
          omega
      rw [zero]
      exact ⟨fun positive => absurd positive (lt_irrefl 0), fun both => absurd inside both.2⟩
    · rw [countOutside x inside, Nat.sub_zero]
      exact ⟨fun positive => ⟨positive, inside⟩, fun both => both.1⟩
  have secondSupport : support (run (withdrawAll withdrawn) second) = (support second \ K) ∪ {k} := by
    ext x
    simp only [support, mem_ofPred_eq, mem_sdiff, mem_union, mem_singleton_iff]
    rw [← Multiset.count_pos, count_run_withdrawAll, ← Multiset.count_pos]
    by_cases inside : x ∈ K
    · by_cases different : x = k
      · subst different
        rw [countSelf]
        exact ⟨fun _ => Or.inr rfl, fun _ => by omega⟩
      · rw [countOther x inside different]
        constructor
        · intro positive
          omega
        · rintro (⟨_, out⟩ | equal)
          · exact absurd inside out
          · exact absurd equal different
    · rw [countOutside x inside, Nat.sub_zero]
      have different : x ≠ k := by
        rintro rfl
        exact inside inK
      constructor
      · intro positive
        exact Or.inl ⟨positive, inside⟩
      · rintro (⟨positive, _⟩ | equal)
        · exact positive
        · exact absurd equal different
  have equal := same (withdrawAll withdrawn) permitted
  rw [firstSupport, secondSupport, models_union] at equal
  apply open_
  intro m model
  have inSecond : m ∈ models Sat (support second \ K) ∩ models Sat {k} := by
    rw [← equal]
    exact model
  exact inSecond.2 (mem_singleton k)

/-- **The exact memory under single withdrawals**: two ledgers agree under every permitted sequence of
edits exactly when their keys are equal. -/
theorem key_eq_iff (first second : Multiset Sent) :
    key Sat K first = key Sat K second ↔ SameUnderEdits Sat K first second := by
  constructor
  · intro same edits permitted
    rw [models_support Sat K, models_support Sat K, key_run Sat K same edits permitted]
  · intro same
    obtain ⟨edits, permitted, firstModels, secondModels⟩ := models_expose Sat K first second
    have fixed : permanent Sat K (support first) = permanent Sat K (support second) := by
      rw [← firstModels, ← secondModels]
      exact same edits permitted
    have symmetric : SameUnderEdits Sat K second first := fun edits permitted =>
      (same edits permitted).symm
    refine Prod.ext fixed (funext fun k => ?_)
    show copies Sat K first k = copies Sat K second k
    by_cases relevant : k ∈ K ∧ k ∉ theoryOf Sat (permanent Sat K (support first))
    · have open' : k ∉ theoryOf Sat (permanent Sat K (support second)) := by
        rw [← fixed]
        exact relevant.2
      rw [copies_of_relevant Sat K relevant.1 relevant.2, copies_of_relevant Sat K relevant.1 open']
      exact le_antisymm (count_le_of_same Sat K symmetric relevant.1 open')
        (count_le_of_same Sat K same relevant.1 relevant.2)
    · have irrelevant' : ¬ (k ∈ K ∧ k ∉ theoryOf Sat (permanent Sat K (support second))) := by
        rw [← fixed]
        exact relevant
      rw [copies_of_irrelevant Sat K relevant, copies_of_irrelevant Sat K irrelevant']

/-- **It refines the set-valued memory**: forgetting how many copies remain gives the withdrawal key
of the support. -/
theorem key_support (ledger : Multiset Sent) :
    ((key Sat K ledger).1, {k | (key Sat K ledger).2 k ≠ 0}) =
      Mettapedia.Logic.TheoryModel.Withdrawal.key Sat K (support ledger) := by
  refine Prod.ext rfl ?_
  ext k
  simp only [mem_ofPred_eq]
  show copies Sat K ledger k ≠ 0 ↔ k ∈ undetermined Sat K (support ledger)
  unfold undetermined
  simp only [mem_sdiff, mem_inter_iff]
  by_cases relevant : k ∈ K ∧ k ∉ theoryOf Sat (permanent Sat K (support ledger))
  · rw [copies_of_relevant Sat K relevant.1 relevant.2, Multiset.count_ne_zero]
    exact ⟨fun member => ⟨⟨member, relevant.1⟩, relevant.2⟩, fun inside => inside.1.1⟩
  · rw [copies_of_irrelevant Sat K relevant]
    exact ⟨fun zero => absurd rfl zero, fun inside => absurd ⟨inside.1.2, inside.2⟩ relevant⟩

/-! ## Bounded withdrawal -/

/-- The number of withdrawals in a sequence of edits. -/
def withdrawals : List (Edit Sent) → ℕ
  | [] => 0
  | .add _ :: rest => withdrawals rest
  | .withdraw _ :: rest => withdrawals rest + 1

/-- **Equivalent within a budget**: every permitted sequence with at most `budget` withdrawals leaves
the two ledgers with the same models. -/
def SameWithin (budget : ℕ) (first second : Multiset Sent) : Prop :=
  ∀ edits : List (Edit Sent), (∀ edit ∈ edits, edit.Permitted K) → withdrawals edits ≤ budget →
    models Sat (support (run edits first)) = models Sat (support (run edits second))

omit [DecidableEq Sent] in
theorem withdrawals_cons_add (more : Multiset Sent) (rest : List (Edit Sent)) :
    withdrawals (Edit.add more :: rest) = withdrawals rest := rfl

omit [DecidableEq Sent] in
theorem withdrawals_cons_withdraw (sentence : Sent) (rest : List (Edit Sent)) :
    withdrawals (Edit.withdraw sentence :: rest) = withdrawals rest + 1 := rfl

/-- The supports agree while two ledgers differ only in the copies of one sentence, both above the
remaining budget. -/
theorem support_run_eq_of_counts : ∀ (edits : List (Edit Sent)) {first second : Multiset Sent} {k : Sent}
    {budget : ℕ}, (∀ x, x ≠ k → first.count x = second.count x) → budget < first.count k →
      budget < second.count k → withdrawals edits ≤ budget →
        support (run edits first) = support (run edits second)
  | [], first, second, k, budget, others, firstMany, secondMany, _ => by
      ext x
      simp only [support, mem_ofPred_eq, run]
      rw [← Multiset.count_pos, ← Multiset.count_pos]
      by_cases same : x = k
      · subst same
        omega
      · rw [others x same]
  | .add more :: rest, first, second, k, budget, others, firstMany, secondMany, bound => by
      show support (run rest (first + more)) = support (run rest (second + more))
      apply support_run_eq_of_counts rest (k := k) (budget := budget)
      · intro x different
        rw [Multiset.count_add, Multiset.count_add, others x different]
      · rw [Multiset.count_add]
        omega
      · rw [Multiset.count_add]
        omega
      · rw [withdrawals_cons_add] at bound
        exact bound
  | .withdraw sentence :: rest, first, second, k, budget, others, firstMany, secondMany, bound => by
      rw [withdrawals_cons_withdraw] at bound
      show support (run rest (first.erase sentence)) = support (run rest (second.erase sentence))
      apply support_run_eq_of_counts rest (k := k) (budget := budget - 1)
      · intro x different
        by_cases same : x = sentence
        · subst same
          rw [Multiset.count_erase_self, Multiset.count_erase_self, others x different]
        · rw [Multiset.count_erase_of_ne same, Multiset.count_erase_of_ne same, others x different]
      · by_cases same : k = sentence
        · subst same
          rw [Multiset.count_erase_self]
          omega
        · rw [Multiset.count_erase_of_ne same]
          omega
      · by_cases same : k = sentence
        · subst same
          rw [Multiset.count_erase_self]
          omega
        · rw [Multiset.count_erase_of_ne same]
          omega
      · omega

/-- **Within a budget, copies above it are never observed.** -/
theorem same_within_of_counts {first second : Multiset Sent} {k : Sent} {budget : ℕ}
    (others : ∀ x, x ≠ k → first.count x = second.count x) (firstMany : budget < first.count k)
    (secondMany : budget < second.count k) : SameWithin Sat K budget first second :=
  fun edits _ bound => by rw [support_run_eq_of_counts edits others firstMany secondMany bound]

/-! ## The exact memory within a budget -/

/-- The copies a structure violates: those of withdrawable sentences it does not satisfy. -/
noncomputable def violated (m : Str) (ledger : Multiset Sent) : Multiset Sent := by
  classical
  exact ledger.filter fun k => k ∈ K ∧ ¬ Sat m k

omit [DecidableEq Sent] in
theorem mem_violated {m : Str} {ledger : Multiset Sent} {k : Sent} :
    k ∈ violated Sat K m ledger ↔ k ∈ ledger ∧ (k ∈ K ∧ ¬ Sat m k) := by
  classical
  unfold violated
  exact Multiset.mem_filter

theorem count_violated_of {m : Str} {ledger : Multiset Sent} {k : Sent} (against : k ∈ K ∧ ¬ Sat m k) :
    (violated Sat K m ledger).count k = ledger.count k := by
  classical
  unfold violated
  exact Multiset.count_filter_of_pos against

theorem count_violated_of_not {m : Str} {ledger : Multiset Sent} {k : Sent}
    (fine : ¬ (k ∈ K ∧ ¬ Sat m k)) : (violated Sat K m ledger).count k = 0 := by
  classical
  unfold violated
  exact Multiset.count_filter_of_neg fine

omit [DecidableEq Sent] in
theorem violated_add (m : Str) (ledger more : Multiset Sent) :
    violated Sat K m (ledger + more) = violated Sat K m ledger + violated Sat K m more := by
  classical
  unfold violated
  rw [Multiset.filter_add]

theorem violated_erase (m : Str) (ledger : Multiset Sent) (k : Sent) :
    violated Sat K m (ledger.erase k) = (violated Sat K m ledger).erase k := by
  apply Multiset.ext'
  intro x
  by_cases against : x ∈ K ∧ ¬ Sat m x
  · rw [count_violated_of Sat K against]
    by_cases same : x = k
    · subst same
      rw [Multiset.count_erase_self, Multiset.count_erase_self, count_violated_of Sat K against]
    · rw [Multiset.count_erase_of_ne same, Multiset.count_erase_of_ne same, count_violated_of Sat K against]
  · rw [count_violated_of_not Sat K against]
    by_cases same : x = k
    · subst same
      rw [Multiset.count_erase_self, count_violated_of_not Sat K against]
    · rw [Multiset.count_erase_of_ne same, count_violated_of_not Sat K against]

/-- A structure satisfies the permanent part of a ledger. -/
def PermanentOK (m : Str) (ledger : Multiset Sent) : Prop := m ∈ permanent Sat K (support ledger)

omit [DecidableEq Sent] in
theorem permanentOK_add (m : Str) (ledger more : Multiset Sent) :
    PermanentOK Sat K m (ledger + more) ↔ PermanentOK Sat K m ledger ∧ m ∈ models Sat (support more \ K) := by
  unfold PermanentOK
  rw [permanent_add]
  rfl

theorem permanentOK_erase (m : Str) (ledger : Multiset Sent) {k : Sent} (withdrawable : k ∈ K) :
    PermanentOK Sat K m (ledger.erase k) ↔ PermanentOK Sat K m ledger := by
  unfold PermanentOK
  rw [permanent_erase Sat K withdrawable]

omit [DecidableEq Sent] in
/-- A structure is a model of a ledger exactly when it satisfies the permanent part and violates no
copy. -/
theorem mem_models_support_iff (m : Str) (ledger : Multiset Sent) :
    m ∈ models Sat (support ledger) ↔ PermanentOK Sat K m ledger ∧ violated Sat K m ledger = 0 := by
  constructor
  · intro model
    refine ⟨fun φ member => model member.1, Multiset.eq_zero_of_forall_notMem fun k member => ?_⟩
    obtain ⟨present, _, refutes⟩ := (mem_violated Sat K).mp member
    exact refutes (model present)
  · rintro ⟨fixed, clean⟩ φ member
    by_cases inK : φ ∈ K
    · by_contra refutes
      have against : φ ∈ violated Sat K m ledger := (mem_violated Sat K).mpr ⟨member, inK, refutes⟩
      rw [clean] at against
      exact Multiset.notMem_zero φ against
    · exact fixed ⟨member, inK⟩

/-- **A structure's profile evolves by itself**: ledgers on which a structure agrees about the
permanent part and the violated copies keep agreeing under every permitted sequence. -/
theorem profile_run (m : Str) : ∀ (edits : List (Edit Sent)) {first second : Multiset Sent},
    (∀ edit ∈ edits, edit.Permitted K) →
    (PermanentOK Sat K m first ↔ PermanentOK Sat K m second) →
    violated Sat K m first = violated Sat K m second →
      (PermanentOK Sat K m (run edits first) ↔ PermanentOK Sat K m (run edits second)) ∧
        violated Sat K m (run edits first) = violated Sat K m (run edits second)
  | [], _, _, _, fixed, against => ⟨fixed, against⟩
  | .add more :: rest, first, second, permitted, fixed, against => by
      show (PermanentOK Sat K m (run rest (first + more)) ↔ PermanentOK Sat K m (run rest (second + more))) ∧
        violated Sat K m (run rest (first + more)) = violated Sat K m (run rest (second + more))
      apply profile_run m rest (fun edit member => permitted edit (List.mem_cons_of_mem _ member))
      · rw [permanentOK_add, permanentOK_add, fixed]
      · rw [violated_add, violated_add, against]
  | .withdraw k :: rest, first, second, permitted, fixed, against => by
      have withdrawable : k ∈ K := permitted _ List.mem_cons_self
      show (PermanentOK Sat K m (run rest (first.erase k)) ↔ PermanentOK Sat K m (run rest (second.erase k))) ∧
        violated Sat K m (run rest (first.erase k)) = violated Sat K m (run rest (second.erase k))
      apply profile_run m rest (fun edit member => permitted edit (List.mem_cons_of_mem _ member))
      · rw [permanentOK_erase Sat K m first withdrawable, permanentOK_erase Sat K m second withdrawable, fixed]
      · rw [violated_erase, violated_erase, against]

/-- **Additions never reveal a structure sooner**: each withdrawal removes at most one violated copy. -/
theorem card_violated_run (m : Str) : ∀ (edits : List (Edit Sent)) (ledger : Multiset Sent),
    Multiset.card (violated Sat K m ledger) ≤
      Multiset.card (violated Sat K m (run edits ledger)) + withdrawals edits
  | [], _ => by simp [run, withdrawals]
  | .add more :: rest, ledger => by
      have later := card_violated_run m rest (ledger + more)
      rw [withdrawals_cons_add]
      show Multiset.card (violated Sat K m ledger) ≤
        Multiset.card (violated Sat K m (run rest (ledger + more))) + withdrawals rest
      rw [violated_add, Multiset.card_add] at later
      omega
  | .withdraw k :: rest, ledger => by
      have later := card_violated_run m rest (ledger.erase k)
      rw [withdrawals_cons_withdraw]
      show Multiset.card (violated Sat K m ledger) ≤
        Multiset.card (violated Sat K m (run rest (ledger.erase k))) + (withdrawals rest + 1)
      have erased : Multiset.card (violated Sat K m ledger) ≤
          Multiset.card (violated Sat K m (ledger.erase k)) + 1 := by
        rw [violated_erase]
        by_cases member : k ∈ violated Sat K m ledger
        · rw [Multiset.card_erase_of_mem member, Nat.pred_eq_sub_one]
          omega
        · rw [Multiset.erase_of_notMem member]
          omega
      omega

/-- **A permanent violation masks a structure for good.** -/
theorem permanentOK_of_run (m : Str) : ∀ (edits : List (Edit Sent)) (ledger : Multiset Sent),
    (∀ edit ∈ edits, edit.Permitted K) → PermanentOK Sat K m (run edits ledger) → PermanentOK Sat K m ledger
  | [], _, _, fixed => fixed
  | .add more :: rest, ledger, permitted, fixed =>
      ((permanentOK_add Sat K m ledger more).mp (permanentOK_of_run m rest (ledger + more)
        (fun edit member => permitted edit (List.mem_cons_of_mem _ member)) fixed)).1
  | .withdraw k :: rest, ledger, permitted, fixed =>
      (permanentOK_erase Sat K m ledger (permitted _ List.mem_cons_self)).mp
        (permanentOK_of_run m rest (ledger.erase k)
          (fun edit member => permitted edit (List.mem_cons_of_mem _ member)) fixed)

omit [DecidableEq Sent] in
theorem withdrawals_withdrawList (sentences : List Sent) :
    withdrawals (withdrawList sentences) = sentences.length := by
  induction sentences with
  | nil => rfl
  | cons head rest ih =>
      simp only [withdrawList, List.map_cons] at ih ⊢
      rw [withdrawals_cons_withdraw, ih]
      rfl

omit [DecidableEq Sent] in
theorem withdrawals_withdrawAll (copiesToWithdraw : Multiset Sent) :
    withdrawals (withdrawAll copiesToWithdraw) = Multiset.card copiesToWithdraw := by
  rw [withdrawAll, withdrawals_withdrawList, Multiset.length_toList]

/-- Withdrawing exactly the copies a structure violates leaves it violating none. -/
theorem violated_run_withdrawAll_self (m : Str) (ledger : Multiset Sent) :
    violated Sat K m (run (withdrawAll (violated Sat K m ledger)) ledger) = 0 := by
  apply Multiset.ext'
  intro x
  rw [Multiset.count_zero]
  by_cases against : x ∈ K ∧ ¬ Sat m x
  · rw [count_violated_of Sat K against, count_run_withdrawAll, count_violated_of Sat K against,
      Nat.sub_self]
  · rw [count_violated_of_not Sat K against]

/-- Withdrawing withdrawable copies keeps the permanent part. -/
theorem permanentOK_run_withdrawAll (m : Str) (ledger : Multiset Sent) {copiesToWithdraw : Multiset Sent}
    (inside : ∀ x ∈ copiesToWithdraw, x ∈ K) :
    PermanentOK Sat K m (run (withdrawAll copiesToWithdraw) ledger) ↔ PermanentOK Sat K m ledger := by
  unfold PermanentOK permanent
  have same : support (run (withdrawAll copiesToWithdraw) ledger) \ K = support ledger \ K := by
    ext x
    simp only [support, mem_sdiff, mem_ofPred_eq]
    by_cases inK : x ∈ K
    · simp [inK]
    · have outside : copiesToWithdraw.count x = 0 :=
        Multiset.count_eq_zero.mpr fun member => inK (inside x member)
      rw [← Multiset.count_pos, count_run_withdrawAll, outside, Nat.sub_zero, Multiset.count_pos]
  rw [same]

/-- **The view within a budget** of one structure: the copies it violates, when it satisfies the
permanent part and at most `budget` copies stand against it. -/
noncomputable def boundedView (budget : ℕ) (ledger : Multiset Sent) (m : Str) : Option (Multiset Sent) := by
  classical
  exact if PermanentOK Sat K m ledger ∧ Multiset.card (violated Sat K m ledger) ≤ budget then
    some (violated Sat K m ledger) else none

omit [DecidableEq Sent] in
theorem boundedView_of {budget : ℕ} {ledger : Multiset Sent} {m : Str}
    (within : PermanentOK Sat K m ledger ∧ Multiset.card (violated Sat K m ledger) ≤ budget) :
    boundedView Sat K budget ledger m = some (violated Sat K m ledger) := by
  unfold boundedView
  split
  · rfl
  · next outside => exact absurd within outside

omit [DecidableEq Sent] in
theorem boundedView_of_not {budget : ℕ} {ledger : Multiset Sent} {m : Str}
    (outside : ¬ (PermanentOK Sat K m ledger ∧ Multiset.card (violated Sat K m ledger) ≤ budget)) :
    boundedView Sat K budget ledger m = none := by
  unfold boundedView
  split
  · next within => exact absurd within outside
  · rfl

/-- Exposing a structure within the budget: the second ledger must satisfy the permanent part and
violate no more copies. -/
theorem violated_le_of_sameWithin {budget : ℕ} {first second : Multiset Sent}
    (same : SameWithin Sat K budget first second) {m : Str}
    (within : PermanentOK Sat K m first ∧ Multiset.card (violated Sat K m first) ≤ budget) :
    PermanentOK Sat K m second ∧ violated Sat K m second ≤ violated Sat K m first := by
  have inside : ∀ x ∈ violated Sat K m first, x ∈ K := fun x member => ((mem_violated Sat K).mp member).2.1
  have permitted := withdrawAll_permitted K inside
  have bound : withdrawals (withdrawAll (violated Sat K m first)) ≤ budget := by
    rw [withdrawals_withdrawAll]
    exact within.2
  have exposed : m ∈ models Sat (support (run (withdrawAll (violated Sat K m first)) first)) :=
    (mem_models_support_iff Sat K m _).mpr
      ⟨(permanentOK_run_withdrawAll Sat K m first inside).mpr within.1, violated_run_withdrawAll_self Sat K m first⟩
  rw [same _ permitted bound, mem_models_support_iff] at exposed
  refine ⟨permanentOK_of_run Sat K m _ second permitted exposed.1, Multiset.le_iff_count.mpr fun x => ?_⟩
  by_cases against : x ∈ K ∧ ¬ Sat m x
  · have gone := congrArg (Multiset.count x) exposed.2
    rw [count_violated_of Sat K against, count_run_withdrawAll, Multiset.count_zero] at gone
    rw [count_violated_of Sat K against]
    omega
  · rw [count_violated_of_not Sat K against]
    exact Nat.zero_le _

/-- **The exact memory within a budget**: under at most `budget` withdrawals, two ledgers agree exactly
when they give every structure the same view within the budget. -/
theorem sameWithin_iff (budget : ℕ) (first second : Multiset Sent) :
    SameWithin Sat K budget first second ↔
      ∀ m, boundedView Sat K budget first m = boundedView Sat K budget second m := by
  constructor
  · intro same m
    have symmetric : SameWithin Sat K budget second first := fun edits permitted bound =>
      (same edits permitted bound).symm
    by_cases inFirst : PermanentOK Sat K m first ∧ Multiset.card (violated Sat K m first) ≤ budget
    · obtain ⟨fixed, smaller⟩ := violated_le_of_sameWithin Sat K same inFirst
      have inSecond : PermanentOK Sat K m second ∧ Multiset.card (violated Sat K m second) ≤ budget :=
        ⟨fixed, (Multiset.card_le_card smaller).trans inFirst.2⟩
      rw [boundedView_of Sat K inFirst, boundedView_of Sat K inSecond,
        le_antisymm (violated_le_of_sameWithin Sat K symmetric inSecond).2 smaller]
    · by_cases inSecond : PermanentOK Sat K m second ∧ Multiset.card (violated Sat K m second) ≤ budget
      · obtain ⟨fixed, smaller⟩ := violated_le_of_sameWithin Sat K symmetric inSecond
        exact absurd ⟨fixed, (Multiset.card_le_card smaller).trans inSecond.2⟩ inFirst
      · rw [boundedView_of_not Sat K inFirst, boundedView_of_not Sat K inSecond]
  · intro views edits permitted bound
    have oneWay : ∀ {left right : Multiset Sent},
        (∀ m, boundedView Sat K budget left m = boundedView Sat K budget right m) →
          ∀ m, m ∈ models Sat (support (run edits left)) → m ∈ models Sat (support (run edits right)) := by
      intro left right agree m member
      rw [mem_models_support_iff] at member ⊢
      have within : PermanentOK Sat K m left ∧ Multiset.card (violated Sat K m left) ≤ budget := by
        refine ⟨permanentOK_of_run Sat K m edits left permitted member.1, ?_⟩
        have counted := card_violated_run Sat K m edits left
        rw [member.2, Multiset.card_zero] at counted
        omega
      have agreed := agree m
      rw [boundedView_of Sat K within] at agreed
      have inRight : PermanentOK Sat K m right ∧ Multiset.card (violated Sat K m right) ≤ budget := by
        by_contra outside
        rw [boundedView_of_not Sat K outside] at agreed
        exact Option.some_ne_none _ agreed
      rw [boundedView_of Sat K inRight] at agreed
      have profile := profile_run Sat K m edits permitted
        (show PermanentOK Sat K m left ↔ PermanentOK Sat K m right from ⟨fun _ => inRight.1, fun _ => within.1⟩)
        (Option.some.inj agreed)
      exact ⟨profile.1.mp member.1, profile.2 ▸ member.2⟩
    ext m
    exact ⟨oneWay views m, oneWay (fun m => (views m).symm) m⟩

/-! ## Control: entailed copies are never observed -/

namespace Control

open Mettapedia.Logic.WorldModel.Satisfaction.Control

/-- The conjunction, with one copy and with two copies of the left atom beside it. -/
def oneCopy : Multiset Atom := {Atom.both, Atom.left}
def twoCopies : Multiset Atom := {Atom.both, Atom.left, Atom.left}

theorem permanent_both (ledger : Multiset Atom) (outside : support ledger \ {Atom.left} = {Atom.both}) :
    Atom.left ∈ theoryOf holds (permanent holds {Atom.left} (support ledger)) := by
  intro v model
  have both : holds v Atom.both := by
    unfold permanent at model
    rw [outside] at model
    exact model (mem_singleton Atom.both)
  exact both.1

/-- **The count of an entailed withdrawable sentence is never observed**: one and two copies of the
left atom beside the conjunction agree under every permitted sequence of edits, though they hold
different numbers of copies of a withdrawable sentence. -/
theorem entailed_count_unobserved :
    SameUnderEdits holds {Atom.left} oneCopy twoCopies ∧
      oneCopy.count Atom.left ≠ twoCopies.count Atom.left := by
  have outsideOne : support oneCopy \ {Atom.left} = {Atom.both} := by
    ext x
    cases x <;> simp [support, oneCopy]
  have outsideTwo : support twoCopies \ {Atom.left} = {Atom.both} := by
    ext x
    cases x <;> simp [support, twoCopies]
  have fixed : permanent holds {Atom.left} (support oneCopy) =
      permanent holds {Atom.left} (support twoCopies) := by
    unfold permanent
    rw [outsideOne, outsideTwo]
  refine ⟨(key_eq_iff holds {Atom.left} oneCopy twoCopies).mp (Prod.ext fixed (funext fun k => ?_)), ?_⟩
  · show copies holds {Atom.left} oneCopy k = copies holds {Atom.left} twoCopies k
    by_cases left : k = Atom.left
    · subst left
      rw [copies_of_irrelevant holds {Atom.left}
          (fun relevant => relevant.2 (permanent_both oneCopy outsideOne)),
        copies_of_irrelevant holds {Atom.left}
          (fun relevant => relevant.2 (permanent_both twoCopies outsideTwo))]
    · rw [copies_of_irrelevant holds {Atom.left} (fun relevant => left relevant.1),
        copies_of_irrelevant holds {Atom.left} (fun relevant => left relevant.1)]
  · decide

/-- Two and three copies of the left atom. -/
def twoLeft : Multiset Atom := {Atom.left, Atom.left}
def threeLeft : Multiset Atom := {Atom.left, Atom.left, Atom.left}

/-- **Exact counts need unbounded withdrawal**: two and three copies of the left atom, which nothing
permanent entails, agree under every sequence with at most one withdrawal, and are told apart under
unbounded withdrawal. -/
theorem bounded_withdrawals_coarsen :
    SameWithin holds {Atom.left} 1 twoLeft threeLeft ∧ ¬ SameUnderEdits holds {Atom.left} twoLeft threeLeft := by
  refine ⟨same_within_of_counts holds {Atom.left} (k := Atom.left) (fun x different => ?_) (by decide) (by decide),
    fun same => ?_⟩
  · cases x <;> simp_all [twoLeft, threeLeft]
  · have keys := (key_eq_iff holds {Atom.left} twoLeft threeLeft).mpr same
    have outsideTwo : support twoLeft \ {Atom.left} = ∅ := by
      ext x
      cases x <;> simp [support, twoLeft]
    have outsideThree : support threeLeft \ {Atom.left} = ∅ := by
      ext x
      cases x <;> simp [support, threeLeft]
    have refuted : ∀ ledger : Multiset Atom, support ledger \ {Atom.left} = ∅ →
        Atom.left ∉ theoryOf holds (permanent holds {Atom.left} (support ledger)) := by
      intro ledger outside entailed
      have model : ((false, false) : Bool × Bool) ∈ permanent holds {Atom.left} (support ledger) := by
        unfold permanent
        rw [outside, models_empty]
        exact mem_univ _
      exact absurd (entailed model) (by simp [holds])
    have counts := congrFun (Prod.mk.inj keys).2 Atom.left
    rw [copies_of_relevant holds {Atom.left} rfl (refuted twoLeft outsideTwo),
      copies_of_relevant holds {Atom.left} rfl (refuted threeLeft outsideThree)] at counts
    exact absurd counts (by decide)

/-- One copy of the left atom. -/
def oneLeft : Multiset Atom := {Atom.left}

/-- **The cap is the budget plus one**: within one withdrawal, one and two copies of the left atom are
told apart, while two and three are not (`bounded_withdrawals_coarsen`). -/
theorem cap_is_budget_plus_one : ¬ SameWithin holds {Atom.left} 1 oneLeft twoLeft := by
  intro same
  have views := (sameWithin_iff holds {Atom.left} 1 oneLeft twoLeft).mp same (false, false)
  have fixed : ∀ ledger : Multiset Atom, support ledger \ {Atom.left} = ∅ →
      PermanentOK holds {Atom.left} (false, false) ledger := by
    intro ledger outside
    unfold PermanentOK permanent
    rw [outside, models_empty]
    exact mem_univ _
  have outsideOne : support oneLeft \ {Atom.left} = ∅ := by
    ext x
    cases x <;> simp [support, oneLeft]
  have outsideTwo : support twoLeft \ {Atom.left} = ∅ := by
    ext x
    cases x <;> simp [support, twoLeft]
  have violatedOne : violated holds {Atom.left} (false, false) oneLeft = oneLeft := by
    apply Multiset.ext'
    intro x
    cases x
    · rw [count_violated_of holds {Atom.left} ⟨rfl, by simp [holds]⟩]
    · rw [count_violated_of_not holds {Atom.left} (fun against => by simpa using against.1)]
      decide
    · rw [count_violated_of_not holds {Atom.left} (fun against => by simpa using against.1)]
      decide
  have violatedTwo : violated holds {Atom.left} (false, false) twoLeft = twoLeft := by
    apply Multiset.ext'
    intro x
    cases x
    · rw [count_violated_of holds {Atom.left} ⟨rfl, by simp [holds]⟩]
    · rw [count_violated_of_not holds {Atom.left} (fun against => by simpa using against.1)]
      decide
    · rw [count_violated_of_not holds {Atom.left} (fun against => by simpa using against.1)]
      decide
  rw [boundedView_of holds {Atom.left} ⟨fixed oneLeft outsideOne, by rw [violatedOne]; decide⟩,
    boundedView_of_not holds {Atom.left} (fun within => absurd within.2 (by rw [violatedTwo]; decide))]
    at views
  exact Option.some_ne_none _ views

end Control

end Mettapedia.Logic.WorldModel.LedgerWithdrawal
