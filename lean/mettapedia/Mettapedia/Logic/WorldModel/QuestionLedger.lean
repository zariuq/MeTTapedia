module

public import Mettapedia.Logic.WorldModel.CountermodelProfiles
public import Mettapedia.Logic.WorldModel.LedgerWithdrawal
public import Mettapedia.Logic.TheoryModel.FiniteConsequence

/-!
# The memory of a ledger responsible for one question

An observer may add any finite batch of declarations or withdraw a
permitted copy, repeatedly; the only visible output is the verdict
for a specified question. Apply the all-model ledger theorem to its
maximal countertheories. Compactness licenses testing on finite ledgers
even though the separating countertheories need not be finite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.QuestionLedger

open Mettapedia.Logic.TheoryModel
open CommitmentLedger LedgerWithdrawal CountermodelProfiles SeparatingCatalogues

variable {M S : Type*} [DecidableEq S] (sat : M → S → Prop) (q : S) (K : Set S)

/-- Equality of one verdict after every permitted finite conversation. -/
def same (x y : Multiset S) :=
  ∀ actions : List (Edit S), (∀ a ∈ actions, a.Permitted K) →
    (Entails sat (support (run actions x)) q ↔ Entails sat (support (run actions y)) q)

noncomputable def memory := key (accepts sat q) K

theorem append_add (actions : List (Edit S)) (x more : Multiset S) :
    run (actions ++ [.add more]) x = run actions x + more := by
  induction actions generalizing x with
  | nil => rfl
  | cons a rest ih =>
    rw [List.cons_append,run,run,ih]

omit [DecidableEq S] in
theorem finite_support {E : Set S} (finite : E.Finite) : ∃ batch : Multiset S, support batch = E := by
  refine ⟨finite.toFinset.val,?_⟩
  ext a
  exact finite.mem_toFinset

/-- Changing the question commutes with any restriction on histories
    that still permits appending a finite batch. In particular we need
    not increase a withdrawal budget. -/
theorem restrict_models (closed : chainClosed sat) (compact : FiniteConsequence.compact sat)
    (legal : List (Edit S) → Prop) (add : ∀ l, legal l → ∀ more, legal (l ++ [.add more]))
    (x y : Multiset S) :
    (∀ l, legal l →
      models (accepts sat q) (support (run l x)) = models (accepts sat q) (support (run l y))) ↔
    (∀ l, legal l →
      (Entails sat (support (run l x)) q ↔ Entails sat (support (run l y)) q)) := by
  constructor
  · intro test actions permitted
    have eq := (models_iff sat q closed ..).mp (test actions permitted)
    rw [← verdict,← verdict,eq]
  intro verdicts actions permitted
  rw [models_iff sat q closed,eq_iff,← FiniteConsequence.finite_test sat compact]
  intro E finite
  obtain ⟨batch,rfl⟩ := finite_support finite
  have result := verdicts _ (add actions permitted batch)
  rwa [append_add,append_add,support_add,support_add] at result

omit [DecidableEq S] in
theorem grant (actions : List (Edit S)) (permitted : ∀ a ∈ actions, a.Permitted K)
    (batch : Multiset S) : ∀ a ∈ actions ++ [.add batch], a.Permitted K := by
  intro a m
  rcases List.mem_append.mp m with used | last
  · exact permitted a used
  rw [List.mem_singleton] at last
  subst a
  trivial

/-- No other verdict (even on a second sentence) is assumed. -/
theorem memory_iff (closed : chainClosed sat) (compact : FiniteConsequence.compact sat)
    (x y : Multiset S) :
    memory sat q K x = memory sat q K y ↔ same sat q K x y := by
  unfold memory
  rw [key_eq_iff]
  exact restrict_models sat q closed compact _ (grant K) x y

def within (budget : ℕ) (x y : Multiset S) :=
  ∀ actions : List (Edit S), (∀ a ∈ actions, a.Permitted K) → withdrawals actions ≤ budget →
    (Entails sat (support (run actions x)) q ↔ Entails sat (support (run actions y)) q)

theorem bounded_iff (closed : chainClosed sat) (compact : FiniteConsequence.compact sat)
    (budget : ℕ) (x y : Multiset S) :
    within sat q K budget x y ↔
      ∀ m : CounterTheory sat q,
        boundedView (accepts sat q) K budget x m = boundedView (accepts sat q) K budget y m := by
  have cost (l : List (Edit S)) (batch : Multiset S) :
      withdrawals (l ++ [.add batch]) = withdrawals l := by
    induction l with
    | nil => rfl
    | cons h t ih => cases h <;> simp only [List.cons_append,withdrawals,ih]
  rw [← sameWithin_iff]
  unfold within SameWithin
  simp only [← and_imp]
  exact (restrict_models sat q closed compact
    (fun l => (∀ a ∈ l, a.Permitted K) ∧ withdrawals l ≤ budget)
    (fun l ok batch => ⟨grant K l ok.1 batch,by rw [cost]; exact ok.2⟩) x y).symm

/-- Asking each question separately after arbitrary edits recovers
    exactly the same distinctions as observing the whole model class. -/
theorem whole (x y : Multiset S) :
    (∀ p, same sat p K x y) ↔ key sat K x = key sat K y := by
  rw [key_eq_iff]
  constructor
  · intro test edits perm
    exact (all_answers sat ..).mp (fun p => test p edits perm)
  intro models p edits perm
  exact (all_answers sat ..).mpr (models _ perm) p

omit [DecidableEq S] in
theorem finite_language [Finite S] :
    chainClosed sat ∧ FiniteConsequence.compact sat := by
  constructor
  · intro C sub chain nonempty
    obtain ⟨U,m,inc⟩ :=
      chain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion
        nonempty (Set.toFinite (⋃₀ C)) (Set.Subset.refl _)
    rw [Set.Subset.antisymm inc (Set.subset_sUnion_of_mem m)]
    exact sub m
  exact fun Γ _ h => ⟨Γ,Set.Subset.refl _,Set.toFinite _,h⟩

def capped (b : ℕ) (L : Multiset S) (p : S) := min (L.count p) (b+1)

/-- A sufficient (not generally least) representation when only
    the current support matters. It evolves with the remaining budget. -/
theorem capped_run (actions : List (Edit S)) {b : ℕ} {x y : Multiset S}
    (initial : capped b x = capped b y) (fits : withdrawals actions ≤ b) :
    capped (b - withdrawals actions) (run actions x) =
      capped (b - withdrawals actions) (run actions y) := by
  induction actions generalizing b x y with
  | nil => exact initial
  | cons a rest ih =>
    rw [run,run]
    cases a with
    | add z =>
      rw [withdrawals_cons_add] at fits ⊢
      apply ih _ fits
      funext i
      have old := congrFun initial i
      simp only [capped, Edit.apply, Multiset.count_add] at old ⊢
      omega
    | withdraw p =>
      rw [withdrawals_cons_withdraw] at fits ⊢
      have next : withdrawals rest ≤ b-1 := by omega
      rw [show b - (withdrawals rest + 1) = b-1-withdrawals rest by omega]
      apply ih _ next
      funext i
      have old := congrFun initial i
      simp only [capped, Edit.apply] at old ⊢
      by_cases h : i = p
      · subst i
        rw [Multiset.count_erase_self,Multiset.count_erase_self]
        omega
      rw [Multiset.count_erase_of_ne h, Multiset.count_erase_of_ne h]
      omega

theorem capped_sufficient {b : ℕ} {x y : Multiset S}
    (initial : capped b x = capped b y) :
    within sat q K b x y := by
  intro actions _ fits
  have eq := capped_run actions initial fits
  have endpoints : support (run actions x) = support (run actions y) := by
    ext i
    have old := congrFun eq i
    simp only [support, Set.mem_ofPred_eq,← Multiset.count_pos,capped] at old ⊢
    omega
  rw [endpoints]

namespace Independent

/-- All assignments are allowed. The other coordinates may be
    added and withdrawn arbitrarily, but cannot settle this one. -/
def holds (w : Set S) (p : S) := p ∈ w

theorem asks (x : Multiset S) : Entails holds (support x) q ↔ 0 < x.count q := by
  rw [Multiset.count_pos]
  exact ⟨fun h => h (m := support x) (fun _ m => m),fun mem _ known => known mem⟩

theorem preserve (actions : List (Edit S)) (x y : Multiset S) (equal : x.count q = y.count q) :
    (run actions x).count q = (run actions y).count q := by
  induction actions generalizing x y with
  | nil => exact equal
  | cons a rest ih =>
    rw [run,run]
    apply ih
    cases a with
    | add z => simp [Edit.apply,equal]
    | withdraw p =>
      by_cases eq : q = p
      · subst p
        simp [Edit.apply,Multiset.count_erase_self,equal]
      simp only [Edit.apply,Multiset.count_erase_of_ne eq,equal]

theorem precisely (x y : Multiset S) :
    same holds q Set.univ x y ↔ x.count q = y.count q := by
  constructor
  · intro test
    have threshold (n : ℕ) : n < x.count q ↔ n < y.count q := by
      have diff := test (withdrawList (List.replicate n q))
        (withdrawList_permitted _ (fun _ _ => Set.mem_univ _))
      rw [asks,asks,count_run_withdrawList,count_run_withdrawList] at diff
      simpa using diff
    exact Nat.le_antisymm (Nat.le_of_not_gt fun h => (Nat.lt_irrefl _) ((threshold _).mp h))
      (Nat.le_of_not_gt fun h => (Nat.lt_irrefl _) ((threshold _).mpr h))
  intro e actions _
  rw [asks,asks,preserve q actions _ _ e]

theorem smaller :
    memory holds true Set.univ {true} = memory holds true Set.univ {true,false} ∧
    key (holds (S := Bool)) Set.univ {true} ≠ key holds Set.univ {true,false} := by
  obtain ⟨closed,comp⟩ := finite_language (holds (S := Bool))
  constructor
  · rw [memory_iff _ _ _ closed comp,precisely]
    decide
  intro eq
  have wrong := (precisely false ..).mp ((whole ..).mpr eq false)
  cases wrong

end Independent

end Mettapedia.Logic.WorldModel.QuestionLedger
