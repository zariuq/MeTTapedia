module

public import Mettapedia.Logic.WorldModel.QuestionLedger
public import Mettapedia.TypeTheory.BubbleCatalogueCapacity

/-!
# One question can force the entire private ledger

A ledger records equalities between disjoint pairs of fresh, closed
base types. The public question compares the same two anchor types
throughout. Any one new equation is insufficient to reveal an entry.
Two separately supplied equations can link its endpoints to the anchors.
The resulting test after single-copy withdrawals recovers multiplicity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.BubbleQuestionLedger

open Mettapedia.Logic.TheoryModel
open Mettapedia.Logic.WorldModel CommitmentLedger LedgerWithdrawal
open BubbleWeakness BubbleCatalogueCapacity Set

open scoped Classical

/-- The compactness and chain assumptions of the ledger theorem are
    theorems of this subject, not new requirements on a configuration. -/
theorem memory_iff (q : Formula) (K : Set Formula) (L R : Multiset Formula) :
    QuestionLedger.memory strictSat q K L = QuestionLedger.memory strictSat q K R ↔
      ∀ edits : List (Edit Formula), (∀ a ∈ edits, a.Permitted K) →
        (BubbleConversion.Convertible (fun x y => (x,y) ∈ run edits L) q.1 q.2 ↔
        BubbleConversion.Convertible (fun x y => (x,y) ∈ run edits R) q.1 q.2) := by
  rw [QuestionLedger.memory_iff _ _ _ BubbleCatalogue.chains BubbleCatalogue.compact]
  unfold QuestionLedger.same
  apply forall_congr'
  intro edits
  apply forall_congr'
  intro _
  rw [convertible_iff_entails,convertible_iff_entails]
  rfl

def fact (i : ℕ) : Formula := (symbol (2*i),symbol (2*i+1))
def joinLeft (i : ℕ) : Formula := (anchor false,(fact i).1)
def joinRight (i : ℕ) : Formula := ((fact i).2,anchor true)
def bridges (i : ℕ) : Multiset Formula := {joinLeft i,joinRight i}

def ledger (counts : Multiset ℕ) := counts.map fact

def localFacts (L : Multiset Formula) :=
  ∀ p ∈ L, ∃ i, p = fact i

theorem own (xs : Multiset ℕ) : localFacts (ledger xs) := by
  intro p h
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
  exact ⟨i,rfl⟩

theorem fact_inj : Function.Injective fact := by
  intro i j e
  simp [fact,symbol] at e
  omega

noncomputable def tag (b : Bool) (x : Term) : Bool := decide (x = anchor b)

noncomputable def isolate (b : Bool) : Model where
  rel x y := tag b x = tag b y
  equivalence := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  compatible := by
    intro x y step
    cases step with
    | root h => exact h
    | _ => cases b <;> simp [tag,anchor]

def direct (p : Formula) :=
  p = question ∨ p = (anchor true,anchor false)

private theorem free_anchor {p : Formula} (h : ¬ direct p) :
    ∃ b, p.1 ≠ anchor b ∧ p.2 ≠ anchor b := by
  by_contra! no
  have left := no false
  have right := no true
  apply h
  unfold direct question
  have diff : anchor false ≠ anchor true := by simp [anchor]
  rcases p with ⟨x,y⟩
  simp only [Prod.mk.injEq]
  simp only at left right
  grind

/-- Even when chosen after earlier withdrawals, a single additional
    equation (not just one of the displayed bridges) can do nothing
    unless it equates the two anchors directly. -/
theorem one_equation {L : Multiset Formula} (privateOnly : localFacts L) (p : Formula) :
    Entails strictSat (insert p (support L)) question ↔ direct p := by
  constructor
  · intro test
    by_contra no
    obtain ⟨b,one,two⟩ := free_anchor no
    have model : isolate b ∈ models strictSat (insert p (support L)) := by
      rintro s (rfl|m)
      · change tag b s.1 = tag b s.2
        simp [tag,one,two]
      obtain ⟨i,rfl⟩ := privateOnly _ m
      change tag b (symbol (2*i)) = tag b (symbol (2*i+1))
      cases b <;> simp [tag,anchor,symbol]
    have eq : tag b (anchor false) = tag b (anchor true) := test model
    cases b <;> simp [tag,anchor] at eq
  rintro (rfl|rfl) m ok
  · exact ok (.inl rfl)
  exact m.equivalence.symm (ok (.inl rfl))

/-- Both bridges together test exactly one stored equality. -/
theorem two_equations {L : Multiset Formula} (privateOnly : localFacts L) (i : ℕ) :
    Entails strictSat (support (L + bridges i)) question ↔ fact i ∈ L := by
  rw [support_add]
  constructor
  · intro test
    by_contra absent
    let x : BubbleCatalogueCapacity.Stream := fun n => decide (n = 2*i+1)
    have model : witness x ∈ models strictSat (support L ∪ support (bridges i)) := by
      rw [models_union]
      constructor
      · intro p m
        obtain ⟨j,rfl⟩ := privateOnly _ m
        have ne : j ≠ i := fun e => absent (e ▸ (show fact j ∈ L from m))
        change x (2*j) = x (2*j+1)
        simp only [x]
        rw [decide_eq_false (by omega : 2*j ≠ 2*i+1),
          decide_eq_false (by omega : 2*j+1 ≠ 2*i+1)]
      intro p m
      have alternatives : p = joinLeft i ∨ p = joinRight i := by
        simpa [support,bridges] using m
      rcases alternatives with rfl|rfl
      · change false = x (2*i)
        simp [x]
      change x (2*i+1) = true
      simp [x]
    exact separates x (test model)
  intro member m ok
  have l : m.rel (anchor false) (fact i).1 :=
    ok (show joinLeft i ∈ support L ∪ support (bridges i) from .inr (by simp [support,bridges]))
  have h : m.rel (fact i).1 (fact i).2 :=
    ok (show fact i ∈ support L ∪ support (bridges i) from .inl member)
  have r : m.rel (fact i).2 (anchor true) :=
    ok (show joinRight i ∈ support L ∪ support (bridges i) from .inr (by simp [support,bridges]))
  exact m.equivalence.trans (m.equivalence.trans l h) r

theorem multiplicity (xs : Multiset ℕ) (i : ℕ) : (ledger xs).count (fact i) = xs.count i := by
  by_cases m : i ∈ xs
  · exact Multiset.count_map_eq_count fact xs fact_inj.injOn i m
  have none : fact i ∉ ledger xs := by
    intro h
    obtain ⟨j,hj,e⟩ := Multiset.mem_map.mp h
    exact m (fact_inj e ▸ hj)
  rw [Multiset.count_eq_zero.mpr none,Multiset.count_eq_zero.mpr m]

theorem still_local {L : Multiset Formula} (h : localFacts L) (remove : List Formula) :
    localFacts (run (withdrawList remove) L) := by
  induction remove generalizing L with
  | nil => exact h
  | cons p rest ih =>
    exact ih fun x hx => h _ (Multiset.mem_of_le (Multiset.erase_le p L) hx)

def experiment (i n : ℕ) : List (Edit Formula) :=
  withdrawList (List.replicate n (fact i)) ++ [.add {joinLeft i}, .add {joinRight i}]

theorem can_probe (i n : ℕ) :
    ∀ a ∈ experiment i n, a.Permitted (Set.range fact) := by
  intro a m
  rcases List.mem_append.mp m with first|last
  · apply withdrawList_permitted _ _ a first
    intro p hp
    exact ⟨i,(List.eq_of_mem_replicate hp).symm⟩
  simp at last
  rcases last with rfl|rfl <;> trivial

theorem experiment_iff (xs : Multiset ℕ) (i n : ℕ) :
    Entails strictSat (support (run (experiment i n) (ledger xs))) question ↔ n < xs.count i := by
  have execution : ∀ (actions : List (Edit Formula)) (L : Multiset Formula),
      run (actions ++ [.add {joinLeft i},.add {joinRight i}]) L =
        run actions L + bridges i := by
    intro actions L
    induction actions generalizing L with
    | nil => simp [run,Edit.apply,bridges,add_assoc]
    | cons a rest ih => exact ih _
  rw [experiment,execution,two_equations (still_local (own _) _),← Multiset.count_pos,
    count_run_withdrawList,multiplicity]
  simp

theorem determine {xs ys : Multiset ℕ}
    (agree : ∀ i n, Entails strictSat (support (run (experiment i n) (ledger xs))) question ↔
      Entails strictSat (support (run (experiment i n) (ledger ys))) question) : xs = ys := by
  apply Multiset.ext'
  intro i
  have cutoff (n : ℕ) : n < xs.count i ↔ n < ys.count i :=
    (experiment_iff xs i n).symm.trans ((agree i n).trans (experiment_iff ys i n))
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h => (Nat.lt_irrefl _) ((cutoff _).mp h))
    (Nat.le_of_not_gt fun h => (Nat.lt_irrefl _) ((cutoff _).mpr h))

theorem all_counts (xs ys : Multiset ℕ) :
    QuestionLedger.memory strictSat question (Set.range fact) (ledger xs) =
      QuestionLedger.memory strictSat question (Set.range fact) (ledger ys) ↔ xs = ys := by
  constructor
  · intro equal
    have same := (QuestionLedger.memory_iff _ _ _ BubbleCatalogue.chains
      BubbleCatalogue.compact _ _).mp equal
    exact determine (fun i n => same _ (can_probe i n))
  rintro rfl
  rfl

/-- A party may connect only its own anchor. Both can withdraw
    private copies. They use the same rule language and query. -/
def join : Bool → ℕ → Formula
  | false => joinLeft
  | true => joinRight

def permitted (team : Set Bool) : Edit Formula → Prop
  | .add batch => ∀ p ∈ batch, ∃ b ∈ team, ∃ i, p = join b i
  | .withdraw p => p ∈ Set.range fact

def indistinguishable (team : Set Bool) (x y : Multiset ℕ) :=
  ∀ actions, (∀ a ∈ actions, permitted team a) →
    (Entails strictSat (support (run actions (ledger x))) question ↔
      Entails strictSat (support (run actions (ledger y))) question)

theorem private_model (b : Bool) (xs : Multiset ℕ) :
    witness (fun _ => b) ∈ models strictSat (support (ledger xs)) := by
  intro p h
  obtain ⟨i,rfl⟩ := own xs p h
  rfl

theorem private_run {team : Set Bool} {b : Bool} (one : ∀ a ∈ team, a = b)
    (actions : List (Edit Formula)) (ok : ∀ a ∈ actions, permitted team a)
    (L : Multiset Formula) (fixed : witness (fun _ => b) ∈ models strictSat (support L)) :
    witness (fun _ => b) ∈ models strictSat (support (run actions L)) := by
  induction actions generalizing L with
  | nil => exact fixed
  | cons a rest ih =>
    rw [run]
    apply ih (fun z m => ok _ (List.mem_cons_of_mem _ m))
    cases a with
    | withdraw p => exact fun _ h => fixed (Multiset.mem_of_le (Multiset.erase_le p L) h)
    | add batch =>
      rw [Edit.apply,support_add,models_union]
      refine ⟨fixed,?_⟩
      intro p m
      obtain ⟨s,inTeam,i,rfl⟩ := ok _ List.mem_cons_self p m
      rw [one s inTeam]
      cases b <;> rfl

theorem alone {team : Set Bool} (smaller : team ≠ Set.univ) (x : Multiset ℕ)
    (actions : List (Edit Formula)) (ok : ∀ a ∈ actions, permitted team a) :
    ¬ Entails strictSat (support (run actions (ledger x))) question := by
  have yes : ∃ b, ∀ a ∈ team, a = b := by
    by_cases h : true ∈ team
    · refine ⟨true,?_⟩
      rintro (_|_) m
      · exact (smaller (Set.eq_univ_of_forall (by rintro (_|_) <;> assumption))).elim
      rfl
    refine ⟨false,?_⟩
    rintro (_|_) m
    · rfl
    contradiction
  obtain ⟨b,one⟩ := yes
  exact fun proof => separates _ (proof (private_run one actions ok _ (private_model b x)))

theorem shared (i n : ℕ) :
    ∀ a ∈ experiment i n, permitted univ a := by
  intro a m
  rcases List.mem_append.mp m with first|last
  · obtain ⟨p,h,rfl⟩ := List.mem_map.mp first
    exact ⟨i,(List.eq_of_mem_replicate h).symm⟩
  simp at last
  rcases last with rfl|rfl
  · intro p h
    exact ⟨false,mem_univ _,i,Multiset.mem_singleton.mp h⟩
  intro p h
  exact ⟨true,mem_univ _,i,Multiset.mem_singleton.mp h⟩

/-- Either channel used alone is uninformative. Their authorized
    interaction distinguishes *every* two different ledgers. -/
theorem coalition (team : Set Bool) (x y : Multiset ℕ) :
    indistinguishable team x y ↔ team ≠ univ ∨ x = y := by
  by_cases full : team = univ
  · subst team
    constructor
    · intro same
      right
      exact determine (fun i n => same _ (shared i n))
    rintro (no|rfl)
    · contradiction
    exact fun _ _ => Iff.rfl
  exact ⟨fun _ => Or.inl full,fun _ actions ok =>
    iff_of_false (alone full x actions ok) (alone full y actions ok)⟩

open Mettapedia.Logic.HOL.Embedding.SimpleSliceOfDependent

def wellSorted (p : Formula) :=
  HasType [] p.1 .univ ∧ HasType [] p.2 .univ

theorem typed (i : ℕ) :
    wellSorted question ∧ wellSorted (fact i) ∧ wellSorted (joinLeft i) ∧ wellSorted (joinRight i) :=
  ⟨⟨.base _,.base _⟩,⟨.base _,.base _⟩,⟨.base _,.base _⟩,⟨.base _,.base _⟩⟩

theorem duplicated : indistinguishable {false} {0} {0,0} ∧
    indistinguishable {true} {0} {0,0} ∧
    ¬ indistinguishable univ {0} {0,0} := by
  simp only [coalition]
  exact ⟨.inl (fun eq => by
      have m := eq.symm ▸ (mem_univ true)
      cases m), .inl (fun eq => by
      have m := eq.symm ▸ (mem_univ false)
      cases m), by simp⟩

theorem within_budget (q : Formula) (K : Set Formula) (budget : ℕ) (x y : Multiset Formula) :
    QuestionLedger.within strictSat q K budget x y ↔
      ∀ m : CountermodelProfiles.CounterTheory strictSat q,
        boundedView (CountermodelProfiles.accepts strictSat q) K budget x m =
        boundedView (CountermodelProfiles.accepts strictSat q) K budget y m :=
  QuestionLedger.bounded_iff strictSat q K BubbleCatalogue.chains
    BubbleCatalogue.compact budget x y

theorem experiment_cost (i n : ℕ) : withdrawals (experiment i n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [experiment, List.replicate_succ, withdrawList, List.map_cons,List.cons_append,
      withdrawals]
    exact congrArg Nat.succ ih

/-- For disjoint private pairs the saturated count vector is also
    *necessary*, despite there being just one visible verdict. -/
theorem sharp_cap (b : ℕ) (xs ys : Multiset ℕ) :
    QuestionLedger.within strictSat question (Set.range fact) b (ledger xs) (ledger ys) ↔
      QuestionLedger.capped b xs = QuestionLedger.capped b ys := by
  constructor
  · intro test
    funext i
    have cutoff (n : ℕ) (afford : n ≤ b) : n < xs.count i ↔ n < ys.count i :=
      (experiment_iff xs i n).symm.trans
        ((test _ (can_probe i n) (by rwa [experiment_cost])).trans (experiment_iff ys i n))
    unfold QuestionLedger.capped
    have one := cutoff (min b (xs.count i)) (min_le_left ..)
    have two := cutoff (min b (ys.count i)) (min_le_left ..)
    omega
  intro clipped
  apply QuestionLedger.capped_sufficient
  funext p
  by_cases h : p ∈ Set.range fact
  · obtain ⟨i,rfl⟩ := h
    unfold QuestionLedger.capped
    rw [multiplicity,multiplicity]
    exact congrFun clipped i
  have absent (us) : p ∉ ledger us := fun m => h (by
    obtain ⟨j,rfl⟩ := own us _ m
    exact ⟨_,rfl⟩)
  simp [QuestionLedger.capped,Multiset.count_eq_zero.mpr (absent xs),
    Multiset.count_eq_zero.mpr (absent ys)]

end Mettapedia.TypeTheory.BubbleQuestionLedger
