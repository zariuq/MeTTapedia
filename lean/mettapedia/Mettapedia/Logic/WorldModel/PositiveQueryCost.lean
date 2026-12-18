module

public import Mettapedia.Logic.WorldModel.Satisfaction
public import Mettapedia.Logic.Metaphysics.ObservableReports

/-!
# Resolving a question with positive tests

A target hypothesis is compatible with the evidence and predicts yes
on every allowed probe. A successful adaptive experiment must therefore
eliminate every rival along its all-yes execution. Conversely such a
list of probes gives an experiment stopping at the first no. Both cost
and permission concern actual paths in the remaining possibilities.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.PositiveQueryCost

open Mettapedia.Logic.Metaphysics.Ultrainfinite DecisionTree
open Mettapedia.Logic.TheoryModel

def asked (d : DecisionTree Bool) (x : ℕ → Bool) := (d.trace x).map Prod.fst

theorem asked_query (i : ℕ) (l r : DecisionTree Bool) (x : ℕ → Bool) :
    asked (.query i l r) x = i :: cond (x i) (asked r x) (asked l x) := by
  cases h : x i <;> simp [asked, DecisionTree.trace,h]

theorem replay {d : DecisionTree Bool} {x y : ℕ → Bool}
    (same : ∀ i ∈ asked d x, y i = x i) : d.run y = d.run x := by
  have yes : Agrees y (d.trace x) := fun p m =>
    (same p.1 (List.mem_map_of_mem m)).trans ((trace_sound d x).2 p m)
  exact ((trace_sound d x).1.replay yes).2

def allYes : List ℕ → DecisionTree Bool
  | [] => .answer true
  | i :: rest => .query i (.answer false) (allYes rest)

theorem succeeds (tests : List ℕ) (x : ℕ → Bool) :
    (allYes tests).run x = true ↔ ∀ i ∈ tests, x i = true := by
  induction tests with
  | nil => simp [allYes,run]
  | cons i tests ih => cases e : x i <;> simp [allYes,run,ih,e]

theorem bounded (tests : List ℕ) (x : ℕ → Bool) :
    (asked (allYes tests) x).IsPrefix tests := by
  induction tests with
  | nil => exact ⟨[],rfl⟩
  | cons i tests ih =>
    cases e : x i
    · exact ⟨tests,by simp [asked,DecisionTree.trace,allYes,e]⟩
    obtain ⟨tail,ok⟩ := ih
    unfold asked at ok
    exact ⟨tail,by simp [asked,DecisionTree.trace,allYes,e,ok]⟩

variable {M : Type*} (live : Set M) (target : M → Prop)
    (read : M → ℕ → Bool) (allowed : Set ℕ)

def positive :=
  (∃ h ∈ live, target h) ∧ ∀ h ∈ live, target h → ∀ i ∈ allowed, read h i = true

def feasible (budget : ℕ) :=
  ∃ d : DecisionTree Bool, ∀ h ∈ live,
    (d.run (read h) = true ↔ target h) ∧ (asked d (read h)).length ≤ budget ∧
    ∀ i ∈ asked d (read h), i ∈ allowed

def certifies (tests : List ℕ) :=
  (∀ i ∈ tests, i ∈ allowed) ∧ ∀ h ∈ live, (∀ i ∈ tests, read h i = true) → target h

theorem of_certificate {n : ℕ} (yes : positive live target read allowed)
    (tests : List ℕ) (short : tests.length ≤ n)
    (cert : certifies live target read allowed tests) :
    feasible live target read allowed n := by
  refine ⟨allYes tests,?_⟩
  intro h m
  have within := bounded tests (read h)
  exact ⟨(succeeds ..).trans ⟨cert.2 h m, fun y i seen => yes.2 h m y i (cert.1 _ seen)⟩,
    within.length_le.trans short,fun i j => cert.1 i (within.subset j)⟩

/-- No adaptive strategy buys a smaller worst-case budget under the
    positive-prediction hypothesis. It may still stop early on a rival. -/
theorem feasible_iff (n : ℕ) (yes : positive live target read allowed) :
    feasible live target read allowed n ↔
      ∃ tests : List ℕ, tests.length ≤ n ∧ certifies live target read allowed tests := by
  constructor
  · rintro ⟨d,works⟩
    obtain ⟨h,m,t⟩ := yes.1
    obtain ⟨right,short,permitted⟩ := works h m
    refine ⟨asked d (read h),short,permitted,?_⟩
    intro k other agreed
    apply (works k other).1.mp
    have eq : d.run (read k) = d.run (read h) :=
      replay (fun i used => (agreed _ used).trans (yes.2 h m t _ (permitted i used)).symm)
    exact eq.trans (right.mpr t)
  rintro ⟨tests,short,cert⟩
  exact of_certificate live target read allowed yes tests short cert

/-- Reading a proposed sentence is a hypothetical observation of
    satisfaction in one fixed model. This is not a decision procedure
    for arbitrary semantic predicates. -/
theorem consequence_iff {S : Type*} (sat : M → S → Prop) (B : Set S) (q : S)
    (probe : ℕ → S) (n : ℕ) (realizes : ∀ h i, read h i = true ↔ sat h (probe i))
    (available : ∃ h ∈ models sat B, sat h q)
    (predicts : ∀ i ∈ allowed, Entails sat (insert q B) (probe i)) :
    feasible (models sat B) (fun h => sat h q) read allowed n ↔
      ∃ tests : List ℕ, tests.length ≤ n ∧ (∀ i ∈ tests, i ∈ allowed) ∧
        Entails sat (B ∪ probe '' {i | i ∈ tests}) q := by
  have yes : positive (models sat B) (fun h => sat h q) read allowed := by
    refine ⟨available,?_⟩
    intro h m t i hi
    apply (realizes h i).mpr
    apply predicts i hi (m := h)
    rintro a (rfl|known)
    · exact t
    exact m known
  rw [feasible_iff _ _ _ _ n yes]
  refine exists_congr fun tests => and_congr_right fun _ => ?_
  unfold certifies
  apply and_congr_right
  intro _
  constructor
  · intro test h m
    rw [models_union] at m
    exact test h m.1 fun i hi => (realizes h i).mpr (m.2 ⟨i,hi,rfl⟩)
  intro follows h m replies
  apply follows (m := h)
  rw [models_union]
  refine ⟨m,?_⟩
  rintro _ ⟨i,seen,rfl⟩
  exact (realizes h i).mp (replies i seen)

namespace Controls

def inverted (b : Bool) (_ : ℕ) := !b

theorem negative_answer :
    feasible Set.univ (· = true) inverted {0} 1 ∧
    ¬ ∃ l, certifies Set.univ (· = true) inverted {0} l := by
  constructor
  · refine ⟨.query 0 (.answer true) (.answer false),?_⟩
    rintro (_|_) _
    all_goals simp [asked,DecisionTree.trace,run,inverted]
  rintro ⟨_,h⟩
  cases h.2 false (Set.mem_univ _) (fun _ _ => rfl)

def tests (b : Bool × Bool) (i : ℕ) := if i = 0 then b.1 else b.2

theorem conjunction :
    feasible Set.univ (fun b => b = (true,true)) tests {0,1} 2 ∧
      asked (allYes [0,1]) (tests (false,true)) = [0] := by
  refine ⟨?_,rfl⟩
  have yes : positive Set.univ (fun b => b = (true,true)) tests {0,1} := by
    refine ⟨⟨_,Set.mem_univ _,rfl⟩,?_⟩
    rintro b _ rfl i _
    simp [tests]
  refine of_certificate _ _ _ _ yes [0,1] le_rfl ⟨by simp,?_⟩
  exact fun b _ eq => Prod.ext (eq 0 (by decide)) (eq 1 (by decide))

end Controls

end Mettapedia.Logic.WorldModel.PositiveQueryCost
