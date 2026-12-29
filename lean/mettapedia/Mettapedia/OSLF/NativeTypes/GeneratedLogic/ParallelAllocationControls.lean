module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ParallelAllocation
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.FreshExtensionControls
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.UniformBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Parallel ticket requests

The sites may have identical bodies. Serving one request cannot erase a
second copy. The finite pool test counts available names, independently
of how an execution orders its sites. With an unbounded pool there is an
infinite fan of possible tickets. An invariant of cardinality nevertheless
decides nested fixed points about the size of the bag.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Allocation.Controls

open Entry UniformBounds

/-- All sites request tickets. Each successful opening is labelled by
the atom assigned to that occurrence. -/
def layout (sites : Finset ℕ) (pick : ℕ → ℕ) (d : Finset ℕ) : Bag :=
  ∑ i ∈ sites, if i ∈ d then ({ticket (pick i)} : Bag) else {Entry.request}

def waiting (sites : Finset ℕ) : Bag :=
  ∑ _i ∈ sites, ({Entry.request} : Bag)

def pooled (names : Finset ℕ) : Allocation ℕ Bag :=
  {tickets with policy := fun w n => n ∈ names ∧ n ∉ w}

theorem layout_batch (names sites : Finset ℕ) (pick : ℕ → ℕ) :
    (pooled names).Batch desk pick sites (layout sites pick) := by
  induction sites using Finset.induction_on with
  | empty =>
    have zero : layout ∅ pick = fun _ => 0 := by funext d; simp [layout]
    rw [zero]
    exact .keep 0
  | @insert i sites fresh ih =>
    have join := Batch.join (Batch.request (A := pooled names) (S := desk)
      (pick := pick) (p := {Entry.request}) (k := fun n => {ticket n}) i
      (.root ⟨rfl, rfl⟩)) ih (by simpa using fresh)
    have decompose : layout (insert i sites) pick = fun d =>
        (pooled names).parallel (if i ∈ d then {ticket (pick i)} else {Entry.request})
          (layout sites pick d) := by
      funext d
      simp only [layout, Finset.sum_insert fresh]
      rfl
    rw [decompose]
    simpa only [Finset.singleton_union] using join

def EveryOrder (names w sites : Finset ℕ) : Prop :=
  ∃ choice : ℕ → ℕ, ∀ xs, xs.Perm sites.toList →
    (pooled names).Issues desk choice xs (w, waiting sites)
      (w ∪ sites.image choice, layout sites choice sites)

theorem everyOrder_iff (names w sites : Finset ℕ) :
    EveryOrder names w sites ↔ sites.card ≤ (names \ w).card := by
  exact every_order_iff (A := pooled names) (S := desk) (I := sites)
    (fun _ _ => Iff.rfl) (fun _ _ => ⟨rfl, rfl⟩) (layout sites) (layout_batch names sites)
    (fun _ => by simp [layout, waiting])

theorem three_tickets : EveryOrder {0, 1, 2, 3} {1} {11, 12, 13} := by
  rw [everyOrder_iff]
  decide

theorem two_left : ¬ EveryOrder {0, 1, 2, 3} {1, 3} {11, 12, 13} := by
  rw [everyOrder_iff]
  decide

/-- A reservation or an ordinary filing preserves the number of entries
in the bag, even when the request is nested in an arbitrary context. -/
theorem same_size {x y : Finset ℕ × Bag} {l : StepLabel}
    (edge : tickets.Step desk x l y) : y.2.card = x.2.card := by
  cases edge with
  | ordinary step =>
    obtain ⟨_, n, rest, rfl, rfl⟩ := step
    simp
  | @issue w p _ k a action _ _ _ =>
    change (k a).card = p.card
    induction action with
    | root h =>
      obtain ⟨rfl, rfl⟩ := h
      simp
    | left parts _ ih =>
      obtain ⟨_, rfl⟩ := parts
      simp [tickets, ih]
    | right parts _ ih =>
      obtain ⟨_, rfl⟩ := parts
      simp [tickets, ih]

def several : Set (Finset ℕ × Bag) := {s | 2 ≤ s.2.card}

/-- A term name on this desk can only denote a singleton. -/
def observations : Observations where
  named _ := some false
  typed τ := some (decide (τ = .base "Bag"))

theorem valid : Valid (tickets.running desk) several observations where
  closed := by
    intro x label y inside _ edge
    change 2 ≤ y.2.card
    rw [same_size edge]
    exact inside
  named := by
    intro x name b inside found
    change some false = some b at found
    cases found
    have size : 2 ≤ x.2.card := inside
    constructor
    · rintro ⟨entry, singleton, _⟩
      simp [singleton] at size
    · intro h
      cases h
  typed := by
    intro x type b _ found
    simp only [observations, Option.some.injEq] at found
    subst b
    simp [running, desk]

/-- Can the same named singleton be visited infinitely often? -/
def repeats (term : MeTTaIL.Syntax.Pattern) : Formula 0 :=
  .nu (.mu (.or (.and (.is term) (.possibly .any (.var 1))) (.possibly .any (.var 0))))

theorem no_repeated_singleton {x : Finset ℕ × Bag} (large : 2 ≤ x.2.card)
    (term : MeTTaIL.Syntax.Pattern) : ¬ (tickets.running desk).sat Env.closed (repeats term) x := by
  exact fun h => Bool.false_ne_true
    ((answer_iff valid (repeats term) (b := false) rfl (x := x) large).mp h)

/-- The dual universal safety question also has a uniform answer. -/
theorem avoids_singleton {x : Finset ℕ × Bag} (large : 2 ≤ x.2.card)
    (term : MeTTaIL.Syntax.Pattern) :
    (tickets.running desk).sat Env.closed
      (.nu (.and (.isNot term) (.allButFewer 1 .forward .any (.var 0)))) x := by
  exact (answer_iff valid _ (b := true) rfl (x := x) large).mpr rfl

/-- A past step would need another closure proof. -/
theorem past_open (term : MeTTaIL.Syntax.Pattern) :
    answer observations (.sometimeBefore .any (.is term)) = none := rfl

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Allocation.Controls
