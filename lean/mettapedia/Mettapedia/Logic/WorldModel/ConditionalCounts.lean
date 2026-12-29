module

public import Mettapedia.Order.SupportedCounts
public import Mathlib.Data.Set.Lattice.Disjoint

/-!
# What counts of conditional answers reveal

A row admits a set of worlds. Under a new law it counts once if it
has at least one compatible world, not once per such world. Distinct
physical rows can have identical support. We ask about the *family*
of counts under independently chosen laws, not an irreversible stream
of increasingly restrictive updates.

The observer is analogous to a plausibility function with unnormalised
integer masses. Only the support of the two bags under comparison must
be finite. Neither the sets of worlds nor their powerset need be finite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.ConditionalCounts

open Classical Mettapedia.Order.SupportedCounts

noncomputable section

variable {W : Type*}

def possible (rows : Multiset (Set W)) := rows.filter Set.Nonempty

def hits (rows : Multiset (Set W)) (law : Set W) :=
  rows.countP fun s => (s ∩ law).Nonempty

theorem hits_possible (rows : Multiset (Set W)) (law : Set W) :
    hits (possible rows) law = hits rows law := by
  induction rows using Multiset.induction_on with
  | empty => rfl
  | cons s xs ih =>
    by_cases h : s.Nonempty
    · rw [possible, Multiset.filter_cons_of_pos _ h, hits, Multiset.countP_cons, hits,
          Multiset.countP_cons]
      exact congrArg (· + _) ih
    · have miss : ¬ (s ∩ law).Nonempty := fun meet => h (meet.mono Set.inter_subset_left)
      rw [possible, Multiset.filter_cons_of_neg _ h, hits, hits,
          Multiset.countP_cons, ite_eq_right miss, Nat.add_zero]
      exact ih

theorem total (rows : Multiset (Set W)) : hits rows Set.univ = (possible rows).card := by
  rw [hits, possible, ← Multiset.countP_eq_card_filter]
  apply Multiset.countP_congr rfl
  intro s _
  rw [Set.inter_univ]

/-- The excluded rows are exactly the nonempty supports below the cut. -/
theorem partition (rows : Multiset (Set W)) (cut : Set W) :
    hits rows cutᶜ + below (possible rows) cut = hits rows Set.univ := by
  rw [total, ← hits_possible, hits, below]
  have complement : (fun s : Set W => (s ∩ cutᶜ).Nonempty) = (fun s => ¬s ≤ cut) := by
    funext s
    apply propext
    exact ⟨fun ⟨w, hw, out⟩ sub => out (sub hw),
      fun h => by
        by_contra absent
        exact h (fun w hw => by_contra fun out => absent ⟨w, hw, out⟩)⟩
  rw [Nat.add_comm, Multiset.card_eq_countP_add_countP (fun s => s ≤ cut)]
  apply congrArg (fun n => _ + n)
  exact Multiset.countP_congr rfl fun s _ => congrFun complement s

/-- For *comparison* one total and complements of the supports
appearing on either side suffice. This does not assume the observers
know those supports before asking their first question. -/
theorem separate (xs ys : Multiset (Set W))
    (size : hits xs Set.univ = hits ys Set.univ)
    (test : ∀ s ∈ xs + ys, hits xs sᶜ = hits ys sᶜ) : possible xs = possible ys := by
  apply recover
  intro s belongs
  have raw : s ∈ xs + ys := by
    exact Multiset.mem_add.mpr ((Multiset.mem_add.mp belongs).imp
      (fun h => (Multiset.mem_filter.mp h).1) (fun h => (Multiset.mem_filter.mp h).1))
  have eq := (partition xs s).trans (size.trans (partition ys s).symm)
  rw [test s raw] at eq
  exact Nat.add_left_cancel eq

theorem hits_iff (xs ys : Multiset (Set W)) :
    (∀ law, hits xs law = hits ys law) ↔ possible xs = possible ys := by
  constructor
  · intro test
    exact separate xs ys (test _) (fun _ _ => test _)
  · intro same law
    rw [← hits_possible xs, ← hits_possible ys, same]

theorem counts_after (rows : Multiset (Set W)) (first second : Set W) :
    hits (rows.map (· ∩ first)) second = hits rows (first ∩ second) := by
  induction rows using Multiset.induction_on with
  | empty => rfl
  | cons s xs ih =>
    rw [Multiset.map_cons, hits, Multiset.countP_cons, hits, Multiset.countP_cons]
    simp only [Set.inter_assoc]
    exact congrArg (· + _) ih

/-- Two exclusive alternatives for one field versus two for another.
Each exact world sees one row on either side. Leaving just the second
field open separates them. -/
theorem partial_probe_stronger :
    let rows₁ : Multiset (Set (Bool × Bool)) :=
      {w | w.1 = true} ::ₘ {w | w.1 = false} ::ₘ 0
    let rows₂ : Multiset (Set (Bool × Bool)) :=
      {w | w.2 = true} ::ₘ {w | w.2 = false} ::ₘ 0
    let tell : Set (Bool × Bool) := {w | w.1 = true}
    hits rows₁ Set.univ = hits rows₂ Set.univ ∧
      (∀ w, hits rows₁ {w} = hits rows₂ {w}) ∧
      hits rows₁ tell = 1 ∧ hits rows₂ tell = 2 := by
  intro rows₁ rows₂ tell
  have hit {s t : Set (Bool × Bool)} (x : Bool × Bool) (a : x ∈ s) (b : x ∈ t) :
      (s ∩ t).Nonempty := ⟨x,a,b⟩
  have total₁ : ({w : Bool × Bool | w.1 = true} : Set _).Nonempty := ⟨(true,false),rfl⟩
  have total₂ : ({w : Bool × Bool | w.1 = false} : Set _).Nonempty := ⟨(false,true),rfl⟩
  have total₃ : ({w : Bool × Bool | w.2 = true} : Set _).Nonempty := ⟨(true,true),rfl⟩
  have total₄ : ({w : Bool × Bool | w.2 = false} : Set _).Nonempty := ⟨(true,false),rfl⟩
  have no : ¬ ({w : Bool × Bool | w.1 = false} ∩ tell).Nonempty := by
    rintro ⟨w,a,b⟩
    exact Bool.false_ne_true ((show w.1 = false from a).symm.trans b)
  have first : ({w : Bool × Bool | w.2 = true} ∩ tell).Nonempty := hit (true,true) rfl rfl
  have second : ({w : Bool × Bool | w.2 = false} ∩ tell).Nonempty := hit (true,false) rfl rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hits, rows₁, rows₂, Multiset.countP_cons, Multiset.countP_zero]
    simp [total₁,total₂,total₃,total₄]
  · rintro ⟨x,y⟩
    simp only [hits, rows₁, rows₂, Multiset.countP_cons, Multiset.countP_zero]
    cases x <;> cases y <;> simp
  · have yes : ({w : Bool × Bool | w.1 = true} ∩ tell).Nonempty := hit (true,false) rfl rfl
    simp only [hits, rows₁, Multiset.countP_cons, Multiset.countP_zero]
    simp [yes, no]
  · simp only [hits, rows₂, Multiset.countP_cons, Multiset.countP_zero]
    simp [first, second]

end

end Mettapedia.Logic.WorldModel.ConditionalCounts
