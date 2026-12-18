module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

/-!
# Recovering an event's grounds from a reverse log

The record of an occurrence carries its index and the indices of its
parents. The labels of the events play no role in this computation.
Reversing a topological log makes a single pass sufficient even with
sharing, unrelated interleavings and repeated event labels.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Causality.OccurrencePast

abbrev Row := ℕ × Finset ℕ

def Ordered : List Row → Prop
  | [] => True
  | e :: es => (∀ p ∈ e.2, p < e.1) ∧ (∀ r ∈ es, r.1 < e.1) ∧ Ordered es

def Step (es : List Row) (x y : ℕ) : Prop := ∃ r ∈ es, r.1 = x ∧ y ∈ r.2

def Closed (es : List Row) (seen : Finset ℕ) : Prop :=
  ∀ r ∈ es, r.1 ∈ seen → r.2 ⊆ seen

def scan : List Row → Finset ℕ → Finset ℕ
  | [], seen => seen
  | r :: rs, seen => scan rs (if r.1 ∈ seen then seen ∪ r.2 else seen)

variable {es : List Row} {s t : Finset ℕ} {x y : ℕ}

theorem extend : s ⊆ scan es s := by
  induction es generalizing s with
  | nil => exact Finset.Subset.refl _
  | cons r rs ih =>
    rw [scan]
    refine Finset.Subset.trans ?_ ih
    split
    · exact Finset.subset_union_left
    · exact Finset.Subset.refl _

theorem least (base : s ⊆ t) (h : Closed es t) : scan es s ⊆ t := by
  induction es generalizing s with
  | nil => exact base
  | cons r rs ih =>
    rw [scan]
    refine ih ?_ (fun e he => h e (List.mem_cons_of_mem _ he))
    split
    · rename_i hr
      exact Finset.union_subset base (h r List.mem_cons_self (base hr))
    · exact base

theorem older (ordered : Ordered es) (e : Step es x y) : y < x := by
  obtain ⟨r, hr, rfl, hy⟩ := e
  induction es with
  | nil => simp at hr
  | cons row es ih =>
    rcases List.mem_cons.mp hr with rfl | h
    · exact ordered.1 _ hy
    · exact ih ordered.2.2 h

private theorem already (bound : ∀ r ∈ es, x ∉ r.2) (mem : x ∈ scan es s) :
    x ∈ s := by
  induction es generalizing s with
  | nil => exact mem
  | cons r rs ih =>
    rw [scan] at mem
    have h := ih (fun v hv => bound v (List.mem_cons_of_mem _ hv)) mem
    split at h
    · exact (Finset.mem_union.mp h).resolve_right (bound r List.mem_cons_self)
    · exact h

theorem closed (ordered : Ordered es) : Closed es (scan es s) := by
  induction es generalizing s with
  | nil => simp [Closed]
  | cons r rs ih =>
    simp only [Ordered] at ordered
    obtain ⟨_, bound, rest⟩ := ordered
    rw [scan]
    intro e he hx
    rcases List.mem_cons.mp he with rfl | h
    · have hnot : ∀ v ∈ rs, e.1 ∉ v.2 := by
        intro v hv h
        have step := older rest (x := v.1) (y := e.1) ⟨v, hv, rfl, h⟩
        exact (lt_asymm step (bound v hv))
      have now := already hnot hx
      split
      · exact Finset.Subset.trans Finset.subset_union_right extend
      · rename_i h
        simp [h] at now
    · exact ih rest e h hx

open Relation

def past (es : List Row) (x : ℕ) := scan es {x}

theorem exact_past (h : Ordered es) :
    y ∈ past es x ↔ ReflTransGen (Step es) x y := by
  classical
  constructor
  · intro hy
    let t := (past es x).filter (ReflTransGen (Step es) x)
    have root : {x} ⊆ t :=
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
        ⟨extend (Finset.mem_singleton_self x), .refl⟩)
    have ht : Closed es t := by
      intro r hr hm i hi
      obtain ⟨mem, path⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr
        ⟨closed h r hr mem hi, .tail path ⟨r, hr, rfl, hi⟩⟩
    exact (Finset.mem_filter.mp (least root ht hy)).2
  · intro hp
    induction hp with
    | refl => exact extend (Finset.mem_singleton_self x)
    | tail _ step ih =>
      obtain ⟨r, hr, rfl, hmem⟩ := step
      exact closed h r hr ih hmem

/-- Inclusion of occurrence profiles reflects actual dependency. -/
theorem subset_iff (h : Ordered es) :
    past es y ⊆ past es x ↔ ReflTransGen (Step es) x y := by
  constructor
  · intro sub
    exact (exact_past h).mp (sub ((exact_past h).mpr .refl))
  · intro xy z hz
    exact (exact_past h).mpr (xy.trans ((exact_past h).mp hz))

theorem index_le (h : Ordered es) (chain : ReflTransGen (Step es) x y) : y ≤ x := by
  induction chain with
  | refl => exact le_rfl
  | tail _ step ih => exact (older h step).le.trans ih

theorem strict (h : Ordered es) (step : Step es x y) : past es y ⊂ past es x := by
  refine ⟨(subset_iff h).mpr (.single step), fun rev => ?_⟩
  exact (older h step).not_ge (index_le h ((subset_iff h).mp rev))

theorem exact_identity (h : Ordered es) :
    past es x = past es y ↔ x = y := by
  constructor
  · intro eq
    exact le_antisymm (index_le h ((subset_iff h).mp eq.subset))
      (index_le h ((subset_iff h).mp eq.symm.subset))
  · exact congrArg (past es)

/-- Out-of-order rows can miss a genuine dependency. -/
theorem unordered :
    let rows : List Row := [(2, {1}), (3, {2}), (1, ∅)]
    ReflTransGen (Step rows) 3 1 ∧ 1 ∉ past rows 3 := by
  dsimp only
  constructor
  · exact .tail (.single (by exact ⟨(3, {2}), by simp, rfl, by simp⟩ :
      Step [(2, {1}), (3, {2}), (1, ∅)] 3 2))
      ⟨(2, {1}), by simp, rfl, by simp⟩
  · decide

theorem interleaving :
    let rows : List Row := [(5, {1, 3}), (4, {1, 2}), (3, {1}), (2, {1}), (1, ∅)]
    past rows 5 = {1, 3, 5} ∧ past rows 4 = {1, 2, 4} ∧
      ¬ past rows 4 ⊆ past rows 5 ∧ ¬ past rows 5 ⊆ past rows 4 := by
  decide

end Mettapedia.GSLT.Causality.OccurrencePast
