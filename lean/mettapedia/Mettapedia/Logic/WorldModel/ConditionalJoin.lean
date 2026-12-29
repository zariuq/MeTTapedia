module

public import Mettapedia.Logic.WorldModel.ConditionalCounts
public import Mathlib.Data.Multiset.Bind

/-!
# When can we count before rejoining the conditions?

Each occurrence carries its value and the worlds in which it is
available. Resolving a condition means retaining the occurrence once,
not once for each world witnessing it. A continuation can return a
different multiset for each input value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.ConditionalCounts

open Classical

noncomputable section

variable {W A B C : Type*}

abbrev Rows (W A : Type*) := Multiset (A × Set W)

def observe (law : Set W) (rows : Rows W A) : Multiset A :=
  (rows.filter (fun x => (x.2 ∩ law).Nonempty)).map Prod.fst

def follow (xs : Rows W A) (f : A → Rows W B) : Rows W B :=
  xs.bind fun x => (f x.1).map fun y => (y.1, x.2 ∩ y.2)

theorem follow_assoc (xs : Rows W A) (f : A → Rows W B) (g : B → Rows W C) :
    follow (follow xs f) g = follow xs (fun x => follow (f x) g) := by
  simp only [follow, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind,
    Multiset.map_map, Function.comp_def, Set.inter_assoc]

/-- Every separately possible pair of *occurrences*. -/
def candidates (law : Set W) (xs : Rows W A) (f : A → Rows W B) :=
  (xs.filter fun x => (x.2 ∩ law).Nonempty).bind fun x =>
    ((f x.1).filter fun y => (y.2 ∩ law).Nonempty).map fun y => (x, y)

def jointly (law : Set W) (p : (A × Set W) × (B × Set W)) :=
  (p.1.2 ∩ p.2.2 ∩ law).Nonempty

theorem separate_observation (law : Set W) (xs : Rows W A) (f : A → Rows W B) :
    (observe law xs).bind (fun x => observe law (f x)) =
      (candidates law xs f).map (fun p => p.2.1) := by
  simp only [observe, candidates, Multiset.bind_map, Multiset.map_bind,
    Multiset.map_map, Function.comp_def]

theorem rejoined (law : Set W) (xs : Rows W A) (f : A → Rows W B) :
    observe law (follow xs f) =
      ((candidates law xs f).filter (jointly law)).map (fun p => p.2.1) := by
  simp only [observe, follow, candidates, Multiset.filter_bind, Multiset.filter_map,
    Multiset.map_bind, Multiset.map_map, Function.comp_def, Multiset.bind_filter]
  apply Multiset.bind_congr
  intro x _
  by_cases live : (x.2 ∩ law).Nonempty
  · rw [ite_eq_left live, Multiset.filter_map, Multiset.filter_filter, Multiset.map_map]
    apply congrArg (Multiset.map Prod.fst)
    apply Multiset.filter_congr
    intro y _
    constructor
    · intro h
      obtain ⟨w, ⟨hx, hy⟩, hw⟩ := h
      exact ⟨⟨w, ⟨hx, hy⟩, hw⟩, w, hy, hw⟩
    · exact fun h => h.1
  · rw [ite_eq_right live]
    have dead : ∀ y ∈ f x.1, ¬ (x.2 ∩ y.2 ∩ law).Nonempty :=
      fun _ _ ⟨w, ⟨h, _⟩, hw⟩ => live ⟨w, h, hw⟩
    simp [Multiset.filter_eq_nil.mpr dead]

theorem supported_count (law : Set W) (rows : Rows W A) :
    (observe law rows).card = hits (rows.map Prod.snd) law := by
  rw [observe, Multiset.card_map, hits, Multiset.countP_map]

/-- Every separately counted occurrence must survive. It is not
enough that each distinct output has a surviving representative. -/
theorem count_exact_iff (law : Set W) (xs : Rows W A) (f : A → Rows W B) :
    (observe law (follow xs f)).card = ((observe law xs).bind (fun x => observe law (f x))).card ↔
      ∀ p ∈ candidates law xs f, jointly law p := by
  rw [rejoined, separate_observation, Multiset.card_map, Multiset.card_map,
      ← Multiset.countP_eq_card_filter, Multiset.countP_eq_card]

theorem observe_follow_iff (law : Set W) (xs : Rows W A) (f : A → Rows W B) :
    observe law (follow xs f) = (observe law xs).bind (fun x => observe law (f x)) ↔
      ∀ p ∈ candidates law xs f, jointly law p := by
  constructor
  · intro h; exact (count_exact_iff law xs f).mp (congrArg Multiset.card h)
  · intro h
    rw [rejoined, separate_observation, Multiset.filter_eq_self.mpr h]

theorem candidate_iff {law : Set W} {xs : Rows W A} {f : A → Rows W B}
    {x : A × Set W} {y : B × Set W} :
    (x, y) ∈ candidates law xs f ↔
      (x ∈ xs ∧ (x.2 ∩ law).Nonempty) ∧ (y ∈ f x.1 ∧ (y.2 ∩ law).Nonempty) := by
  simp [candidates, Multiset.mem_bind, Multiset.mem_map, Multiset.mem_filter]

theorem fixed_observe {law : Set W} (one : law.Subsingleton)
    (xs : Rows W A) (f : A → Rows W B) :
    observe law (follow xs f) = (observe law xs).bind (fun x => observe law (f x)) := by
  apply (observe_follow_iff ..).mpr
  rintro ⟨x, y⟩ h
  obtain ⟨⟨_, a, ha, la⟩, _, b, hb, lb⟩ := candidate_iff.mp h
  obtain rfl := one la lb
  exact ⟨a, ⟨ha, hb⟩, la⟩

private theorem repeat_card (xs : Multiset A) (ys : Multiset B) :
    (xs.bind fun _ => ys).card = xs.card * ys.card := by
  induction xs using Multiset.induction_on with
  | empty => simp
  | cons x xs ih => simp only [Multiset.cons_bind, Multiset.card_add, ih,
      Multiset.card_cons, Nat.succ_mul, Nat.add_comm]

/-- A sharp product rule for this pair of bags and no finiteness
restriction on the space of worlds. -/
theorem product_iff (law : Set W) (xs : Rows W A) (ys : Rows W B) :
    (observe law (follow xs (fun _ => ys))).card = (observe law xs).card * (observe law ys).card ↔
      ∀ x ∈ xs, ∀ y ∈ ys, (x.2 ∩ law).Nonempty → (y.2 ∩ law).Nonempty →
        (x.2 ∩ y.2 ∩ law).Nonempty := by
  rw [← repeat_card, count_exact_iff]
  constructor
  · intro test x hx y hy sx sy
    exact test (x, y) (candidate_iff.mpr ⟨⟨hx, sx⟩, hy, sy⟩)
  · rintro test ⟨x, y⟩ h
    obtain ⟨⟨hx, sx⟩, hy, sy⟩ := candidate_iff.mp h
    exact test x hx y hy sx sy

/-- With unrestricted supports, a possibly empty single world is the
exact boundary for multiplying counts before the join. The countertest
needs only two ground values, even two copies of the same unit value. -/
theorem all_products_iff (law : Set W) :
    (∀ xs ys : Rows W Unit, (observe law (follow xs (fun _ => ys))).card =
      (observe law xs).card * (observe law ys).card) ↔ law.Subsingleton := by
  constructor
  · intro h a ha b hb
    let x : Unit × Set W := ((), {a})
    let y : Unit × Set W := ((), {b})
    obtain ⟨w, ⟨hw, hw'⟩, _⟩ := (product_iff law {x} {y}).mp (h _ _)
      x (by simp) y (by simp) ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact (show w = a from hw).symm.trans hw'
  · intro one xs ys
    rw [fixed_observe one, repeat_card]

theorem observe_at (world : W) (xs : Rows W A) (f : A → Rows W B) :
    observe {world} (follow xs f) = (observe {world} xs).bind (fun x => observe {world} (f x)) :=
  fixed_observe Set.subsingleton_singleton xs f

/-- Exact error when the two sides were tested independently. -/
theorem deficit (law : Set W) (xs : Rows W A) (f : A → Rows W B) :
    (observe law (follow xs f)).card +
      (candidates law xs f).countP (fun p => ¬ jointly law p) =
      ((observe law xs).bind (fun x => observe law (f x))).card := by
  rw [rejoined, separate_observation, Multiset.card_map, Multiset.card_map,
    ← Multiset.countP_eq_card_filter]
  exact (Multiset.card_eq_countP_add_countP (jointly law) _).symm

/-- Keeping the same possible values at the exit can still lose
occurrences. Here both surviving copies carry the same payload. -/
theorem equal_payloads :
    let a : Unit × Set Bool := ((), {true})
    let b : Unit × Set Bool := ((), {false})
    let xs := a ::ₘ a ::ₘ b ::ₘ 0
    (observe Set.univ xs).card = 3 ∧ (observe {true} xs).card = 2 ∧
      (observe {false} xs).card = 1 ∧
      (observe Set.univ (follow xs (fun _ => {a}))).card = 2 := by
  simp [follow, observe, Multiset.filter_singleton]

end

end Mettapedia.Logic.WorldModel.ConditionalCounts
