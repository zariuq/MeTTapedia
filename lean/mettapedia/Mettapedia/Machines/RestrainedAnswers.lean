module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Basic

/-!
# Bounded production with obligations

The bound counts distinct keys. A conditional justification for an
existing key can still arrive when the store is full. Retain the longest
ordered prefix that fits, including every such occurrence. After the
first refused key the result is an approximation. An open remainder
can prevent a negative conclusion but can never prove a positive one.

A second application concerns a more general call used in place of
a specific one. The final match belongs inside the scope of negation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RestrainedAnswers

variable {A K W : Type}

section Capacity

variable [DecidableEq K] (key : A → K) (cap : Nat)

def keys (seen : Finset K) : List A → Finset K
  | [] => seen
  | a :: xs => keys (insert (key a) seen) xs

def retain (seen : Finset K) : List A → List A
  | [] => []
  | a :: xs =>
    let next := insert (key a) seen
    if next.card ≤ cap then a :: retain next xs else []

theorem grows (seen : Finset K) (xs : List A) : seen ⊆ keys key seen xs := by
  induction xs generalizing seen with
  | nil => exact Finset.Subset.refl _
  | cons a xs ih => exact (Finset.subset_insert (key a) seen).trans (ih _)

theorem fits (xs : List A) {seen : Finset K} (start : seen.card ≤ cap) :
    retain key cap seen xs <+: xs ∧ (keys key seen (retain key cap seen xs)).card ≤ cap := by
  induction xs generalizing seen with
  | nil => exact ⟨List.prefix_rfl, start⟩
  | cons a xs ih =>
    by_cases ok : (insert (key a) seen).card ≤ cap
    · obtain ⟨before, bound⟩ := ih ok
      rw [retain, ite_eq_left ok]
      exact ⟨(List.prefix_cons_inj a).mpr before, bound⟩
    · rw [retain, ite_eq_right ok]
      exact ⟨List.nil_prefix, start⟩

theorem maximal {seen : Finset K} {ys xs : List A} (before : ys <+: xs)
    (bound : (keys key seen ys).card ≤ cap) : ys <+: retain key cap seen xs := by
  induction ys generalizing seen xs with
  | nil => exact List.nil_prefix
  | cons a ys ih =>
    cases xs with
    | nil => simp at before
    | cons b xs =>
      obtain ⟨rfl, h⟩ := List.cons_prefix_cons.mp before
      have ok : (insert (key a) seen).card ≤ cap :=
        (Finset.card_le_card (grows key _ ys)).trans bound
      rw [retain, ite_eq_left ok]
      exact (List.prefix_cons_inj a).mpr (ih h bound)

theorem exact_iff {seen : Finset K} (start : seen.card ≤ cap) (xs : List A) :
    retain key cap seen xs = xs ↔ (keys key seen xs).card ≤ cap := by
  obtain ⟨before, bound⟩ := fits key cap xs start
  constructor
  · intro h
    rwa [h] at bound
  · intro h
    exact before.eq_of_length (Nat.le_antisymm before.length_le
      (maximal key cap List.prefix_rfl h).length_le)

theorem at_capacity {seen : Finset K} (full : seen.card = cap) (a : A) (xs : List A) :
    retain key cap seen (a :: xs) =
      if key a ∈ seen then a :: retain key cap seen xs else [] := by
  by_cases h : key a ∈ seen
  · simp [retain, h, Finset.insert_eq_of_mem h, full]
  · simp [retain, h, Finset.card_insert_of_notMem h, full]

/-- Every interleaving of conditions on the same key is retained. -/
theorem resolve_prefix (seen : Finset K) (start : seen.card ≤ cap)
    (live : W → A → Bool) (w : W) (xs : List A) :
    (retain key cap seen xs).filter (live w) <+: xs.filter (live w) :=
  (fits key cap xs start).1.filter (live w)

def May (ok : A → Bool) (rows : List A) (openTail : Prop) : Prop :=
  (∃ a ∈ rows, ok a = true) ∨ openTail

/-- The lower bound consists solely of witnessed answers. An unresolved
tail enlarges the upper bound even when no witness was retained. -/
theorem bounds (seen : Finset K) (start : seen.card ≤ cap) (ok : A → Bool)
    (xs : List A) :
    let ys := retain key cap seen xs
    ((∃ a ∈ ys, ok a = true) → ∃ a ∈ xs, ok a = true) ∧
    ((∃ a ∈ xs, ok a = true) → May ok ys ((keys key seen xs).card > cap)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, h, accept⟩
    exact ⟨a, (fits key cap xs start).1.subset h, accept⟩
  · intro h
    by_cases enough : (keys key seen xs).card ≤ cap
    · left
      rwa [(exact_iff key cap start xs).mpr enough]
    · exact .inr (Nat.lt_of_not_ge enough)

end Capacity

theorem duplicate_then_overflow :
    retain Prod.fst 1 ∅ [(3,false),(3,true),(4,true),(3,false)] =
      [(3,false),(3,true)] := by decide

theorem open_is_not_positive :
    let rows := retain id 1 ∅ [3,4]
    May (· == 5) rows ((keys id ∅ [3,4]).card > 1) ∧ 5 ∉ ([3,4] : List Nat) ∧
      4 ∈ ([3,4] : List Nat) ∧ 4 ∉ rows := by
  exact ⟨.inr (by decide), by decide, by decide, by decide⟩

/-- A witness valid in every world suffices for a Boolean question.
The statement does not extend to an observer counting proofs. -/
theorem certain_stop (ok : W → A → Bool) (first more : List A)
    (a : A) (certain : ∀ w, ok w a = true) (w : W) :
    (first ++ a :: more).any (ok w) = (first ++ [a]).any (ok w) := by
  simp [List.any_append, certain]

theorem conditional_stop_loses_proof :
    let live := fun (w a : Bool) => w == a
    [false,true].any (live true) ≠ [false].any (live true) ∧
      [false,true].any (live false) = [false].any (live false) := by decide

theorem recover_specific (broad narrow : A → Bool)
    (covers : ∀ a, narrow a = true → broad a = true) (rows : List A) :
    (rows.filter broad).filter narrow = rows.filter narrow := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  cases h : narrow a with
  | false => rfl
  | true => simp [covers a h]

theorem negation_after_match (broad narrow : A → Bool)
    (covers : ∀ a, narrow a = true → broad a = true) (rows : List A) :
    (rows.filter broad).filter narrow = [] ↔ ¬∃ a ∈ rows, narrow a = true := by
  rw [recover_specific broad narrow covers]
  simp [List.filter_eq_nil_iff]

theorem negating_general_loses_answer :
    [3].filter (fun _ => true) ≠ [] ∧ [3].filter (· == 4) = [] := by decide

end Mettapedia.Machines.RestrainedAnswers
