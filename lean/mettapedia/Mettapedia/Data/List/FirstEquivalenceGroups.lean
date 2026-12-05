module

public import Mathlib.Data.List.Basic

/-! Stable grouping by an exact equivalence test. Each fibre retains the
first occurrence as its representative and all later occurrences in
source order. This interface does not require a canonical key type. -/

@[expose] public section

set_option autoImplicit false

namespace List.FirstEquivalenceGroups

variable {α : Type*}

structure Group (α : Type*) where
  first : α
  rest : List α

def Group.members (group : Group α) : List α := group.first :: group.rest

structure Exact (same : α → α → Bool) : Prop where
  refl : ∀ item, same item item = true
  symm : ∀ {first second}, same first second = true → same second first = true
  trans : ∀ {first second third}, same first second = true → same second third = true → same first third = true

def groups (same : α → α → Bool) : List α → List (Group α)
  | [] => []
  | first :: rest =>
    ⟨first, rest.filter (same first)⟩ :: (groups same rest).filter (fun other => !same first other.first)

theorem first_occurs {same : α → α → Bool} {items : List α} {group : Group α}
    (found : group ∈ groups same items) : group.first ∈ items := by
  induction items with
  | nil => exact (List.not_mem_nil found).elim
  | cons first rest ih =>
    simp only [groups, List.mem_cons, List.mem_filter] at found
    rcases found with rfl | ⟨present, _⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih present)

/-- Membership is a filter of the original word, so equal input
occurrences are retained rather than collapsed into a set. -/
theorem members_eq_filter {same : α → α → Bool} (exactly : Exact same)
    {items : List α} {group : Group α} (found : group ∈ groups same items) :
    group.members = items.filter (same group.first) := by
  induction items with
  | nil => exact (List.not_mem_nil found).elim
  | cons first rest ih =>
    simp only [groups, List.mem_cons, List.mem_filter] at found
    rcases found with rfl | ⟨present, different⟩
    · simp [Group.members, exactly.refl]
    · have opposite : same group.first first = false := by
        cases test : same group.first first with
        | false => rfl
        | true => simp [exactly.symm test] at different
      simpa only [List.filter_cons, opposite, Bool.false_eq_true, ↓reduceIte] using ih present

theorem covered {same : α → α → Bool} (exactly : Exact same) (items : List α)
    {item : α} (present : item ∈ items) :
    ∃ group ∈ groups same items, same group.first item = true := by
  induction items with
  | nil => exact (List.not_mem_nil present).elim
  | cons first rest ih =>
    cases test : same first item with
    | true => exact ⟨⟨first, rest.filter (same first)⟩, List.mem_cons_self, test⟩
    | false =>
      have later : item ∈ rest := by
        rcases List.mem_cons.mp present with rfl | later
        · simp [exactly.refl] at test
        · exact later
      obtain ⟨group, member, linked⟩ := ih later
      have different : same first group.first = false := by
        cases particular : same first group.first with
        | false => rfl
        | true =>
          have incompatible := exactly.trans particular linked
          rw [test] at incompatible
          cases incompatible
      exact ⟨group, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨member, by simp [different]⟩), linked⟩

theorem distinct_groups (same : α → α → Bool) (items : List α) :
    (groups same items).Pairwise (fun first second => same first.first second.first = false) := by
  induction items with
  | nil => exact .nil
  | cons first rest ih =>
    simp only [groups, List.pairwise_cons]
    refine ⟨fun other present => ?_, ih.sublist List.filter_sublist⟩
    simpa using (List.mem_filter.mp present).2

theorem within_some_group {same : α → α → Bool} (exactly : Exact same) (items : List α)
    {item : α} (present : item ∈ items) : ∃ group ∈ groups same items, item ∈ group.members := by
  obtain ⟨group, offered, variant⟩ := covered exactly items present
  refine ⟨group, offered, ?_⟩
  rw [members_eq_filter exactly offered, List.mem_filter]
  exact ⟨present, variant⟩

end List.FirstEquivalenceGroups
