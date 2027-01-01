module

public import Mettapedia.Machines.Cursor.ScopeCommits

/-!
# One local choice in each part of a parallel wave

For an isolated set of offers, packing a maximal step is equivalent to
covering the enabled scopes and running every chosen firing together.
The budget is a separate issue. The number of feasible nonempty
subsets can be exponential even when there is one maximal answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.JointChoices

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

variable {A O R : Type*} [DecidableEq A] [DecidableEq O] {label : O → R}
    {claim : A → Commit O R} {owner : A → O} {store : Finset O} {available : Finset A}

namespace Isolated

variable (h : Isolated label claim owner store available)
include h

omit [DecidableEq A] in
theorem no_clash {i j : A} (hi : i ∈ available) (hj : j ∈ available) (ne : i ≠ j) :
    ¬Clash (claim i) (claim j) ↔ owner i ≠ owner j := by
  have fresh := h.allocations _ hi _ hj ne
  simp [Clash,h.takes i hi,h.takes j hj,fresh]

/-- Selection inside each scope, simultaneous firing outside. -/
theorem one_inside_every_outside (xs : List A) (distinct : xs.Nodup)
    (sub : xs.toFinset ⊆ available) :
    xs.toFinset ∈ (claims label claim).search available ∅ ↔
      (∀ i ∈ available, ∃ j ∈ xs, owner j = owner i) ∧
        EveryEnabled label store (xs.map claim) := by
  have member : ∀ i ∈ xs, i ∈ available := fun _ hi => sub (List.mem_toFinset.mpr hi)
  have enabled : ∀ c ∈ xs.map claim, Enabled label store c := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact h.enabled _ (member i hi)
  have apart : ∀ c ∈ xs.map claim, ∀ e ∈ xs.map claim, Disjoint c.taken e.kept := by
    intro c hc e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    rw [h.takes _ (member _ hi)]
    exact Finset.disjoint_singleton_left.mpr (h.privateRead _ (member _ hi) _ (member _ hj))
  have ok : EveryEnabled label store (xs.map claim) ↔ (xs.map owner).Nodup := by
    rw [everyEnabled_iff, and_iff_right enabled, and_iff_left apart,List.pairwise_map,
      List.Nodup,List.pairwise_map]
    constructor
    · intro pair
      apply pair.imp_of_mem
      intro i j hi hj clear same
      have clash : Clash (claim i) (claim j) := by
        unfold Clash
        simp [h.takes _ (member _ hi),h.takes _ (member _ hj),same]
      exact clear clash
    · intro pair
      exact distinct.imp_of_mem fun {i j} hi hj ne =>
        (h.no_clash (member _ hi) (member _ hj) ne).mpr
          (by
            have unique := List.inj_on_of_nodup_map (show (xs.map owner).Nodup from
              List.pairwise_map.mpr pair)
            exact fun eq => ne (unique hi hj eq))
  rw [h.maximal,ok,OneEach,and_iff_right sub]
  have iff : (xs.map owner).Nodup ↔ Set.InjOn owner xs.toFinset := by
    constructor
    · intro unique a ha b hb
      exact List.inj_on_of_nodup_map unique (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
    · intro unique
      apply distinct.map_on
      exact fun _ ha _ hb => unique (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  rw [iff,and_comm]
  simp only [List.mem_toFinset]

theorem single_answer (forced : Set.InjOn owner available) :
    (∀ t, t ∈ (claims label claim).search available ∅ ↔ t = available) ∧
      (claims label claim).charge available = 2 ^ available.card - 1 := by
  have all : (claims label claim).Feasible available :=
    fun i hi j hj ne => (h.compatibility i hi j hj).mpr fun eq => ne (forced hi hj eq)
  obtain ⟨price,only⟩ := (claims label claim).independent all
  exact ⟨fun t => (Plan.search_exact ..).trans (only t),by rw [Plan.charge,price]⟩

end Isolated

end Mettapedia.Machines.Cursor.JointChoices
