module

public import Mettapedia.GSLT.Coordination.Quorums

/-!
# Two decisions at one slot

A delivery is an occurrence. Authority belongs to its sender. A sender may
repeat the same vote in any order. Only members of the fault set may send
both colours. Fix the slot, the electorate and the identity check throughout.

The finite quorum bound in `Quorums` is sharp even for operational delivery
traces. A shortest split requires exactly twice the threshold in messages,
whenever it is possible. The bound also classifies two observers that close
their windows at different times in one delivery history.
-/

@[expose] public section

namespace Mettapedia.GSLT.Coordination.BallotDelivery

open Quorums

variable {V : Type*} [DecidableEq V]

abbrev Mail (V : Type*) := List (V × Bool)

/-- Delivery extends a history at the front. Replays are allowed. -/
inductive Receivable (bad : Finset V) : Mail V → Prop
  | start : Receivable bad []
  | deliver {s : Mail V} {v : V} {b : Bool} (prior : Receivable bad s)
      (check : (v, !b) ∈ s → v ∈ bad) : Receivable bad ((v, b) :: s)

/-- One entry for each delivered copy of this colour. -/
def messages (s : Mail V) (b : Bool) : List V :=
  (s.filter (fun m => m.2 == b)).map Prod.fst

/-- One entry for each sender of this colour. -/
def voters (s : Mail V) (b : Bool) : Finset V := (messages s b).toFinset

omit [DecidableEq V] in
@[simp] theorem mem_messages {s : Mail V} {b : Bool} {v : V} :
    v ∈ messages s b ↔ (v, b) ∈ s := by
  simp [messages, Prod.exists]

@[simp] theorem mem_voters {s : Mail V} {b : Bool} {v : V} :
    v ∈ voters s b ↔ (v, b) ∈ s := by
  simp [voters]

theorem voters_mono {s t : Mail V} (h : s ⊆ t) (b : Bool) :
    voters s b ⊆ voters t b := by
  intro v hv
  exact mem_voters.mpr (h (mem_voters.mp hv))

/-- The order-independent characterization is a consequence of the
one-message admission rule, in both directions. -/
theorem receivable_iff {bad : Finset V} {s : Mail V} :
    Receivable bad s ↔ voters s true ∩ voters s false ⊆ bad := by
  constructor
  · intro h
    induction h with
    | start => simp [voters, messages]
    | @deliver t v b _ check ih =>
      intro w hw
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hw
      rw [mem_voters, List.mem_cons] at h₁ h₂
      rcases h₁ with e | a
      · cases e
        simpa using check (by simpa using h₂)
      · rcases h₂ with e | c
        · cases e
          exact check a
        · exact ih (Finset.mem_inter.mpr ⟨mem_voters.mpr a, mem_voters.mpr c⟩)
  · induction s with
    | nil => exact fun _ => .start
    | cons m t ih =>
      intro h
      obtain ⟨v,b⟩ := m
      have inc : t ⊆ (v,b) :: t := List.subset_cons_of_subset _ (List.Subset.refl _)
      refine .deliver (ih (Finset.Subset.trans
        (Finset.inter_subset_inter (voters_mono inc true) (voters_mono inc false)) h)) ?_
      intro opp
      apply h
      cases b <;> simp_all only [Finset.mem_inter, mem_voters, Bool.not_false, Bool.not_true,
        List.mem_cons, true_or, or_true, and_self]

theorem reorder {bad : Finset V} {s t : Mail V} (same : s.Perm t) :
    Receivable bad s ↔ Receivable bad t := by
  have eq (b : Bool) : voters s b = voters t b :=
    Finset.Subset.antisymm (voters_mono same.subset b) (voters_mono same.symm.subset b)
  rw [receivable_iff, receivable_iff, eq, eq]

omit [DecidableEq V] in
theorem split_length (s : Mail V) :
    (messages s true).length + (messages s false).length = s.length := by
  induction s with
  | nil => rfl
  | cons m s ih =>
    obtain ⟨v,b⟩ := m
    cases b <;> simp [messages] at ih ⊢ <;> omega

/-- A reader may see a prefix or any subset of the delivered messages.
The accepting evidence itself has to be present in that reader's view. -/
def Accepted (q : ℕ) (s : Mail V) (b : Bool) : Prop :=
  ∃ view : Mail V, view ⊆ s ∧ q ≤ (voters view b).card

theorem accepted_iff {q : ℕ} {s : Mail V} {b : Bool} :
    Accepted q s b ↔ q ≤ (voters s b).card := by
  constructor
  · rintro ⟨view, inc, enough⟩
    exact enough.trans (Finset.card_le_card (voters_mono inc b))
  · exact fun h => ⟨s, List.Subset.refl _, h⟩

theorem split_lower_bound {s : Mail V} {q : ℕ}
    (a : Accepted q s true) (b : Accepted q s false) : 2 * q ≤ s.length := by
  have left := (accepted_iff.mp a).trans (List.toFinset_card_le _)
  have right := (accepted_iff.mp b).trans (List.toFinset_card_le _)
  have := split_length s
  omega

/-- Realise two arbitrary voter sets, with exactly one message for each
claimed vote. Their intersection is the exact set that equivocates. -/
noncomputable def exhibit (J K : Finset V) : Mail V :=
  J.toList.map (·, true) ++ K.toList.map (·, false)

@[simp] theorem exhibit_true (J K : Finset V) : voters (exhibit J K) true = J := by
  ext v
  simp [exhibit]

@[simp] theorem exhibit_false (J K : Finset V) : voters (exhibit J K) false = K := by
  ext v
  simp [exhibit]

omit [DecidableEq V] in
@[simp] theorem exhibit_length (J K : Finset V) : (exhibit J K).length = J.card + K.card := by
  simp [exhibit]

variable [Fintype V]

/-- Exact size and existence of a counterexample for two honest observers.
An observer may choose once, at any time after it has enough signers. -/
theorem split_iff {q f limit : ℕ} (possible : q ≤ Fintype.card V) :
    (∃ (bad : Finset V) (s : Mail V), bad.card ≤ f ∧ Receivable bad s ∧
       Accepted q s true ∧ Accepted q s false ∧ s.length ≤ limit) ↔
      2 * q ≤ Fintype.card V + f ∧ 2 * q ≤ limit := by
  constructor
  · rintro ⟨bad, s, bound, h, a, b, size⟩
    have common := (Finset.card_le_card (receivable_iff.mp h)).trans bound
    have sum := Finset.card_union_add_card_inter (voters s true) (voters s false)
    have pop := Finset.card_le_univ (voters s true ∪ voters s false)
    have enough := (split_lower_bound a b).trans size
    rw [accepted_iff] at a b
    omega
  · rintro ⟨budget,size⟩
    obtain ⟨J,hJ,K,hK,least⟩ := exists_card_inter_eq_overlap (thresholdFamily_nonempty possible)
    rw [overlap_thresholdFamily possible] at least
    obtain ⟨A,hA,a⟩ := Finset.exists_subset_card_eq (mem_thresholdFamily.mp hJ)
    obtain ⟨B,hB,b⟩ := Finset.exists_subset_card_eq (mem_thresholdFamily.mp hK)
    have small : (J ∩ K).card ≤ f := by omega
    refine ⟨J ∩ K, exhibit A B, small, ?_, ?_, ?_, ?_⟩
    · simpa [receivable_iff] using Finset.inter_subset_inter hA hB
    · simp [accepted_iff,a]
    · simp [accepted_iff,b]
    · rw [exhibit_length,a,b]
      omega

end Mettapedia.GSLT.Coordination.BallotDelivery
