module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRoundCheck
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

/-!
# Certifying independent rounds by their subset tables

A table has one row per subset of a finite batch. Every edge into a row
must produce its saved state. No canonical enumeration of the subsets
or of the predecessors is imposed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRound

variable {S : Type} {fire : S → ℕ → Option S} {s : S} {batch : Finset ℕ}
    {row : Finset ℕ → S}

def Agrees (fire : S → ℕ → Option S) (s : S) (batch : Finset ℕ)
    (row : Finset ℕ → S) : Prop :=
  row ∅ = s ∧ ∀ prior ⊆ batch, ∀ i ∈ batch \ prior, fire (row prior) i = some (row (insert i prior))

theorem Agrees.ordered (cert : Agrees fire s batch row)
    (xs : List ℕ) (unique : xs.Nodup) (within : xs.toFinset ⊆ batch) :
    run fire s xs = some (row xs.toFinset) := by
  induction xs using List.reverseRecOn with
  | nil => simp [run, cert.1]
  | append_singleton before i ih =>
    obtain ⟨nd, _, dis⟩ := List.nodup_append.mp unique
    have old : before.toFinset ⊆ batch := fun _ h =>
      within (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp h)))
    have fresh : i ∉ before := fun hi => dis i hi i (.head _) rfl
    have atEnd : i ∈ batch \ before.toFinset :=
      Finset.mem_sdiff.mpr ⟨within (by simp), by simpa using fresh⟩
    simp [run_append, ih nd old, run, cert.2 _ old i atEnd]

theorem Agrees.canonical (cert : Agrees fire s batch row)
    {k : Finset ℕ} (subset : k ⊆ batch) : face fire s k = some (row k) := by
  simpa [face] using
    cert.ordered (k.sort (· ≤ ·)) (Finset.sort_nodup ..) (by simpa using subset)

/-- A tabulation, built in any order, exists exactly when the calculus
permits every prefix in every order. -/
theorem admits_iff [DecidableEq S] (fire : S → ℕ → Option S) (s : S) (b : Finset ℕ) :
    (∃ row, Agrees fire s b row) ↔ check fire s b = true := by
  constructor
  · rintro ⟨tab, ok⟩
    apply (check_exact fire s b).mpr
    intro l unique subset
    rw [ok.ordered l unique subset, ok.canonical subset]
    exact ⟨rfl, rfl⟩
  · intro ok
    let tab := fun k => (face fire s k).getD s
    have read (k : Finset ℕ) (subset : k ⊆ b) : face fire s k = some (tab k) := by
      have live : (face fire s k).isSome :=
        (all_orders ok (k.sort (· ≤ ·)) (Finset.sort_nodup ..) (by simpa using subset)).1
      unfold tab
      cases h : face fire s k
      · simp [h] at live
      · rfl
    refine ⟨tab, ?_, ?_⟩
    · simp [tab, face, run]
    · intro prior sub i hi
      have edge := ((of_decide_eq_true ok) prior (Finset.mem_powerset.mpr sub) i hi).2
      rw [read prior sub, read _ (Finset.insert_subset (Finset.mem_sdiff.mp hi).1 sub)] at edge
      exact edge

/-- Charge one edge for each member and subset not containing it.
This counts calls to the step, not the matching work inside each call. -/
def edges (b : Finset ℕ) := ∑ i ∈ b, (b.erase i).powerset.card

theorem edge_cost (b : Finset ℕ) : edges b = b.card * 2 ^ (b.card - 1) := by
  calc
    _ = ∑ _i ∈ b, 2 ^ (b.card - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.card_powerset, Finset.card_erase_of_mem hi]
    _ = _ := by simp

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.JointRound
