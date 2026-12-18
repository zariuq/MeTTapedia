module

public import Mettapedia.GSLT.Dynamics.EpochInformation
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderJurisdiction

/-!
# Memory for a fixed family of inference requests

The checker returns complete proof articles. When the submitted requests
are fixed and only the active scopes vary, the equality tests isolated by
the provider experiment give the exact observation quotient. Editing a
request or changing the checker is outside this count.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderInformation

open Mettapedia.GSLT.Dynamics
open RegionObservations EpochInformation
open Mettapedia.InformationTheory.FiniteInterfaceCoding (Word)
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService ProviderJurisdiction

private theorem scope_infinite : Infinite Scope :=
  Infinite.of_injective (fun n : ℕ => (⟨0,n⟩ : Scope))
    (fun _ _ h => congrArg RawInferenceService.Scope.revision h)

variable {I E : Type*} (epoch : I → E) (batch : I → Candidate)

def requests : Family (E → Scope) where
  Question := I
  Answer _ := ProviderMemory.Term
  read i active := receipt (active (epoch i)) (batch i)

def expected (i : I) := (batch i).request.scope

theorem tests (x y : E → Scope) :
    (requests epoch batch).Equivalent x y ↔
      ∀ i, (expected batch i = x (epoch i) ↔ expected batch i = y (epoch i)) := by
  change (∀ i, receipt (x (epoch i)) (batch i) = receipt (y (epoch i)) (batch i)) ↔ _
  simp only [receipt_eq_iff, expected]

section Finite

variable [Fintype I] [Fintype E] [DecidableEq E]

theorem class_count :
    Nat.card (requests epoch batch).Classes =
      ∏ e, ((labels epoch (expected batch) e).card + 1) := by
  let _ := scope_infinite
  exact count_open epoch _ _ (tests epoch batch)

theorem memory_iff (bits : ℕ) :
    (∃ summary : (E → Scope) → Word bits, (requests epoch batch).Sufficient summary) ↔
      Nat.clog 2 (∏ e, ((labels epoch (expected batch) e).card + 1)) ≤ bits := by
  let _ := scope_infinite
  exact word_iff epoch _ _ (tests epoch batch) bits

end Finite

/-- With one independent activation per occurrence the answer
alphabet has two states per occurrence, even for a repeated request. -/
theorem live_count [Fintype I] [DecidableEq I] :
    Nat.card (requests id batch).Classes = 2 ^ Fintype.card I := by
  rw [class_count]
  have at_i (i : I) : labels id (expected batch) i = {expected batch i} := by
    ext x
    simp [labels, eq_comm]
  simp [at_i]

theorem snapshot_count [Fintype I] :
    Nat.card (requests (fun _ => ()) batch).Classes =
      (Finset.univ.image (expected batch)).card + 1 := by
  rw [class_count]
  simp [labels]

theorem one_request [Fintype I] [Nonempty I] (c : Candidate) :
    Nat.card (requests (fun _ : I => ()) (fun _ => c)).Classes = 2 := by
  rw [snapshot_count]
  change (Finset.univ.image (fun _ : I => c.request.scope)).card + 1 = 2
  rw [Finset.image_const Finset.univ_nonempty, Finset.card_singleton]

def two (a b : Candidate) (i : Bool) : Candidate := if i then b else a

/-- This information count is for the running two-request program, not
just for an isolated pair of equality tests. Repetition and both
provider policies are included on the left. -/
theorem program_iff (whereAt : Bool → E) (x y : E → Scope) (a b : Candidate) :
    history (x (whereAt false)) (x (whereAt true)) a b =
      history (y (whereAt false)) (y (whereAt true)) a b ↔
    (requests whereAt (two a b)).Equivalent x y := by
  rw [exact_history, exact_history, ProviderMemory.publish_injective.eq_iff,
    Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Tm.pair.injEq, receipt_eq_iff, receipt_eq_iff, tests]
  simp [Bool.forall_bool, two, expected]

theorem two_snapshot (a b : Candidate) (diff : a.request.scope ≠ b.request.scope) :
    Nat.card (requests (fun _ => ()) (two a b)).Classes = 3 := by
  rw [snapshot_count]
  have two_labels :
      Finset.univ.image (expected (two a b)) = {a.request.scope, b.request.scope} := by
    ext x
    simp [two, expected, or_comm]
  rw [two_labels, Finset.card_pair diff]

theorem two_live (a b : Candidate) :
    Nat.card (requests id (two a b)).Classes = 4 := by
  rw [live_count]
  decide

/-- No number of repetitions of a fixed request costs more than one
scope bit under a snapshot. Letting each occurrence choose its scope
requires a full bit per occurrence. -/
theorem repeated_budget [Fintype I] [DecidableEq I] [Nonempty I] (c : Candidate) (bits : ℕ) :
    ((∃ save : (Unit → Scope) → Word bits,
      (requests (fun _ : I => ()) (fun _ => c)).Sufficient save) ↔ 1 ≤ bits) ∧
    ((∃ save : (I → Scope) → Word bits,
      (requests id (fun _ : I => c)).Sufficient save) ↔ Fintype.card I ≤ bits) := by
  constructor
  · rw [memory_iff, ← class_count, one_request]
    rfl
  · rw [memory_iff, ← class_count, live_count, Nat.clog_pow 2 _ (by decide)]

end Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderInformation
