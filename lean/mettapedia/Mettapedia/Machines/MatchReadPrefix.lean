module

public import Mettapedia.Machines.MatchReadMinimum

/-!
# An exact prefix bound for the first binding

When two different answers are possible, even an adaptive reader
must inspect all buckets through the first success. The existing
ordered selection algorithm attains this bound on every input.
Occurrence identifiers may matter even when the payload is the same.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery

open ReadOnlyQuery OrderedSelection

variable {K A I V : Type} {s : K → List A} {keys seen : List K}

def required (s : K → List A) : List K → List K
  | [] => []
  | k :: ks => k :: if (s k).isEmpty then required s ks else []

theorem required_sublist (s : K → List A) (keys : List K) :
    (required s keys).Sublist keys := by
  induction keys with
  | nil => exact .slnil
  | cons k ks rest =>
    rw [required]
    apply List.Sublist.cons_cons
    split
    · exact rest
    · exact List.nil_sublist _

theorem earliest_footprint [DecidableEq K] :
    earliest (evidence s seen keys) = some (summarize true (keys.flatMap s)) ↔
      required s keys ⊆ seen := by
  induction keys with
  | nil => simp [required, evidence, earliest, summarize]
  | cons k ks rest =>
    by_cases hit : k ∈ seen
    · cases h : s k <;>
        simp [evidence, required, earliest, summarize, h, hit, List.cons_subset]
      exact rest
    · simp [required, List.cons_subset, evidence, hit, earliest]

theorem first_footprint [DecidableEq K] [Nontrivial A] (distinct : keys.Nodup) :
    Attainable s keys (summarize true) seen ↔ required s keys ⊆ seen := by
  rw [order_iff distinct, earliest_footprint]

theorem summary_head (xs : List A) : summarize true xs =
    xs.head?.elim .empty Bucket.one := by cases xs <;> rfl

theorem first_mandatory [DecidableEq K] [Nontrivial A] (distinct : keys.Nodup)
    (s : K → List A) (p : Program K (List A) (Option A))
    (ok : ∀ t, (run t p).answer = (keys.flatMap t).head?) :
    required s keys ⊆ probes s p := by
  apply (first_footprint distinct).mp
  refine ⟨bind p (fun a => .pure (a.elim .empty Bucket.one)), ?_, ?_⟩
  · intro t
    rw [summary_head, run_bind]
    simp only [ok, run]
  · simp [probes, run_bind, run]

theorem first_lower_bound [DecidableEq K] [Nontrivial A] (distinct : keys.Nodup)
    (s : K → List A) (p : Program K (List A) (Option A))
    (ok : ∀ t, (run t p).answer = (keys.flatMap t).head?) :
    (required s keys).length ≤ (run s p).reads.length := by
  have nodup := distinct.sublist (required_sublist s keys)
  simpa only [probes, List.length_map] using
    nodup.length_le_of_subset (first_mandatory distinct s p ok)

theorem ordered_result (s : K → List (Occurrence I V)) (keys : List K) :
    (run s (firstSuccessScan keys)).answer = (keys.flatMap s).head? := by
  rw [firstSuccessScan_eq_concatenate_head]
  suffices concatenate s keys = keys.flatMap s by rw [this]
  induction keys with
  | nil => rfl
  | cons k ks rest => rw [concatenate, List.flatMap_cons, rest]

theorem ordered_cost (s : K → List (Occurrence I V)) (keys : List K) :
    probes s (firstSuccessScan keys) = required s keys := by
  rw [probes, firstSuccessScan_reads_eq]
  induction keys with
  | nil => rfl
  | cons k ks rest =>
    cases h : s k <;> simp [dependencyReads, required, h, rest]

theorem ordered_optimal [DecidableEq K] [Nontrivial (Occurrence I V)] (distinct : keys.Nodup)
    (s : K → List (Occurrence I V))
    (p : Program K (List (Occurrence I V)) (Option (Occurrence I V)))
    (ok : ∀ t, (run t p).answer = (keys.flatMap t).head?) :
    (run s (firstSuccessScan keys)).reads.length ≤ (run s p).reads.length := by
  have cost := first_lower_bound distinct s p ok
  rw [← ordered_cost, probes, List.length_map] at cost
  exact cost

end Mettapedia.Machines.PreparedQuery
