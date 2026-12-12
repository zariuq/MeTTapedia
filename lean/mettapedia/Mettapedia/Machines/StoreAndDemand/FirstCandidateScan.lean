module

public import Mettapedia.Machines.StoreAndDemand.FirstContinuation
import all Batteries.Data.Except

/-!
# First demand through a borrowed candidate scan

An ordered frontier may over-offer. It may discard only an occurrence
known not to match, not one the local decoder cannot decide. Apply the
continuation to each delivered binding in order; an unsuccessful
continuation resumes the scan. Comparison with a materialized word does not
give permission to reorder occurrences, discard multiplicity, or erase
source-side effects.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StoreAndDemand.FirstCandidateScan

open FirstContinuation (Signal Visit visitWord)

variable {Slot Candidate Value Answer Event Reason : Type}

def offerOf : Except Reason (Option Value) → Option (Signal Value Event Reason)
  | .ok none => none
  | .ok (some value) => some (.offer value)
  | .error reason => some (.refuse reason)

def offered (matchOne : Candidate → Except Reason (Option Value)) (frontier : List Candidate) :
    List (Signal Value Event Reason) :=
  frontier.filterMap (offerOf ∘ matchOne)

/-- The consumer reads the catalog at each reached coordinate rather than
materializing the frontier. The catalog belongs to the same pinned view
throughout this call. -/
def scan (catalog : Slot → Candidate) (matchOne : Candidate → Except Reason (Option Value))
    (receive : Value → List (Signal Answer Event Reason)) : List Slot → Visit Answer Event Reason
  | [] => ⟨[], none⟩
  | slot :: rest =>
    match matchOne (catalog slot) with
    | .ok none => scan catalog matchOne receive rest
    | .ok (some value) => (visitWord (receive value)).follow (fun () => scan catalog matchOne receive rest)
    | .error reason => ⟨[.refuse reason], some (.error reason)⟩

theorem scan_matches_copied (catalog : Slot → Candidate)
    (matchOne : Candidate → Except Reason (Option Value))
    (receive : Value → List (Signal Answer Event Reason)) (frontier : List Slot) :
    scan catalog matchOne receive frontier =
      FirstContinuation.run receive (offered matchOne (frontier.map catalog)) := by
  induction frontier with
  | nil => rfl
  | cons slot rest ih =>
    cases verdict : matchOne (catalog slot) with
    | error why => simp [scan, offered, offerOf, verdict, FirstContinuation.run]
    | ok taken => cases taken <;> simp [scan, offered, offerOf, verdict, FirstContinuation.run, ih]

/-- Over-offering is harmless to the ordered *delivery* word. This requires
that every pruned occurrence was refuted, not merely unsupported locally. -/
theorem refutations_may_be_pruned (matchOne : Candidate → Except Reason (Option Value))
    (keep : Candidate → Bool) (source : List Candidate)
    (covers : ∀ value ∈ source, keep value = false → matchOne value = .ok none) :
    offered (Event := Event) matchOne (source.filter keep) = offered matchOne source := by
  induction source with
  | nil => rfl
  | cons candidate rest ih =>
    have tail := ih (fun value member => covers value (List.mem_cons_of_mem _ member))
    cases selected : keep candidate with
    | true =>
      cases shown : offerOf (Event := Event) (matchOne candidate) with
      | none => simpa [selected, offered, Function.comp_def, shown] using tail
      | some signal =>
        simpa [selected, offered, Function.comp_def, shown] using congrArg (List.cons signal) tail
    | false =>
      have no := covers candidate List.mem_cons_self selected
      simpa [List.filter_cons, selected, offered, offerOf, no] using tail

theorem ordered_index_decision (catalog : Slot → Candidate)
    (matchOne : Candidate → Except Reason (Option Value))
    (receive : Value → List (Signal Answer Event Reason)) (frontier : List Slot)
    (keep : Candidate → Bool) (source : List Candidate)
    (readback : frontier.map catalog = source.filter keep)
    (covers : ∀ value ∈ source, keep value = false → matchOne value = .ok none) :
    scan catalog matchOne receive frontier = FirstContinuation.run receive (offered matchOne source) := by
  rw [scan_matches_copied, readback, refutations_may_be_pruned matchOne keep source covers]

/-- A current projection and a live index may have different coordinates
and over-offer different refutations. Policy may choose either when both
select from the same reached occurrence word in its order. -/
theorem two_current_readers_agree {OtherSlot : Type}
    (left : Slot → Candidate) (right : OtherSlot → Candidate)
    (matchOne : Candidate → Except Reason (Option Value))
    (receive : Value → List (Signal Answer Event Reason))
    (l : List Slot) (r : List OtherSlot) (keepL keepR : Candidate → Bool) (source : List Candidate)
    (leftWord : l.map left = source.filter keepL) (rightWord : r.map right = source.filter keepR)
    (leftCovers : ∀ value ∈ source, keepL value = false → matchOne value = .ok none)
    (rightCovers : ∀ value ∈ source, keepR value = false → matchOne value = .ok none) :
    scan left matchOne receive l = scan right matchOne receive r := by
  rw [ordered_index_decision left matchOne receive l keepL source leftWord leftCovers,
      ordered_index_decision right matchOne receive r keepR source rightWord rightCovers]

theorem scan_after_refuted_prefix (catalog : Slot → Candidate)
    (matchOne : Candidate → Except Reason (Option Value))
    (receive : Value → List (Signal Answer Event Reason)) (prefix_ suffix : List Slot)
    (refuted : ∀ slot ∈ prefix_, matchOne (catalog slot) = .ok none) :
    scan catalog matchOne receive (prefix_ ++ suffix) =
      scan catalog matchOne receive suffix := by
  induction prefix_ with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.cons_append, scan, refuted slot List.mem_cons_self]
    exact ih fun point present => refuted point (List.mem_cons_of_mem _ present)

/-- Physical slots have the library prefix first. Count only its selected
occurrences and rotate at that count: this is exactly selecting the
module's own occurrences before the prefix, without changing either
segment's order or multiplicity. -/
theorem sampled_module_order (library own : List Candidate) (keep : Candidate → Bool) :
    let captured := (library ++ own).filter keep
    let cut := (library.filter keep).length
    captured.drop cut ++ captured.take cut = (own ++ library).filter keep := by
  simp [List.filter_append]

namespace Handoff

/-- Local execution either finishes or releases the same pinned reader at
the first unhandled occurrence. The occurrence is still pending. -/
inductive Checkpoint (Slot Answer Event Reason : Type) where
  | finished (result : Visit Answer Event Reason)
  | paused (paid : List (Signal Answer Event Reason)) (next : Slot) (suffix : List Slot)

def Checkpoint.follow (head : Visit Answer Event Reason)
    (rest : Unit → Checkpoint Slot Answer Event Reason) : Checkpoint Slot Answer Event Reason :=
  match head.decision with
  | some _ => .finished head
  | none =>
    match rest () with
    | .finished tail => .finished ⟨head.paid ++ tail.paid, tail.decision⟩
    | .paused paid next suffix => .paused (head.paid ++ paid) next suffix

/-- No local result is a request to hand ownership back, not an empty observation. -/
def stage (catalog : Slot → Candidate)
    (tryLocal : Candidate → Option (List (Signal Answer Event Reason))) :
    List Slot → Checkpoint Slot Answer Event Reason
  | [] => .finished ⟨[], none⟩
  | slot :: rest =>
    match tryLocal (catalog slot) with
    | none => .paused [] slot rest
    | some word => Checkpoint.follow (visitWord word) (fun () => stage catalog tryLocal rest)

def finish (catalog : Slot → Candidate) (owner : Candidate → List (Signal Answer Event Reason)) :
    Checkpoint Slot Answer Event Reason → Visit Answer Event Reason
  | .finished visit => visit
  | .paused paid next suffix =>
    (⟨paid, none⟩ : Visit Answer Event Reason).follow fun () =>
      visitWord ((next :: suffix).flatMap (owner ∘ catalog))

private theorem finish_follow (catalog : Slot → Candidate)
    (owner : Candidate → List (Signal Answer Event Reason)) (head : Visit Answer Event Reason)
    (rest : Unit → Checkpoint Slot Answer Event Reason) :
    finish catalog owner (Checkpoint.follow head rest) =
      head.follow (fun () => finish catalog owner (rest ())) := by
  cases decision : head.decision with
  | some _ => simp [Checkpoint.follow, finish, Visit.follow, decision]
  | none =>
    cases later : rest () <;>
      simp [Checkpoint.follow, finish, Visit.follow, decision, later, List.append_assoc]

/-- An eligible local advance can pay a prefix; the owner then need not
repeat it. Agreement is per candidate on the paid word and its decision,
not on native time, nor merely on the eventual answer. -/
theorem resume_exact (catalog : Slot → Candidate)
    (tryLocal : Candidate → Option (List (Signal Answer Event Reason)))
    (owner : Candidate → List (Signal Answer Event Reason)) (frontier : List Slot)
    (localExact : ∀ candidate word, tryLocal candidate = some word →
      visitWord word = visitWord (owner candidate)) :
    finish catalog owner (stage catalog tryLocal frontier) =
      visitWord (frontier.flatMap (owner ∘ catalog)) := by
  induction frontier with
  | nil => rfl
  | cons slot suffix ih =>
    cases tried : tryLocal (catalog slot) with
    | none => simp [stage, tried, finish, Visit.follow]
    | some word =>
      rw [stage, tried, finish_follow, List.flatMap_cons, FirstContinuation.visit_append,
        localExact _ _ tried, ih]
      rfl

/-- A pause does not consume the occurrence that caused the handoff. -/
theorem exact_remainder (catalog : Slot → Candidate)
    (tryLocal : Candidate → Option (List (Signal Answer Event Reason)))
    (frontier : List Slot) (paid : List (Signal Answer Event Reason)) (next : Slot)
    (suffix : List Slot) (paused : stage catalog tryLocal frontier = .paused paid next suffix) :
    ∃ completed, frontier = completed ++ next :: suffix ∧ tryLocal (catalog next) = none := by
  induction frontier generalizing paid with
  | nil => cases paused
  | cons slot tail ih =>
    cases tried : tryLocal (catalog slot) with
    | none =>
      simp only [stage, tried, Checkpoint.paused.injEq] at paused
      obtain ⟨_, rfl, rfl⟩ := paused
      exact ⟨[], rfl, tried⟩
    | some word =>
      cases decision : (visitWord word).decision with
      | some _ => simp [stage, tried, Checkpoint.follow, decision] at paused
      | none =>
        cases later : stage catalog tryLocal tail with
        | finished _ => simp [stage, tried, Checkpoint.follow, decision, later] at paused
        | paused seen here rest =>
          simp only [stage, tried, Checkpoint.follow, decision, later, Checkpoint.paused.injEq]
            at paused
          obtain ⟨_, rfl, rfl⟩ := paused
          obtain ⟨completed, rfl, other⟩ := ih seen later
          exact ⟨slot :: completed, rfl, other⟩

namespace Controls

def localRead : Nat → Option (List (Signal Nat String Unit))
  | 0 => some [.event "earlier"]
  | 1 => none
  | n => some [.offer n]

def ownerRead : Nat → List (Signal Nat String Unit)
  | 0 => [.event "earlier"]
  | 1 => [.event "owner only", .offer 1]
  | n => [.offer n]

theorem pause_preserves_the_occurrence_and_its_later_sibling :
    stage id localRead [0, 0, 1, 2] = .paused [.event "earlier", .event "earlier"] 1 [2] := rfl

theorem resume_does_not_repeat_the_paid_prefix :
    (finish id ownerRead (stage id localRead [0, 0, 1, 2])).paid =
      [.event "earlier", .event "earlier", .event "owner only", .offer 1] ∧
    (finish id ownerRead (.paused [.event "earlier", .event "earlier"] 0 [0, 1, 2])).paid ≠
      (finish id ownerRead (stage id localRead [0, 0, 1, 2])).paid := by decide

theorem advancing_past_an_unhandled_occurrence_changes_the_answer :
    (finish id ownerRead (.paused [.event "earlier"] 2 [])).decision ≠
      (finish id ownerRead (stage id localRead [0, 1, 2])).decision := by decide

end Controls
end Handoff

namespace Controls

def pick : Nat → Except Unit (Option Nat)
  | 0 => .ok none
  | 3 => .error ()
  | value => .ok (some value)

def resume : Nat → List (Signal Nat String Unit)
  | 1 => [.event "does not settle"]
  | value => [.offer value]

theorem dropping_only_refutations_preserves_resumption :
    let result := scan id pick resume [1, 1, 2, 3]
    result.paid = [.event "does not settle", .event "does not settle", .offer 2] ∧
      result.decision = (scan id pick resume [0, 1, 0, 1, 2, 3]).decision := by decide

theorem undecided_is_not_a_refutation :
    (scan id pick resume [1, 3, 2]).decision ≠ (scan id pick resume [1, 2]).decision := by decide

theorem a_reordered_frontier_can_change_the_first_result :
    (scan id pick resume [2, 4]).decision ≠ (scan id pick resume [4, 2]).decision := by decide

namespace Address

/-- Equal coordinate words need not select the same occurrence after a swap.
This models why the compiled scan consumes the pinned catalog, not raw slots
reopened at a later revision. -/
theorem a_new_catalog_can_move_a_coordinate :
    (scan (fun position => if position then 4 else 2) pick resume [false]).decision ≠
      (scan (fun position => if position then 2 else 4) pick resume [false]).decision := by decide

/-- Agreement on every old hit does not imply completeness after an
insertion. The stamp must cover the whole candidate question. -/
theorem unchanged_old_hits_do_not_cover_an_inserted_occurrence :
    (scan id pick resume [2]).decision ≠
      (scan id pick resume [4, 2]).decision := by decide

/-- An order boundary is part of the view, even with identical atoms. -/
theorem an_import_boundary_changes_the_first_observer :
    let physical := [2, 4]
    (scan id pick resume (physical.drop 0 ++ physical.take 0)).decision ≠
      (scan id pick resume (physical.drop 1 ++ physical.take 1)).decision := by decide

end Address
end Controls
end Mettapedia.Machines.StoreAndDemand.FirstCandidateScan
