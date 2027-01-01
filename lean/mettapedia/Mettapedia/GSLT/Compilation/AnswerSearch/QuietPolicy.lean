module

public import Mettapedia.GSLT.Compilation.AnswerSearch.QuietTraversal

/-!
# When the choice of recovery policy is immaterial

The exact test for erasing a run-time delimiter is absence of an escaping
raise in the direct call. It does not require the call to terminate.
A pause protects all of the unvisited suffix, including any faults there.
The test lifts to higher-order combinators on the elements they visit.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Quiet

open Mettapedia.Logic.ConstraintTypes (Trace)

variable {A B C F E : Type}

theorem recovered_clean (x : Run A F E) : raised? (quiet x) = none := by
  rw [raised?, quiet_terminal, pending?]
  cases x.terminalFault with
  | none => rfl
  | some stop => cases stop <;> rfl

theorem clean_append_iff (x y : Run A F E) :
    raised? (x.append y) = none ↔
      raised? x = none ∧ (x.terminalFault = none → raised? y = none) := by
  cases last : x.terminalFault with
  | none =>
    rw [raised?, (append_ended _ last).2.2.1]
    simp [raised?, last]
  | some why =>
    rw [append_stopped _ last]
    simp

theorem perBranch_clean (xs : List (Run A F E)) : raised? (perBranch xs) = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact (clean_append_iff (quiet x) (perBranch xs)).mpr ⟨recovered_clean _, fun _ => ih⟩

theorem invoke_of_clean (policy : Policy) {xs : List (Run A F E)}
    (clean : raised? (chain xs) = none) : invoke policy xs = chain xs := by
  cases policy with
  | direct => rfl
  | oneScope => exact (quiet_iff _).mpr clean
  | eachScope =>
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have h := (clean_append_iff x (chain xs)).mp clean
      change (quiet x).append (invoke .eachScope xs) = x.append (chain xs)
      rw [(quiet_iff _).mpr h.1]
      cases last : x.terminalFault with
      | none => rw [ih (h.2 last)]
      | some stop => rw [append_stopped _ last, append_stopped _ last]

theorem erase_handler_iff (policy : Policy) (recovering : policy ≠ .direct)
    (xs : List (Run A F E)) :
    invoke policy xs = chain xs ↔ raised? (chain xs) = none := by
  refine ⟨fun same => ?_, invoke_of_clean policy⟩
  rw [← same]
  cases policy with
  | direct => exact (recovering rfl).elim
  | oneScope => exact recovered_clean _
  | eachScope => exact perBranch_clean _

/-- All three traversal operators use the same local premise. The proof
is by induction on the list, so no hypothesis is imposed on other inputs. -/
theorem traverse_clean (policy : Policy) (callback : A → List (Run B F E))
    (ok : B → Bool) (xs : List A) (clean : ∀ a ∈ xs, raised? (chain (callback a)) = none) :
    mapAll (fun a => invoke policy (callback a)) xs = mapAll (fun a => chain (callback a)) xs ∧
    filterAll ok (fun a => invoke policy (callback a)) xs = filterAll ok (fun a => chain (callback a)) xs := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨mapEq, filterEq⟩ := ih (fun a h => clean a (List.mem_cons_of_mem _ h))
    have same := invoke_of_clean policy (clean _ List.mem_cons_self)
    simp only [mapAll, filterAll, same, mapEq, filterEq, and_self]

theorem fold_clean (policy : Policy) (callback : B → A → List (Run B F E))
    (xs : List A) (acc : B) (clean : ∀ a ∈ xs, ∀ b, raised? (chain (callback b a)) = none) :
    foldAll (fun b a => invoke policy (callback b a)) xs acc =
      foldAll (fun b a => chain (callback b a)) xs acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    have same := invoke_of_clean policy (clean _ List.mem_cons_self acc)
    have rest := fun b => ih b (fun a h => clean a (List.mem_cons_of_mem _ h))
    simp only [foldAll, same, rest]

/-- A winning predicate packet before the first error makes both recovery
policies agree on the Boolean result and the complete effect prefix. -/
theorem predicate_agrees (ok : A → Bool) (xs : List (Run A F E))
    (found : ∃ a ∈ (cutoff xs).answers, ok a = true) :
    hit ok (perBranch xs) = hit ok (cutoff xs) := by
  rw [hit, hit, (split_recovery xs).1, probe_short_circuit found]

/-- A matching result strictly after the first escaping raise separates
the two policies, even if a filter discards answer multiplicity. -/
theorem late_predicate (ok : A → Bool) (xs : List (Run A F E))
    (miss : (cutoff xs).answers.any ok = false)
    (late : ∃ a ∈ (remaining xs).answers, ok a = true) :
    view (hit ok (cutoff xs)) (.done [false]) ∧ view (hit ok (perBranch xs)) (.done [true]) := by
  obtain ⟨a, mem, truth⟩ := late
  have done : (cutoff xs).terminalFault = none := by
    rcases (split_recovery xs).2 with done | empty
    · exact done
    · simp [empty, Trace.answers] at mem
  refine ⟨(hit_false_iff ..).mpr ⟨done, miss⟩, (hit_true_iff ..).mpr ⟨a, ?_, truth⟩⟩
  rw [(extra_events xs).1]
  exact List.mem_append_right _ mem

end Mettapedia.GSLT.Compilation.AnswerSearch.Quiet
