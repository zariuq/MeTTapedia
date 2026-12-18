module

public import Mettapedia.GSLT.Termination.Filtered

/-!
# Reading back an infinite run

Under terminating administration, every infinite target run from a related state is read back
along that same run to an infinite source run. The source run visits states related to the
target run at strictly increasing times (`infinite_run_read_back`). Divergence reflection
(`diverges_reflected`) only produces some infinite source run; this theorem keeps the given one.
The readback stays at a source state while the target step keeps it related, and otherwise takes
the source step the readback supplies. A run that stays forever would be an infinite
administrative run.

In the realization of a filtered diagram the same holds under a compatible rank
(`realization_run_read_back`). Terminating administration fails for any hosting of a source
self-loop; the readback under terminating silence (`infinite_run_read_back_of_silence`), under a
ranked readback, and under a deferred rank of a realization covers those hostings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Termination

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational

universe uA uB

variable {A : GSLT.{uA}} {B : GSLT.{uB}}

/-- **The given infinite target run is read back to an infinite source run.** -/
theorem infinite_run_read_back (R : OperationalReadback A B)
    (administration : TerminatingAdministration R) {a : A.Term}
    (targetRun : ℕ → B.Term) (start : R.related a (targetRun 0))
    (steps : ∀ n, B.Step (targetRun n) (targetRun (n + 1))) :
    ∃ (sourceRun : ℕ → A.Term) (times : ℕ → ℕ), StrictMono times ∧ sourceRun 0 = a ∧
      (∀ i, A.Step (sourceRun i) (sourceRun (i + 1))) ∧
      ∀ i, R.related (sourceRun i) (targetRun (times i)) := by
  classical
  have visible : ∀ n (s : A.Term), R.related s (targetRun n) → ¬ R.related s (targetRun (n + 1)) →
      ∃ b, A.Step s b ∧ R.related b (targetRun (n + 1)) := by
    intro n s here notThere
    rcases R.readStep here (steps n) with same | moved
    · exact absurd same notThere
    · exact moved
  choose! successor successorStep successorRelated using visible
  let next : ℕ → A.Term → A.Term := fun n s =>
    if R.related s (targetRun (n + 1)) then s else successor n s
  let current : ℕ → A.Term := fun n => Nat.rec a (fun k s => next k s) n
  have current_succ (n : ℕ) : current (n + 1) = next n (current n) := rfl
  have related_current : ∀ n, R.related (current n) (targetRun n) := by
    intro n
    induction n with
    | zero => exact start
    | succ n ih =>
        rw [current_succ]
        by_cases stays : R.related (current n) (targetRun (n + 1))
        · simp only [next, stays, ite_true]
        · simp only [next, stays, ite_false]
          exact successorRelated n (current n) ih stays
  have stay (n : ℕ) (stays : R.related (current n) (targetRun (n + 1))) :
      current (n + 1) = current n := by
    rw [current_succ]
    simp only [next, stays, ite_true]
  have move (n : ℕ) (moves : ¬ R.related (current n) (targetRun (n + 1))) :
      A.Step (current n) (current (n + 1)) := by
    rw [current_succ]
    simp only [next, moves, ite_false]
    exact successorStep n (current n) (related_current n) moves
  have flat : ∀ m k, (∀ n, m ≤ n → n < m + k → R.related (current n) (targetRun (n + 1))) →
      current (m + k) = current m := by
    intro m k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
        intro staying
        rw [← Nat.add_assoc, stay (m + k) (staying (m + k) (by omega) (by omega))]
        exact ih fun n low high => staying n low (by omega)
  have eventually : ∀ m, ∃ n, m ≤ n ∧ ¬ R.related (current n) (targetRun (n + 1)) := by
    intro m
    by_contra never
    push Not at never
    have constant : ∀ k, current (m + k) = current m :=
      fun k => flat m k fun n low _ => never n low
    have chain : ∀ k, Administrative R (current m) (targetRun (m + k)) (targetRun (m + k + 1)) := by
      intro k
      refine ⟨?_, steps (m + k), ?_⟩
      · rw [← constant k]
        exact related_current (m + k)
      · have there := never (m + k) (Nat.le_add_right m k)
        rwa [constant k] at there
    exact (not_acc_iff_exists_descending_chain.mpr
      ⟨fun k => targetRun (m + k), congrArg targetRun (Nat.add_zero m), fun k => chain k⟩)
      (administration (related_current m))
  let first : ℕ → ℕ := fun m => Nat.find (eventually m)
  have first_spec (m : ℕ) :
      m ≤ first m ∧ ¬ R.related (current (first m)) (targetRun (first m + 1)) :=
    Nat.find_spec (eventually m)
  have first_min (m n : ℕ) (low : m ≤ n) (moves : ¬ R.related (current n) (targetRun (n + 1))) :
      first m ≤ n :=
    Nat.find_min' (eventually m) ⟨low, moves⟩
  have before_first (m : ℕ) : current (first m) = current m := by
    have spread := flat m (first m - m) fun n low high => by
      by_contra moves
      have := first_min m n low moves
      omega
    rwa [Nat.add_sub_cancel' (first_spec m).1] at spread
  let times : ℕ → ℕ := fun i => Nat.rec (first 0) (fun _ t => first (t + 1)) i
  have times_succ (i : ℕ) : times (i + 1) = first (times i + 1) := rfl
  have mono : StrictMono times := strictMono_nat_of_lt_succ fun i => by
    rw [times_succ]
    have := (first_spec (times i + 1)).1
    omega
  refine ⟨fun i => current (times i), times, mono, ?_, fun i => ?_, fun i => related_current _⟩
  · exact before_first 0
  · show A.Step (current (times i)) (current (times (i + 1)))
    rw [times_succ, before_first (times i + 1)]
    have moves : ¬ R.related (current (times i)) (targetRun (times i + 1)) := by
      cases i with
      | zero => exact (first_spec 0).2
      | succ i => exact (first_spec (times i + 1)).2
    exact move (times i) moves

/-- **In the realization of a filtered diagram**, with a compatible rank, every infinite run of the
realized target from a related state is read back along it to an infinite run of the realized
source. -/
theorem realization_run_read_back {J : Type*} [_root_.CategoryTheory.SmallCategory J]
    [_root_.CategoryTheory.IsFilteredOrEmpty J]
    {D E : _root_.CategoryTheory.Functor J OperationalTheory} {C : Filtered.StagewiseCorrespondence D E}
    {W : Type*} [Preorder W] [WellFoundedLT W] (rank : Filtered.CompatibleRank C W)
    {x : OperationalColimits.Term D} (targetRun : ℕ → OperationalColimits.Term E)
    (start : C.Related x (targetRun 0))
    (steps : ∀ n, (OperationalColimits.theory E).Step (targetRun n) (targetRun (n + 1))) :
    ∃ (sourceRun : ℕ → OperationalColimits.Term D) (times : ℕ → ℕ), StrictMono times ∧
      sourceRun 0 = x ∧ (∀ i, (OperationalColimits.theory D).Step (sourceRun i) (sourceRun (i + 1))) ∧
      ∀ i, C.Related (sourceRun i) (targetRun (times i)) :=
  infinite_run_read_back C.readback rank.administration_terminates targetRun start steps

#print axioms infinite_run_read_back
#print axioms realization_run_read_back

end Mettapedia.GSLT.Termination
