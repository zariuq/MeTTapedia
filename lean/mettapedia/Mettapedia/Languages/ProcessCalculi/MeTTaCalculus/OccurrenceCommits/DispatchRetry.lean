module

public import Mettapedia.GSLT.Coordination.DispatchEquivalence

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.DispatchControls

/-!
# An individual ticket can be served and its client still starve

At the start of epoch n two clients want the current token. The slow
client enters first and is ready at tick two. The other arrives at tick
one and is ready immediately. That client advances the token, which
makes the first ticket stale. A retry in the next epoch is a fresh
ticket. The epochs concatenate at the actual resulting store.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Dispatch.Retry

open Mettapedia.GSLT.Coordination.Dispatch
open Dispatch.Controls (label use Action)

def work (n : ℕ) : ℕ → Job Action
  | 0 => ⟨0,some (2,true),use n (n+2)⟩
  | _ => ⟨1,some (0,true),use n (n+1)⟩

def arrivals (n : ℕ) : Stream (work n) where
  arrivals
    | 0 => {0}
    | 1 => {1}
    | _ => ∅
  onTime := by
    rintro (_|(_|t)) i h <;> simp at h
    · subst i; rfl
    · subst i; rfl

def epoch (p : Policy) (n : ℕ) :=
  run label (work n) {n} (attempts label _ (arrivals n) p 4)

theorem dispatches (n : ℕ) :
    attempts label _ (arrivals n) .ready 4 = [1,0] ∧
    attempts label _ (arrivals n) .arrival 4 = [0,1] := by
  have fixed (p : Policy) (notReserved : p ≠ .reserve) :
      attempts label _ (arrivals n) p 4 = attempts label _ (arrivals 0) p 4 := by
    have same : Equivalent p (work n) (work 0) (conflict label) (conflict label) := by
      exact ⟨fun i => by cases i <;> rfl,fun i => by cases i <;> rfl,
        fun h => (notReserved h).elim⟩
    exact congrArg (fun f => (List.range 4).filterMap f)
      (same.dispatch (arrivals n) (arrivals 0) rfl)
  rw [fixed .ready (by decide),fixed .arrival (by decide)]
  decide +kernel

theorem takes {n m t : ℕ} :
    Enabled label {n} (use m t) ↔ m = n ∧ t ≠ n := by
  constructor
  · intro h
    exact ⟨Finset.mem_singleton.mp (h.taken_subset (Finset.mem_singleton_self _)),
      fun eq => Finset.disjoint_left.mp h.fresh (Finset.mem_singleton_self _)
        (Finset.mem_singleton.mpr eq)⟩
  · rintro ⟨rfl,ne⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [use,ne]

theorem effect (n m : ℕ) : fire {n} (use n m) = {m} := by simp [fire,use]

theorem one (n : ℕ) :
    epoch .ready n = ⟨{n+1},[1],[0]⟩ ∧ epoch .arrival n = ⟨{n+2},[0],[1]⟩ := by
  obtain ⟨r,a⟩ := dispatches n
  unfold epoch
  rw [r,a]
  simp [run,work,takes,effect]

def after : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => (run label (work n) (after n) (attempts label _ (arrivals n) .ready 4)).live

theorem connected (n : ℕ) : after n = {n} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [after,ih]
    exact congrArg Report.live (one n).1

/-- At every finite depth the same two clients can try again, both tickets
reach service, the first client is refused as stale, and the winner makes
the next token. The arrival policy makes a different choice on that very
input. -/
theorem starvation (n : ℕ) :
    let selected p := attempts label _ (arrivals n) p 4
    selected .ready = [1,0] ∧
    run label (work n) (after n) (selected .ready) = ⟨after (n+1),[1],[0]⟩ ∧
    run label (work n) (after n) (selected .arrival) = ⟨{n+2},[0],[1]⟩ := by
  intro selected
  rw [connected n,connected (n+1)]
  exact ⟨(dispatches n).1,one n⟩

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Dispatch.Retry
