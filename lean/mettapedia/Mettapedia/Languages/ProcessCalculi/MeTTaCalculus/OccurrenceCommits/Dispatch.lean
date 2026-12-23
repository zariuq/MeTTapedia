module

public import Mettapedia.GSLT.Coordination.DispatchProgress
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Waves

/-!
# Dispatch order and publication validity are separate choices

This comparison is for occurrence commits with fixed labels. It includes
absence, counted regions, destructive claims, shared reads and output
freshness. For frame-changing calculations use the full program record
and its knowledge policy as well.

The queue chooses a ticket. Validation may retire that ticket as stale.
Only successful publications appear in the atomic history. A reservation
that excludes interference lets a prepared commit remain enabled through
an arbitrary run of other, possibly mutually dependent commits.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Dispatch

open Mettapedia.GSLT.Coordination.Dispatch

universe u v
variable {O : Type u} [DecidableEq O] {R : Type v}
  (label : O → R) (work : ℕ → Job (Commit O R))

def conflict (c d : Commit O R) := ¬ Independent label c d

instance : DecidableRel (conflict label) := fun c d => by
  unfold conflict Independent Clash Spoils WritesInto
  infer_instance

abbrev events (ids : List ℕ) := ids.map fun i => (work i).claim

structure Report (O : Type u) where
  live : Finset O
  committed : List ℕ
  stale : List ℕ

/-- Validate the actual prepared selection, including its negative reads.
An attempt cannot fall back to a different ticket. -/
def run (store : Finset O) : List ℕ → Report O
  | [] => ⟨store,[],[]⟩
  | i :: rest =>
    let c := (work i).claim
    if Enabled label store c then
      let tail := run (fire store c) rest
      {tail with committed := i :: tail.committed}
    else
      let tail := run store rest
      {tail with stale := i :: tail.stale}

theorem correct (store : Finset O) (ids : List ℕ) :
    let out := run label work store ids
    out.committed.Sublist ids ∧ out.stale.Sublist ids ∧
      out.committed.length + out.stale.length = ids.length ∧
      Executable label store (events work out.committed) ∧
      out.live = fireList store (events work out.committed) := by
  induction ids generalizing store with
  | nil => exact ⟨.slnil,.slnil,rfl,.nil _,rfl⟩
  | cons i ids ih =>
    rw [run]
    dsimp only
    split
    · rename_i h
      obtain ⟨kept,lost,n,ex,out⟩ := ih (fire store (work i).claim)
      exact ⟨.cons_cons i kept,.cons i lost,by simp only [List.length_cons]; omega,.cons h ex,out⟩
    · obtain ⟨kept,lost,n,ex,out⟩ := ih store
      exact ⟨.cons i kept,.cons_cons i lost,by simp only [List.length_cons]; omega,ex,out⟩

theorem all_iff (store : Finset O) (ids : List ℕ) :
    (run label work store ids).stale = [] ↔ Executable label store (events work ids) := by
  induction ids generalizing store with
  | nil => exact ⟨fun _ => .nil _,fun _ => rfl⟩
  | cons i ids ih =>
    rw [run,events,List.map_cons,executable_cons_iff]
    dsimp only
    split
    · rename_i h
      simpa only [h,true_and] using ih (fire store (work i).claim)
    · rename_i h
      simp [h]

theorem single_pass (store : Finset O) (ids : List ℕ)
    (can : Executable label store (events work ids)) :
    run label work store ids = ⟨fireList store (events work ids),ids,[]⟩ := by
  induction ids generalizing store with
  | nil => rfl
  | cons i ids ih =>
    obtain ⟨ok,tail⟩ := executable_cons_iff.mp can
    rw [run]
    dsimp only
    rw [ite_eq_left ok,ih _ tail]
    rfl

theorem independent_batch (store : Finset O) (ids : List ℕ)
    (enabled : ∀ i ∈ ids, Enabled label store (work i).claim)
    (independent : (events work ids).Pairwise (Independent label)) :
    run label work store ids = ⟨fireList store (events work ids),ids,[]⟩ := by
  apply single_pass
  apply executable_of_pairwise_independent _ independent
  intro c mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact enabled i hi

/-- Exact condition for both orders to publish both prepared events.
A common final set cannot stand in for the two acceptance proofs. -/
theorem two_orders {store : Finset O} {i j : ℕ}
    (hi : Enabled label store (work i).claim) (hj : Enabled label store (work j).claim) :
    Independent label (work i).claim (work j).claim ↔
      (run label work store [i,j]).stale = [] ∧
      (run label work store [j,i]).stale = [] ∧
      (run label work store [i,j]).live = (run label work store [j,i]).live := by
  constructor
  · intro h
    obtain ⟨ij,ji⟩ := (independent_iff_both_orders hi hj).mp h
    have left := single_pass label work store [i,j] (.cons hi (.cons ij (.nil _)))
    have right := single_pass label work store [j,i] (.cons hj (.cons ji (.nil _)))
    rw [left,right]
    exact ⟨rfl,rfl,fire_comm hi hj⟩
  · rintro ⟨ij,ji,_⟩
    rw [all_iff] at ij ji
    exact (independent_iff_both_orders hi hj).mpr
      ⟨(executable_cons_iff.mp (executable_cons_iff.mp ij).2).1,
       (executable_cons_iff.mp (executable_cons_iff.mp ji).2).1⟩

/-- An older active request can be passed under the reservation rule
only by a compatible one. They may share read-only resources. -/
theorem bypass {t i j : ℕ} {pool : Finset ℕ}
    (served : Pick .reserve work (conflict label) t pool j)
    (inside : i ∈ pool) (active : (work i).Active t)
    (earlier : key .reserve work i < key .reserve work j) :
    Independent label (work i).claim (work j).claim :=
  not_not.mp (served.1.2.2 i inside active earlier)

/-- Only the blocking direction needs protection for validity.
Reordering the two events additionally needs the reverse direction. -/
theorem safe_gap {store : Finset O} {held : Commit O R} {middle : List (Commit O R)}
    (ready : Enabled label store held) (steps : Executable label store middle)
    (safe : ∀ c ∈ middle, ¬ Clash held c ∧ ¬ Spoils label c held) :
    Enabled label (fireList store middle) held := by
  induction steps with
  | nil => exact ready
  | @cons s d ds h _ ih =>
    exact ih ((enabled_fire_iff ready h).mpr (safe _ List.mem_cons_self))
      (fun e he => safe _ (List.mem_cons_of_mem _ he))

/-- The order attempted in a prefix of actual dispatches. -/
def attempts (stream : Stream work) (policy : Policy) (ticks : ℕ) :=
  (List.range ticks).filterMap (stream.serve policy (conflict label))

theorem dispatch_atomic (stream : Stream work) (policy : Policy) (ticks : ℕ) (store : Finset O) :
    let out := run label work store (attempts label work stream policy ticks)
    Executable label store (events work out.committed) ∧
      out.live = fireList store (events work out.committed) :=
  (correct label work store _).2.2.2

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Dispatch
