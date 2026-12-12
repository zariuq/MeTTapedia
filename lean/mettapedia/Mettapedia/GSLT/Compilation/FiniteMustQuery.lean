module

public import Mettapedia.GSLT.Core.InevitableObservation
public import Mettapedia.GSLT.Core.PrefixVerdicts
public import Mettapedia.Logic.ASP.Checker

/-! # Universal reachability with partially known successor lists

A finite state space and the success set are fixed. At a sealed state the
published list contains every successor. Elsewhere it contains some enabled
moves, and any additional edge within the state space is possible. Two
explicit completions suffice to decide which verdict follows from this
information. Maximal executions include finite deadlocks and infinite runs.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteMustQuery

open InevitableObservation (Inevitable)
open PrefixVerdicts (Verdict)
variable {X : Type*} [Fintype X] [DecidableEq X]
abbrev Graph (X : Type*) := X → Finset X

def round (g : Graph X) (goal found : Finset X) :=
  goal ∪ Finset.univ.filter fun x => (g x).Nonempty ∧ g x ⊆ found

private theorem mem_round (g : Graph X) (goal found : Finset X) (x : X) :
    x ∈ round g goal found ↔ x ∈ goal ∨ (g x).Nonempty ∧ g x ⊆ found := by simp [round]

private theorem monotone_round (g : Graph X) (goal : Finset X) : Monotone (round g goal) := by
  intro a b grows x mem
  rw [mem_round] at mem ⊢
  exact mem.imp_right fun ⟨live, all⟩ => ⟨live, all.trans grows⟩

def winning (g : Graph X) (goal : Finset X) : Finset X :=
  (round g goal)^[Fintype.card X] ∅

theorem winning_iff (g : Graph X) (goal : Finset X) (x : X) :
    x ∈ winning g goal ↔ Inevitable (fun a b => b ∈ g a) (· ∈ goal) x := by
  have sound (k : Nat) : ∀ a ∈ (round g goal)^[k] ∅,
      Inevitable (fun x y => y ∈ g x) (· ∈ goal) a := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro a member
      rw [Function.iterate_succ_apply',mem_round] at member
      rcases member with hit | ⟨live,all⟩
      · exact .hit hit
      · exact .progress live fun y e => ih y (all e)
  refine ⟨sound _ x, ?_⟩
  have fixed : round g goal (winning g goal) = winning g goal := by
    exact Mettapedia.Logic.ASP.Finset.iterate_card_fixed (monotone_round g goal) Finset.univ
      (fun _ => Finset.subset_univ _)
  intro must
  induction must with
  | hit h => rw [← fixed, mem_round]; exact .inl h
  | progress live _ ih => rw [← fixed, mem_round]; exact .inr ⟨live, fun y hy => ih y hy⟩

structure Snapshot (X : Type*) where
  listed : Graph X
  sealed : Finset X

namespace Snapshot
variable (s : Snapshot X)
section Completions
omit [Fintype X]

def Admits (g : Graph X) := ∀ x, s.listed x ⊆ g x ∧ (x ∈ s.sealed → s.listed x = g x)

def pessimistic : Graph X := fun x =>
  if x ∈ s.sealed then s.listed x else insert x (s.listed x)

def optimistic (goal : Finset X) : Graph X := fun x =>
  if x ∈ s.sealed then s.listed x else s.listed x ∪ goal

theorem admits_pessimistic : s.Admits s.pessimistic := by
  intro x
  by_cases sealed : x ∈ s.sealed <;> simp [pessimistic, sealed]

theorem admits_optimistic (goal : Finset X) : s.Admits (s.optimistic goal) := by
  intro x
  by_cases sealed : x ∈ s.sealed <;> simp [optimistic, sealed]

private abbrev Wins (g : Graph X) (goal : Finset X) := Inevitable (fun a b => b ∈ g a) (· ∈ goal)

private theorem some_goal {g : Graph X} {goal : Finset X} {x : X} (wins : Wins g goal x) : goal.Nonempty := by
  induction wins with
  | hit hx => exact ⟨_,hx⟩
  | progress live _ ih => obtain ⟨y,hy⟩ := live; exact ih y hy

private theorem loop_avoids {g : Graph X} {goal : Finset X} {x : X}
    (miss : x ∉ goal) (loop : x ∈ g x) : ¬ Wins g goal x := by
  intro wins
  exact ((InevitableObservation.maximal_runs_iff _).mp wins).1 ⟨fun _ => x,rfl,fun _ => ⟨miss,loop⟩⟩

private theorem from_pessimistic {g : Graph X} (agrees : s.Admits g) {goal : Finset X} {x : X}
    (wins : Wins s.pessimistic goal x) : Wins g goal x := by
  induction wins with
  | hit h => exact .hit h
  | @progress x live all ih =>
    by_cases hit : x ∈ goal
    · exact .hit hit
    by_cases sealed : x ∈ s.sealed
    · have same : s.pessimistic x = g x := by simpa [pessimistic,sealed] using (agrees x).2 sealed
      exact .progress (same ▸ live) fun y move => ih y (same.symm ▸ move)
    · have loop : x ∈ s.pessimistic x := by simp [pessimistic,sealed]
      exact (loop_avoids hit loop (all x loop)).elim

private theorem to_optimistic {g : Graph X} (agrees : s.Admits g) {goal : Finset X} {x : X}
    (wins : Wins g goal x) : Wins (s.optimistic goal) goal x := by
  have inhabited := some_goal wins
  induction wins with
  | hit h => exact .hit h
  | @progress x live _ ih =>
    by_cases sealed : x ∈ s.sealed
    · have same : s.optimistic goal x = g x := by simpa [optimistic,sealed] using (agrees x).2 sealed
      exact .progress (same.symm ▸ live) fun y move => ih y (same ▸ move)
    · obtain ⟨z, hz⟩ := inhabited
      apply Inevitable.progress ⟨z, by simp [optimistic,sealed,hz]⟩
      intro y member
      rcases (by simpa [optimistic,sealed] using member : y ∈ s.listed x ∨ y ∈ goal) with edge | success
      · exact ih y ((agrees x).1 edge)
      · exact .hit success

end Completions

/-- Both graph completions are achievable. A pending verdict therefore
has an explicit winning completion and an explicit losing one. -/
def ask (goal : Finset X) (x : X) : Verdict :=
  if x ∈ winning s.pessimistic goal then .yes
  else if x ∈ winning (s.optimistic goal) goal then .pending else .no

theorem yes_iff (goal : Finset X) (x : X) : s.ask goal x = .yes ↔
    ∀ g, s.Admits g → Inevitable (fun a b => b ∈ g a) (· ∈ goal) x := by
  constructor
  · intro verdict g agrees
    unfold ask at verdict
    split at verdict
    · rename_i wins; exact s.from_pessimistic agrees ((winning_iff ..).mp wins)
    · split at verdict <;> contradiction
  · intro all
    simp [ask,(winning_iff ..).mpr (all _ s.admits_pessimistic)]

theorem no_iff (goal : Finset X) (x : X) : s.ask goal x = .no ↔
    ∀ g, s.Admits g → ¬ Inevitable (fun a b => b ∈ g a) (· ∈ goal) x := by
  constructor
  · intro verdict g agrees wins
    have best := (winning_iff ..).mpr (s.to_optimistic agrees wins)
    simp [ask,best] at verdict
    split at verdict <;> contradiction
  · intro all
    have worst := mt (winning_iff ..).mp (all _ s.admits_pessimistic)
    have best := mt (winning_iff ..).mp (all _ (s.admits_optimistic goal))
    simp [ask,worst,best]

theorem pending_iff (goal : Finset X) (x : X) : s.ask goal x = .pending ↔
    (∃ g, s.Admits g ∧ Inevitable (fun a b => b ∈ g a) (· ∈ goal) x) ∧
    (∃ g, s.Admits g ∧ ¬ Inevitable (fun a b => b ∈ g a) (· ∈ goal) x) := by
  constructor
  · intro verdict
    unfold ask at verdict
    split at verdict
    · contradiction
    · rename_i loss
      split at verdict
      · rename_i win
        exact ⟨⟨_,s.admits_optimistic goal,(winning_iff ..).mp win⟩,
          ⟨_,s.admits_pessimistic,mt (winning_iff ..).mpr loss⟩⟩
      · contradiction
  · rintro ⟨⟨g,agrees,win⟩,⟨g',agrees',loss⟩⟩
    cases v : s.ask goal x with
    | yes => exact (loss ((s.yes_iff _ _).mp v g' agrees')).elim
    | no => exact ((s.no_iff _ _).mp v g agrees win).elim
    | pending => rfl

/-- The two fixed-point computations implement the general semantic
verdict over all compatible successor graphs. -/
theorem computes_verdict (goal : Finset X) (x : X) :
    PrefixVerdicts.verdict (fun (snap : Snapshot X) g => snap.Admits g)
      (fun g => Inevitable (fun a b => b ∈ g a) (· ∈ goal) x) s = some (s.ask goal x) := by
  have real : ∃ g, s.Admits g := ⟨_,s.admits_pessimistic⟩
  cases v : s.ask goal x with
  | yes => exact (PrefixVerdicts.verdict_yes_iff real).mpr ((s.yes_iff _ _).mp v)
  | no => exact (PrefixVerdicts.verdict_no_iff real).mpr ((s.no_iff _ _).mp v)
  | pending => exact (PrefixVerdicts.verdict_pending_iff ..).mpr ((s.pending_iff _ _).mp v)

end Snapshot

/-- A known non-goal self-loop refutes unrestricted must even with a
success edge and an open successor list. Sealing the single path to the
goal certifies must without completing the rest of the graph. -/
example : let x : Fin 3 := 0
    let goal : Finset (Fin 3) := {1}
    let offered : Graph (Fin 3) := fun v => if v = 0 then {1} else ∅
    (Snapshot.mk offered {0}).ask goal x = .yes ∧
    (Snapshot.mk offered ∅).ask goal x = .pending ∧
    (Snapshot.mk (fun v => insert v (offered v)) ∅).ask goal x = .no ∧
    (Snapshot.mk (fun _ => ∅) {0}).ask goal x = .no := by decide

end Mettapedia.GSLT.Compilation.FiniteMustQuery
