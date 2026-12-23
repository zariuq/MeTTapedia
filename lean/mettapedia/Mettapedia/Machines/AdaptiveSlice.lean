module

public import Mettapedia.Machines.ReadOnlyQuery
public import Mettapedia.Machines.ResumableRegion

/-!
# Resuming a machine after an edit to its environment

A transition can read several coordinates, each chosen using the
previous replies. The observed slice refines the existing bounded
machine, with an ordered certificate for all reads before suspension
or a final observation. Validation after an edit preserves the exact
residual and amount already spent. Future work uses the new store.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AdaptiveSlice

open ReadOnlyQuery

variable {Input State Key Value : Type}

structure Machine (Input State Key Value : Type) where
  start : Input → State
  advance : State → Program Key Value (Option State)

namespace Machine

variable (M : Machine Input State Key Value)

abbrev core (store : Key → Value) : MachineCore Input where
  State := State
  load := M.start
  step s := (run store (M.advance s)).answer

/-- A transition consumes one unit only when it moves. Asking for an
already final state still records the reads that established finality. -/
def slice : Nat → State → Program Key Value (State × Nat)
  | 0,s => .pure (s,0)
  | n+1,s => bind (M.advance s) fun
      | none => .pure (s,0)
      | some t => map (fun p => (p.1,p.2+1)) (slice n t)

def observe (store : Key → Value) (n : Nat) (s : State) := run store (M.slice n s)

theorem exact (store : Key → Value) (n : Nat) (s : State) :
    (M.observe store n s).answer = (M.core store).runSlice n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [observe,slice,run_bind,MachineCore.runSlice]
    have step : (M.core store).step s = (run store (M.advance s)).answer := rfl
    rw [step]
    dsimp only
    cases h : (run store (M.advance s)).answer with
    | none => rfl
    | some u =>
      simp only [run_map]
      unfold observe at ih
      rw [ih]

theorem steps (store : Key → Value) (n : Nat) (s : State) :
    (M.core store).Steps s (M.observe store n s).answer.1 := by
  rw [M.exact]
  exact (M.core store).runSlice_steps _ _

theorem done (store : Key → Value) {n : Nat} {s : State}
    (stopped : (M.observe store n s).answer.2 < n) :
    (M.core store).step (M.observe store n s).answer.1 = none := by
  rw [M.exact] at stopped ⊢
  exact (M.core store).runSlice_under_budget_final _ _ stopped

variable {first later : Key → Value} {n : Nat} {s : State}

theorem validated (ok : Agrees later (M.observe first n s).reads) :
    M.observe later n s = M.observe first n s :=
  run_eq_of_agrees _ _ _ ok

/-- Validation covers only the work already done. Subsequent reads
can observe newly installed definitions. -/
theorem resume (extra : Nat) (ok : Agrees later (M.observe first n s).reads) :
    (M.observe later (n + extra) s).answer =
      let before := (M.observe first n s).answer
      let after := (M.observe later extra before.1).answer
      (after.1,before.2 + after.2) := by
  rw [← M.validated ok]
  simp only [M.exact]
  exact (M.core later).runSlice_add n extra s

theorem stable (extra : Nat) (ok : Agrees later (M.observe first n s).reads)
    (stopped : (M.observe first n s).answer.2 < n) :
    (M.observe later (n+extra) s).answer = (M.observe first n s).answer := by
  have terminal := M.done later (n := n) (s := s) (by rwa [M.validated ok])
  rw [M.validated ok] at terminal
  rw [M.resume extra ok]
  simp only [M.exact later,MachineCore.runSlice_of_final _ _ terminal, Nat.add_zero]

theorem exhausts_prefix (store : Key → Value) {more : Nat} (le : n ≤ more)
    (full : (M.observe store more s).answer.2 = more) :
    (M.observe store n s).answer.2 = n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have spent := (M.core store).runSlice_used_le n s
  rw [← M.exact] at spent
  apply Nat.le_antisymm spent
  by_contra missing
  rw [M.stable k (run_agrees _ _) (by omega : (M.observe store n s).answer.2 < n)] at full
  omega

end Machine

end Mettapedia.Machines.AdaptiveSlice
