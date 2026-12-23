module

public import Mettapedia.Languages.Lean.Spec.Versions.HeadRepair
public import Mettapedia.Languages.Lean.Spec.Versions.EntryControls

/-!
# Separating proof reuse, head reuse and search reuse

The two definitions pass the checked admission histories in ReuseControls.
Here the input to repair is a long saved run, without a manually selected
cut. The edit changes the second transition. An unrelated extension keeps
the final observation too.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.RepairControls

open ReuseControls EntryControls
open Mettapedia.Machines.AdaptiveSlice

def start := Head.begin aliasTerm
def saved := Head.checkpoint old 0 .safe 9 start

theorem edit_cut :
    (Head.repair edit 0 .safe 9 saved).2 = 1 ∧
    (Head.repair extra 0 .safe 9 saved).2 = 3 ∧
    (Head.repair edit 0 .safe 0 saved).2 = 0 := by decide +kernel

theorem edit_result :
    Head.result 3 (Head.repair edit 0 .safe 3 saved).1 = .ok changed ∧
    (Machine.summarize start (Head.repair edit 0 .safe 3 saved).1.journal).reads =
      [((`Alias,[]),.body leaf),((`Leaf,[]),.body changed)] := by
  constructor
  · rw [Head.repaired_answer]
    exact after
  · rw [Head.repaired]
    rfl

theorem edit_twice :
    let middle := (Head.repair edit 0 .safe 3 saved).1
    (Head.repair extra 0 .safe 3 middle).2 = 1 ∧
    Head.result 3 (Head.repair extra 0 .safe 3 middle).1 = .ok original := by
  dsimp only
  constructor
  · rw [Head.repaired]
    decide +kernel
  · rw [Head.repaired_answer]
    exact (Head.stable validation.2.2 (by rw [before]; nofun) le_rfl).trans before

/-- Two moves suffice to reach the final state. A third attempt is needed
to observe finality. The original run had nine units available. -/
theorem first_final (m : Nat) :
    Head.answer extra 0 .safe m start =
      if 2 < m then .ok original else .out := by
  have observed : Head.validate extra 0 .safe (capture 9) = true := by decide +kernel
  have settled : Head.answer old 0 .safe 9 start = .ok original :=
    (Head.stable (t := old) (u := old) (n := 3)
      (by rw [Head.validate_iff]; exact Mettapedia.Machines.ReadOnlyQuery.run_agrees _ _)
      (by rw [start,before]; nofun) (by decide : 3 ≤ 9)).trans before
  have eq := Head.retime (q := start) (t := old) (n := 9) (U := 0) (s := .safe)
    observed (by rw [settled]; nofun) m
  rw [settled] at eq
  exact eq

theorem absence_changes :
    let missing := Head.checkpoint Theory.empty 0 .safe 3 start
    Head.answer Theory.empty 0 .safe 3 start = .no ∧
    (Head.repair old 0 .safe 3 missing).2 = 0 ∧
    Head.result 3 (Head.repair old 0 .safe 3 missing).1 = .ok original := by
  dsimp only
  refine ⟨rfl, by decide +kernel, ?_⟩
  rw [Head.repaired_answer]
  exact before

/-- The same edit keeps a checked signature fact while invalidating a
reduction entry and the complete operational run. -/
theorem observers_separate :
    Store.Fact edit query ∧ reductionEntry.usable edit [] = false ∧
    Head.validate edit 0 .safe (capture 3) = false ∧
    (Head.repair edit 0 .safe 9 saved).2 = 1 :=
  ⟨replay_after_edit,exact_reuse.2.2.2.1,validation.2.1,edit_cut.1⟩

end Mettapedia.Languages.Lean.Spec.Revision.RepairControls
