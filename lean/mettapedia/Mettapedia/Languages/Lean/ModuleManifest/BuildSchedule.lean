module

public import Init.Data.List.FinRange
import Init.Omega

/-!
# Earliest dependency schedules

A wave assigns each replayed reader a round. A reader follows every other
replayed reader on which it depends, including dependencies through retained
artifacts. A predecessor in the immediately preceding wave witnesses each
delay. The resulting schedule is pointwise earliest for the supplied graph.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ModuleManifest.BuildSchedule

universe u
variable {Target : Type u}

/-- Every input must finish in an earlier wave than its reader. -/
def Respects (depends : Target → Target → Prop) (wave : Target → Nat) : Prop :=
  ∀ reader input, depends reader input → wave input + 1 ≤ wave reader

/-- Every positive wave has an input whose completion forces that wave. -/
structure Valid (depends : Target → Target → Prop) (wave : Target → Nat) : Prop where
  respects : Respects depends wave
  predecessor : ∀ reader, wave reader ≠ 0 →
    ∃ input, depends reader input ∧ wave input + 1 = wave reader

theorem Valid.le_of_respects {depends : Target → Target → Prop} {wave alternative : Target → Nat}
    (valid : Valid depends wave) (ordered : Respects depends alternative) (reader : Target) :
    wave reader ≤ alternative reader := by
  suffices ∀ level reader, wave reader = level → wave reader ≤ alternative reader from
    this (wave reader) reader rfl
  intro level
  induction level using Nat.strongRecOn with
  | _ level ih =>
    intro reader atLevel
    by_cases zero : wave reader = 0
    · simp [zero]
    obtain ⟨input, edge, step⟩ := valid.predecessor reader zero
    have lower : wave input < level := by omega
    calc
      wave reader = wave input + 1 := step.symm
      _ ≤ alternative input + 1 := Nat.succ_le_succ (ih (wave input) lower input rfl)
      _ ≤ alternative reader := ordered reader input edge

theorem valid_iff_respects_and_least [DecidableEq Target]
    {depends : Target → Target → Prop} {wave : Target → Nat} :
    Valid depends wave ↔ Respects depends wave ∧
      ∀ alternative, Respects depends alternative → ∀ reader, wave reader ≤ alternative reader := by
  constructor
  · intro valid
    exact ⟨valid.respects, fun _ ordered reader => valid.le_of_respects ordered reader⟩
  · rintro ⟨ordered, least⟩
    refine ⟨ordered, ?_⟩
    intro reader nonzero
    apply Classical.byContradiction
    intro absent
    let earlier (target : Target) : Nat := if target = reader then wave reader - 1 else wave target
    have earlierOrdered : Respects depends earlier := by
      intro target input edge
      have step := ordered target input edge
      by_cases atReader : target = reader
      · subst target
        have distinct : input ≠ reader := by
          intro same
          subst input
          omega
        have gap : wave input + 1 ≠ wave reader :=
          fun equal => absent ⟨input, edge, equal⟩
        simp only [earlier, distinct, ite_false, ite_true]
        omega
      · by_cases atInput : input = reader
        · subst input
          simp only [earlier, atReader, ite_false, ite_true]
          omega
        · simpa only [earlier, atReader, atInput, ite_false] using step
    have noEarlier := least earlier earlierOrdered reader
    simp only [earlier, ite_true] at noEarlier
    omega

/-- Check the ordering and witness for one reader. -/
def checkNode {n : Nat} (inputs : Fin n → List (Fin n)) (wave : Fin n → Nat)
    (reader : Fin n) : Bool :=
  (inputs reader).all (fun input => decide (wave input + 1 ≤ wave reader)) &&
    (decide (wave reader = 0) || (inputs reader).any fun input => decide (wave input + 1 = wave reader))

/-- Check the ordering and the predecessor witness using each reader's input list. -/
def check {n : Nat} (inputs : Fin n → List (Fin n)) (wave : Fin n → Nat) : Bool :=
  (List.finRange n).all (checkNode inputs wave)

theorem check_iff_valid {n : Nat} {inputs : Fin n → List (Fin n)} {wave : Fin n → Nat} :
    check inputs wave = true ↔ Valid (fun reader input => input ∈ inputs reader) wave := by
  constructor
  · intro checked
    have atReader (reader : Fin n) : checkNode inputs wave reader = true :=
      List.all_eq_true.mp checked reader (List.mem_finRange reader)
    refine ⟨?_, ?_⟩
    · intro reader input edge
      have ordered := (Bool.and_eq_true_iff.mp (atReader reader)).1
      exact of_decide_eq_true (List.all_eq_true.mp ordered input edge)
    · intro reader nonzero
      rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (atReader reader)).2 with zero | earlier
      · exact (nonzero (of_decide_eq_true zero)).elim
      · obtain ⟨input, edge, step⟩ := List.any_eq_true.mp earlier
        exact ⟨input, edge, of_decide_eq_true step⟩
  · intro valid
    apply List.all_eq_true.mpr
    intro reader _
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr ?_, Bool.or_eq_true_iff.mpr ?_⟩
    · intro input edge
      exact decide_eq_true (valid.respects reader input edge)
    · by_cases zero : wave reader = 0
      · exact .inl (decide_eq_true zero)
      · obtain ⟨input, edge, step⟩ := valid.predecessor reader zero
        exact .inr (List.any_eq_true.mpr ⟨input, edge, decide_eq_true step⟩)

theorem check_le_of_respects {n : Nat} {inputs : Fin n → List (Fin n)} {wave alternative : Fin n → Nat}
    (checked : check inputs wave = true)
    (ordered : Respects (fun reader input => input ∈ inputs reader) alternative) (reader : Fin n) :
    wave reader ≤ alternative reader :=
  (check_iff_valid.mp checked).le_of_respects ordered reader

private def exampleInputs (reader : Fin 3) : List (Fin 3) :=
  if reader = 0 then [] else if reader = 1 then [0] else [0, 1]

example : check exampleInputs Fin.val = true := by decide

example : check exampleInputs (fun reader => if reader = 2 then 3 else reader.val) = false := by decide

end Mettapedia.Languages.Lean.ModuleManifest.BuildSchedule
