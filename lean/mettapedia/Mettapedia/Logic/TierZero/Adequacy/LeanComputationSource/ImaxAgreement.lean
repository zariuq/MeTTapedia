module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LevelAgreement
public import Mettapedia.Languages.Lean.Spec.LevelImax

/-!
# An exact, scoped test for replacing a guarded universe maximum

A bad parameter prevents the question from being read. Otherwise the
test yields either a derivation on the authored Lean page, or a specific
universe assignment ruling out that derivation. No search limit enters
the decision.
-/

@[expose] public section

set_option autoImplicit false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LevelAgreement

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Facts)
open CodedDerivations FamilyFormation
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec
open LogicRange

inductive Comparison where
  | outside
  | equal
  | different (p : LevelImax.Point)
  deriving DecidableEq

def compareImax (U : Nat) (a b : VLevel) : Comparison :=
  if a.WF U ∧ b.WF U then
    match LevelImax.separate a b with
    | none => .equal
    | some p => .different p
  else .outside

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    (X : Places V) (M : Places B.Names) [DecidableEq V]
    (C : GuardedPremises.Interpretation B)
    {A : ClosedJudgment Judged B → Prop} (lines : ∀ j, A j → separate j)
    (Δ : List (Ty H V)) {U : Nat} {hs : Facts Judged B (context Δ U)}
    (localFacts : ∀ j ∈ hs, separate j)

include lines localFacts

theorem imax_iff (a b : VLevel) :
    compareImax U a b = .equal ↔
      ∃ j, readEquation X M Δ U (.imax a b) (.max a b) = some j ∧
        DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
          ⟨context Δ U, hypotheses X M Δ U ++ hs, j⟩ := by
  rw [read_and_derive_iff X M C lines Δ localFacts, LevelInferences.equal_iff]
  change _ ↔ (a.WF U ∧ b.WF U) ∧ (a.WF U ∧ b.WF U) ∧ VLevel.imax a b ≈ .max a b
  rw [← LevelImax.none_iff, compareImax]
  by_cases valid : a.WF U ∧ b.WF U
  · cases LevelImax.separate a b <;> simp [valid]
  · simp [valid]

theorem imax_refused {a b : VLevel} {p : LevelImax.Point}
    (no : compareImax U a b = .different p) :
    p.assignment.length ≤ U ∧
    (VLevel.imax a b).eval p.assignment ≠ (VLevel.max a b).eval p.assignment ∧
    ∃ j, readEquation X M Δ U (.imax a b) (.max a b) = some j ∧
      ¬ DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)
          ⟨context Δ U, hypotheses X M Δ U ++ hs, j⟩ := by
  unfold compareImax at no
  split at no
  · rename_i valid
    cases found : LevelImax.separate a b with
    | none => simp [found] at no
    | some q =>
      simp only [found, Comparison.different.injEq] at no
      subst q
      refine ⟨LevelImax.in_scope valid.1 found, LevelImax.distinct found,
        goal X M Δ U (.imax a b) (.max a b), ?_, ?_⟩
      · have ok : (VLevel.imax a b).WF U ∧ (VLevel.max a b).WF U := ⟨valid, valid⟩
        rw [readEquation, ite_eq_left ok]
      · intro contrary
        have eq := (derives_iff X M C lines Δ localFacts
          (l := .imax a b) (m := .max a b) valid valid).mp contrary
        exact LevelImax.distinct found (VLevel.equiv_def.mp eq p.assignment)
  · contradiction

omit [DecidableEq V] lines localFacts in
theorem imax_outside (U : Nat) (a b : VLevel) :
    compareImax U a b = .outside ↔
      readEquation X M Δ U (.imax a b) (.max a b) = none := by
  rw [compareImax, readEquation]
  by_cases valid : a.WF U ∧ b.WF U
  · have ok : (VLevel.imax a b).WF U ∧ (VLevel.max a b).WF U := ⟨valid, valid⟩
    rw [ite_eq_left valid, ite_eq_left ok]
    cases LevelImax.separate a b <;> simp
  · have bad : ¬ ((VLevel.imax a b).WF U ∧ (VLevel.max a b).WF U) := fun h => valid h.1
    rw [ite_eq_right valid, ite_eq_right bad]
    exact iff_of_true rfl rfl

set_option smartUnfolding true in
omit [DecidableEq V] lines localFacts in
theorem imax_controls :
    compareImax 2 (.param 0) (.succ (.param 1)) = .equal ∧
    compareImax 2 (.param 0) (.param 1) = .different (.single 0) ∧
    compareImax 1 (.param 0) (.succ (.param 1)) = .outside := by
  simp [compareImax, VLevel.WF, LevelImax.separate, LevelImax.forceZero, LevelImax.positive]

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LevelAgreement
