module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopeShift
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EarlierLarge
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Returning the family under its own binder

A reference to a parameter, a preceding field or a local variable inside
an index must survive insertion of the binder for the family itself.
This binder is visible at the head of the result, never as a new variable
of the Lean expressions in the constructor.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace FamilyIndices
open Elimination (inside under)
open AppliedFamily (field appAt)
open FieldIndices
open Mettapedia.Languages.Lean

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ Δ : List (Ty H V)}

open AppliedFamily (Spine)
open Determined (Telescope)

theorem result_spine (env : Scope B Γ) {is : List Spec.Expr}
    {js : List (T B (expr :: Γ) expr)}
    (render : List.Forall₂ (fun e t => (outside env).write e = some t) is js)
    {f : T B (expr :: Γ) expr} (spine : Spine f) :
    Spine (Returned.indices f js) := by
  induction render generalizing f with
  | nil => exact spine
  | cons h _ ih =>
    rw [outside_write] at h
    obtain ⟨index, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ih (.next index spine)

/-- The one telescope used to determine fields can also be used to
check K. Every result index (including terms with binders) is an
argument from outside the family exactly as required by AppliedIndex. -/
theorem spine_iff (env : Scope B Γ) {is : List Spec.Expr}
    {fs : List Spec.Field} {ts : Telescope B (expr :: Γ)}
    (render : Indexed is (outside env) fs ts) :
    Spine (ts.expression .zero) ↔ fs = [] := by
  cases render with
  | result indices => exact iff_of_true (result_spine env indices .root) rfl
  | add rest => exact iff_of_false (AppliedFamily.no_field _ _) (by nofun)

theorem no_capture (env : Scope B Γ) (i : Nat) :
    (outside env).write (.bvar i) ≠ some (.var .zero) ∧
    (outside env).push.write (.bvar 0) = some (.var .zero) := by
  refine ⟨fun h => ?_, rfl⟩
  rw [outside_write] at h
  obtain ⟨x, _, impossible⟩ := Option.map_eq_some_iff.mp h
  have fresh : Spine (appAt noSorts (.var .zero) (under x)) := .next x .root
  rw [impossible] at fresh
  exact AppliedFamily.self_index fresh

variable [DecidableEq V] {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}

theorem applied_iff (clean : ∀ a, A a → AppliedFamily.Clear a)
    (quiet : ∀ a ∈ hs, AppliedFamily.Clear a)
    (env : Scope B Γ) {is : List Spec.Expr}
    {fs : List Spec.Field} {ts : Telescope B (expr :: Γ)}
    (render : Indexed is (outside env) fs ts) :
    From A ⟨Γ, hs, Elimination.appliedAt noSorts (ts.expression .zero)⟩ ↔ fs = [] :=
  (AppliedFamily.applied_iff clean quiet _).trans (spine_iff env render)

set_option smartUnfolding false

section Specification

open FieldLevels (origin ambient)
open LevelAgreement (context)

variable (X : Places V) (M : Places B.Names) (I : GuardedPremises.Interpretation B)
    (Ξ : List (Ty H V)) {U : Nat}
    {locals : Facts Judged B (context Ξ U)}
    (lines : ∀ j, A j → AppliedFamily.Clear j ∧ Elimination.Clear j ∧ LevelAgreement.separate j)
    (safe : ∀ j ∈ locals, AppliedFamily.Clear j ∧ Elimination.Clear j ∧ LevelAgreement.separate j)

include X M I lines safe

/-- This tests the same telescope as large elimination. The representation
of each constructor only matters when it belongs to this family. -/
theorem k_iff (d : InductDecl) (ty : InductiveType) (flags : Features)
    (sole : d.types = [ty]) (wf : d.resultLevel.WF U)
    (t : T B (context Ξ U) expr) (env : Scope B (context Ξ U))
    (write : Spec.Constructor → Telescope B (expr :: context Ξ U))
    (seen : ∀ c ∈ ty.ctors, Indexed c.ret (outside env) c.fields (write c))
    (tag : T B (context Ξ U) elimination) :
    DerivesWith (reconstructed logicText) B I (EqualityLaw ⊔ Lines A)
      ⟨context Ξ U,ambient X M Ξ locals,
        Elimination.ask (origin X M Ξ U d.resultLevel)
          (Elimination.closedBlock t (Elimination.shape (fun c => (write c).expression .zero)
            ty flags)) (withK tag)⟩ ↔ Block.kTarget d = true := by
  have clean := Elimination.Permissions.clean_environment X M Ξ (fun j h => (safe j h).2)
  rw [← from_iff I, Elimination.k_shape (fun j h => (lines j h).2.1) clean,
    Elimination.Permissions.at_zero X M I Ξ (fun j h => (lines j h).2) (fun j h => (safe j h).2) wf]
  simp only [Block.kTarget,sole,Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  cases hs : ty.ctors with
  | nil => simp
  | cons c cs =>
    cases cs with
    | cons => simp
    | nil =>
      have test := applied_iff (fun j h => (lines j h).1)
        (AppliedFamily.clean_environment X M Ξ safe) env (seen c (by simp [hs]))
      simp only [List.cons.injEq, and_true, List.isEmpty_iff]
      constructor
      · rintro ⟨_,rfl,h⟩
        exact test.mp h
      · exact fun h => ⟨_,rfl,test.mpr h⟩

end Specification

end FamilyIndices
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
