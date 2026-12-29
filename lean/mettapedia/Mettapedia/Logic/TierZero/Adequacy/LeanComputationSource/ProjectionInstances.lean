module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionInputs
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Introductions
import all Init.Data.Repr
import all Lean.Level

/-!
# Supplying the field selectors

The caller may be open. The field type is applied to an earlier
projection by substitution. An independent tail is weakened under
the binder instead.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace ProjectionInstances

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts unit empty)
open ProjectionInputs
open AppliedFamily (field)
open ContainerInstance (substitute)
open ConstructorLookup (eta)
open Articles (name)
open Introductions (Predicate)
open scoped UnseenValues

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}
  (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem here_use (θ : Given ProjectionInputs.here σ B Γ) :
    let c : T B Γ name := kernel! θ (0 : Fin 6)
    let k : T B Γ pos := kernel! θ (1 : Fin 6)
    let e : T B Γ expr := kernel! θ (2 : Fin 6)
    let n : T B Γ pos := kernel! θ (3 : Fin 6)
    let a : T B Γ expr := kernel! θ (4 : Fin 6)
    let t : T B (expr :: Γ) expr := kernel! θ (5 : Fin 6)
    Goes C D hs ProjectionInputs.here σ θ ↔
      D ⟨Γ, hs, ordinary c k e n n (field a t) a⟩ := by
  intro c k e n a t
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := ordinaryAt (image σ) (written c) (written k) (written e) (written n) (written n)
        (Returned.fieldAt (image σ) (written a) (writtenAtVar t)) (written a))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAtVar_eq]; rfl)

theorem later_use (θ : Given later σ B Γ) :
    let c : T B Γ name := kernel! θ (0 : Fin 8)
    let k : T B Γ pos := kernel! θ (1 : Fin 8)
    let e : T B Γ expr := kernel! θ (2 : Fin 8)
    let n : T B Γ pos := kernel! θ (3 : Fin 8)
    let i : T B Γ pos := kernel! θ (4 : Fin 8)
    let a : T B Γ expr := kernel! θ (5 : Fin 8)
    let t : T B (expr :: Γ) expr := kernel! θ (6 : Fin 8)
    let u : T B Γ expr := kernel! θ (7 : Fin 8)
    Goes C D hs later σ θ ↔
      (D ⟨Γ, hs, ordinary c k e n (following i) (substitute t (project c k i e)) u⟩ →
       D ⟨Γ, hs, ordinary c k e n i (field a t) u⟩) := by
  intro c k e n i a t u
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      ordinaryAt (image σ) (written c) (written k) (written e) (written n)
        (CopiedConstructors.nextAt (image σ) (written i))
        (writtenAt (projectAt (image σ) (written c) (written k) (written i) (written e)) t)
        (written u)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAt_eq, writtenHyps_eq]; rfl)
  · exact .trans (b := ordinaryAt (image σ) (written c) (written k) (written e) (written n) (written i)
        (Returned.fieldAt (image σ) (written a) (writtenAtVar t)) (written u))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAtVar_eq]; rfl)

theorem proofHere_use (θ : Given proofHere σ B Γ) :
    let c : T B Γ name := kernel! θ (0 : Fin 8)
    let k : T B Γ pos := kernel! θ (1 : Fin 8)
    let e : T B Γ expr := kernel! θ (2 : Fin 8)
    let n : T B Γ pos := kernel! θ (3 : Fin 8)
    let a : T B Γ expr := kernel! θ (4 : Fin 8)
    let t : T B (expr :: Γ) expr := kernel! θ (5 : Fin 8)
    let l : T B Γ level := kernel! θ (6 : Fin 8)
    let m : T B Γ level := kernel! θ (7 : Fin 8)
    Goes C D hs proofHere σ θ ↔
      (D ⟨Γ, hs, domain a m⟩ ∧
       D ⟨Γ, hs, guard m l⟩ →
       D ⟨Γ, hs, guarded c k e n n (field a t) l a⟩) := by
  intro c k e n a t l m
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      UnseenValues.convertAt (image σ) (written a) (written a)
      (UnseenValues.sortAt (image σ) (written m))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq])
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      UnseenValues.sameLevelAt (image σ) (ProjectionInputs.productAt (image σ) (written m) (written l))
      (FieldLevels.supAt (image σ) (written m) (written l))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq])
  · exact .trans (b := guardedAt (image σ) (written c) (written k) (written e) (written n) (written n)
        (Returned.fieldAt (image σ) (written a) (writtenAtVar t)) (written l) (written a))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAtVar_eq]; rfl)

theorem skip_use (θ : Given skip σ B Γ) :
    let c : T B Γ name := kernel! θ (0 : Fin 9)
    let k : T B Γ pos := kernel! θ (1 : Fin 9)
    let e : T B Γ expr := kernel! θ (2 : Fin 9)
    let n : T B Γ pos := kernel! θ (3 : Fin 9)
    let i : T B Γ pos := kernel! θ (4 : Fin 9)
    let a : T B Γ expr := kernel! θ (5 : Fin 9)
    let t : T B Γ expr := kernel! θ (6 : Fin 9)
    let u : T B Γ expr := kernel! θ (7 : Fin 9)
    let l : T B Γ level := kernel! θ (8 : Fin 9)
    Goes C D hs skip σ θ ↔
      (D ⟨Γ, hs, guarded c k e n (following i) t l u⟩ →
       D ⟨Γ, hs, guarded c k e n i (field a (under t)) l u⟩) := by
  intro c k e n i a t u l
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      guardedAt (image σ) (written c) (written k) (written e) (written n)
        (CopiedConstructors.nextAt (image σ) (written i)) (written t) (written l)
        (written u)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq]; rfl)
  · exact .trans (b := guardedAt (image σ) (written c) (written k) (written e) (written n) (written i)
        (Returned.fieldAt (image σ) (written a) (writtenBelow expr t)) (written l)
        (written u))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenBelow_eq]; rfl)

theorem through_use (θ : Given through σ B Γ) :
    let c : T B Γ name := kernel! θ (0 : Fin 10)
    let k : T B Γ pos := kernel! θ (1 : Fin 10)
    let e : T B Γ expr := kernel! θ (2 : Fin 10)
    let n : T B Γ pos := kernel! θ (3 : Fin 10)
    let i : T B Γ pos := kernel! θ (4 : Fin 10)
    let a : T B Γ expr := kernel! θ (5 : Fin 10)
    let t : T B (expr :: Γ) expr := kernel! θ (6 : Fin 10)
    let u : T B Γ expr := kernel! θ (7 : Fin 10)
    let l : T B Γ level := kernel! θ (8 : Fin 10)
    let m : T B Γ level := kernel! θ (9 : Fin 10)
    Goes C D hs through σ θ ↔
      (D ⟨Γ, hs, domain a m⟩ ∧
       D ⟨Γ, hs, guard m l⟩ ∧
       D ⟨Γ, hs, guarded c k e n (following i) (substitute t (project c k i e)) l u⟩ →
       D ⟨Γ, hs, guarded c k e n i (field a t) l u⟩) := by
  intro c k e n i a t u l m
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      UnseenValues.convertAt (image σ) (written a) (written a)
      (UnseenValues.sortAt (image σ) (written m))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq])
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      UnseenValues.sameLevelAt (image σ) (ProjectionInputs.productAt (image σ) (written m) (written l))
      (FieldLevels.supAt (image σ) (written m) (written l))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq])
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      guardedAt (image σ) (written c) (written k) (written e) (written n)
        (CopiedConstructors.nextAt (image σ) (written i))
        (writtenAt (projectAt (image σ) (written c) (written k) (written i) (written e)) t)
        (written l) (written u)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAt_eq, writtenHyps_eq]; rfl)
  · exact .trans (b := guardedAt (image σ) (written c) (written k) (written e) (written n) (written i)
        (Returned.fieldAt (image σ) (written a) (writtenAtVar t)) (written l) (written u))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenAtVar_eq]; rfl)

theorem recordField_use (θ : Given recordField σ B Γ) :
    let s : T B Γ expr := kernel! θ (0 : Fin 9)
    let c : T B Γ name := kernel! θ (1 : Fin 9)
    let k : T B Γ pos := kernel! θ (2 : Fin 9)
    let e : T B Γ expr := kernel! θ (3 : Fin 9)
    let n : T B Γ pos := kernel! θ (4 : Fin 9)
    let w : T B Γ eta := kernel! θ (5 : Fin 9)
    let b : T B Γ expr := kernel! θ (6 : Fin 9)
    let t : T B Γ expr := kernel! θ (7 : Fin 9)
    let a : T B Γ expr := kernel! θ (8 : Fin 9)
    Goes C D hs recordField σ θ ↔
      (D ⟨Γ, hs, record s c k w b t⟩ ∧
       D ⟨Γ, hs, ordinary c k e n first t a⟩ →
       D ⟨Γ, hs, selection s c k e n b a⟩) := by
  intro s c k e n w b t a
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      structureAt (image σ) (written s) (written c) (written k) (written w) (written b)
        (written t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq])
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      ordinaryAt (image σ) (written c) (written k) (written e) (written n)
        (InductiveAdmission.firstAt (image σ)) (written t) (written a)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq]; rfl)
  · exact .trans (b := selectionAt (image σ) (written s) (written c) (written k) (written e) (written n)
        (written b) (written a))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq])

theorem earlierField_use (θ : Given earlierField σ B Γ) :
    let s : T B Γ expr := kernel! θ (0 : Fin 9)
    let c : T B Γ name := kernel! θ (1 : Fin 9)
    let k : T B Γ pos := kernel! θ (2 : Fin 9)
    let e : T B Γ expr := kernel! θ (3 : Fin 9)
    let n : T B Γ pos := kernel! θ (4 : Fin 9)
    let b : T B Γ expr := kernel! θ (5 : Fin 9)
    let t : T B Γ expr := kernel! θ (6 : Fin 9)
    let l : T B Γ level := kernel! θ (7 : Fin 9)
    let a : T B Γ expr := kernel! θ (8 : Fin 9)
    Goes C D hs earlierField σ θ ↔
      (D ⟨Γ, hs, earlier s c k b t l⟩ ∧
       D ⟨Γ, hs, guarded c k e n first t l a⟩ →
       D ⟨Γ, hs, selection s c k e n b a⟩) := by
  intro s c k e n b t l a
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      earlierAt (image σ) (written s) (written c) (written k) (written b) (written t) (written l)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq])
  · exact .trans (b := ⟨Γ, writtenHyps hs,
      guardedAt (image σ) (written c) (written k) (written e) (written n)
        (InductiveAdmission.firstAt (image σ)) (written t) (written l) (written a)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq, writtenHyps_eq]; rfl)
  · exact .trans (b := selectionAt (image σ) (written s) (written c) (written k) (written e) (written n)
        (written b) (written a))
      (by kernel_rfl) (by simp only [sorts_none (image σ), written_eq])

end ProjectionInstances
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
