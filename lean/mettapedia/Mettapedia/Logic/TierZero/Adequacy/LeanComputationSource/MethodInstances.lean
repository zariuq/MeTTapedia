module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MethodSources
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Instances of the constructor table clauses

Opening a method passes both views of the constructor through the
fresh binder. A type request applies the accumulated recursor to
the specified member. An equation request instead selects a method.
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

namespace MethodInstances

open Elimination (under markedAt)
open AppliedFamily (appAt field)
open UnseenValues (head sortAt)
open InductiveAdmission (memberAt typeOfAt firstAt goal)
open ContainerInstance (substitute shift)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos first following ctor done stop marker)
open ConstructorFormation (repeatAt entryAt closeAt endAt repeats)
open RepeatedRows (row rowAt)
open CopiedConstructors (nameAt nextAt)
open RecursorFacts (fresh motive method)
open FieldIndices.Scope (lam)

open MethodSources
open Introductions (Predicate)
open RecursorFacts (newAt methodAt motiveAt)
open RecursiveOccurrences (lamAt)
open Returned (fieldAt)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

section

variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem nextFamily_use (θ : Given nextFamily σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 12)
    let k : T B Γ pos := kernel! θ (1 : Fin 12)
    let i : T B Γ pos := kernel! θ (2 : Fin 12)
    let r : T B Γ recTy := kernel! θ (3 : Fin 12)
    let p : T B (head :: Γ) expr := kernel! θ (4 : Fin 12)
    let s : T B (head :: Γ) expr := kernel! θ (5 : Fin 12)
    let b : T B (head :: Γ) seqTy := kernel! θ (6 : Fin 12)
    let d : T B Γ seqTy := kernel! θ (7 : Fin 12)
    let g : T B Γ goal := kernel! θ (8 : Fin 12)
    let l : T B Γ expr := kernel! θ (9 : Fin 12)
    let v : T B Γ expr := kernel! θ (10 : Fin 12)
    let y : T B Γ expr := kernel! θ (11 : Fin 12)
    Goes C D hs nextFamily σ θ ↔
      (D ⟨Γ,hs,ask h (following k) first r p s b d g l v y⟩ →
       D ⟨Γ,hs,ask h k i r p s (stop b) (stop d) g l v y⟩) := by
  intro h k i r p s b d g l v y
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (written h)
        (nextAt (image σ) (written k)) (firstAt (image σ)) (written r) (writtenAtVar p) (writtenAtVar s)
        (writtenAtVar b) (written d) (written g) (written l) (written v) (written y)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,writtenAtVar_eq,written_eq]; rfl)
  · exact .trans (b := askAt (image σ) (written h) (written k) (written i) (written r)
        (writtenAtVar p) (writtenAtVar s) (closeAt (image σ) (writtenAtVar b)) (closeAt (image σ) (written d))
        (written g) (written l) (written v) (written y))
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenAtVar_eq,written_eq]; rfl)

theorem record_use (θ : Given record σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 18)
    let k : T B Γ pos := kernel! θ (1 : Fin 18)
    let r : T B Γ recTy := kernel! θ (2 : Fin 18)
    let p : T B (head :: Γ) expr := kernel! θ (3 : Fin 18)
    let s : T B (head :: Γ) expr := kernel! θ (4 : Fin 18)
    let w : T B Γ eta := kernel! θ (5 : Fin 18)
    let n : T B Γ level := kernel! θ (6 : Fin 18)
    let f : T B (head :: Γ) expr := kernel! θ (7 : Fin 18)
    let witness : T B Γ expr := kernel! θ (8 : Fin 18)
    let q : T B Γ expr := kernel! θ (9 : Fin 18)
    let c : T B (head :: Γ) expr := kernel! θ (10 : Fin 18)
    let t : T B Γ expr := kernel! θ (11 : Fin 18)
    let b : T B (head :: Γ) seqTy := kernel! θ (12 : Fin 18)
    let d : T B Γ seqTy := kernel! θ (13 : Fin 18)
    let g : T B Γ goal := kernel! θ (14 : Fin 18)
    let l : T B Γ expr := kernel! θ (15 : Fin 18)
    let v : T B Γ expr := kernel! θ (16 : Fin 18)
    let y : T B Γ expr := kernel! θ (17 : Fin 18)
    Goes C D hs record σ θ ↔
      (D ⟨Γ,hs,DeclaredFeatures.ask w r⟩ ∧
       D ⟨Γ,hs,motive (memberAt noSorts h k) (sortAt noSorts n) f witness q⟩ ∧
       D ⟨Γ,hs,ask h k first r p s (ctor c (stop b)) (ctor t (stop d)) g l v y⟩ →
       D ⟨Γ,hs,ask h k first r p s (marker (shift head w) (ctor c (stop b)))
         (marker w (ctor t (stop d))) g l v y⟩) := by
  intro h k r p s w n f witness q c t b d g l v y
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,DeclaredFeatures.askAt (image σ) (written w) (written r)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,motiveAt (image σ)
        (memberAt (image σ) (written h) (written k)) (sortAt (image σ) (written n)) (writtenAtVar f)
        (written witness) (written q)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,writtenAtVar_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (written h) (written k)
        (firstAt (image σ)) (written r) (writtenAtVar p) (writtenAtVar s)
        (entryAt (image σ) (writtenAtVar c) (closeAt (image σ) (writtenAtVar b)))
        (entryAt (image σ) (written t) (closeAt (image σ) (written d))) (written g) (written l)
        (written v) (written y)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,writtenAtVar_eq,written_eq]; rfl)
  · exact .trans (b := askAt (image σ) (written h) (written k) (firstAt (image σ))
        (written r) (writtenAtVar p) (writtenAtVar s)
        (markedAt (image σ) (writtenBelow head w)
          (entryAt (image σ) (writtenAtVar c) (closeAt (image σ) (writtenAtVar b))))
        (markedAt (image σ) (written w)
          (entryAt (image σ) (written t) (closeAt (image σ) (written d))))
        (written g) (written l) (written v) (written y))
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenAtVar_eq,writtenBelow_eq,written_eq]; rfl)

theorem typeGoal_use (θ : Given typeGoal σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 12)
    let k : T B Γ pos := kernel! θ (1 : Fin 12)
    let i : T B Γ pos := kernel! θ (2 : Fin 12)
    let r : T B Γ recTy := kernel! θ (3 : Fin 12)
    let p : T B (head :: Γ) expr := kernel! θ (4 : Fin 12)
    let s : T B (head :: Γ) expr := kernel! θ (5 : Fin 12)
    let d : T B Γ head := kernel! θ (6 : Fin 12)
    let t : T B Γ expr := kernel! θ (7 : Fin 12)
    let f : T B (head :: Γ) expr := kernel! θ (8 : Fin 12)
    let w : T B Γ expr := kernel! θ (9 : Fin 12)
    let q : T B Γ expr := kernel! θ (10 : Fin 12)
    let y : T B Γ expr := kernel! θ (11 : Fin 12)
    Goes C D hs typeGoal σ θ ↔
      (D ⟨Γ,hs,motive d t f w q⟩ ∧
       D ⟨Γ,hs,MotiveTelescope.ask t w q (.var .zero) y⟩ →
       D ⟨Γ,hs,ask h k i r p s done done (typeOfAt noSorts d) (substitute s d) (substitute s d) y⟩) := by
  intro h k i r p s d t f w q y
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,motiveAt (image σ) (written d) (written t)
        (writtenAtVar f) (written w) (written q)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,writtenAtVar_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,MotiveTelescope.askAt (image σ) (written t)
        (written w) (written q) (.var .zero) (written y)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := askAt (image σ) (written h) (written k) (written i) (written r)
        (writtenAtVar p) (writtenAtVar s) (endAt (image σ)) (endAt (image σ))
        (typeOfAt (image σ) (written d)) (writtenAt (written d) s)
        (writtenAt (written d) s) (written y))
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenAtVar_eq,written_eq,writtenAt_eq]; rfl)

theorem ruleGoal_use (θ : Given ruleGoal σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 14)
    let k : T B Γ pos := kernel! θ (1 : Fin 14)
    let i : T B Γ pos := kernel! θ (2 : Fin 14)
    let r : T B Γ recTy := kernel! θ (3 : Fin 14)
    let p : T B (head :: Γ) expr := kernel! θ (4 : Fin 14)
    let s : T B (head :: Γ) expr := kernel! θ (5 : Fin 14)
    let c : T B Γ head := kernel! θ (6 : Fin 14)
    let f : T B (head :: Γ) expr := kernel! θ (7 : Fin 14)
    let w : T B Γ expr := kernel! θ (8 : Fin 14)
    let b : T B Γ expr := kernel! θ (9 : Fin 14)
    let z : T B Γ expr := kernel! θ (10 : Fin 14)
    let l : T B Γ expr := kernel! θ (11 : Fin 14)
    let v : T B Γ expr := kernel! θ (12 : Fin 14)
    let y : T B Γ expr := kernel! θ (13 : Fin 14)
    Goes C D hs ruleGoal σ θ ↔
      (D ⟨Γ,hs,method c f w b z⟩ ∧
       D ⟨Γ,hs,EquationInputs.ask s f w b z (.var .zero) l v y⟩ →
       D ⟨Γ,hs,ask h k i r p s done done (ruleOfAt noSorts c) l v y⟩) := by
  intro h k i r p s c f w b z l v y
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,methodAt (image σ) (written c)
        (writtenAtVar f) (written w) (written b) (written z)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,writtenAtVar_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,EquationInputs.askAt (image σ) (writtenAtVar s)
        (writtenAtVar f) (written w) (written b) (written z) (.var .zero) (written l)
        (written v) (written y)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,writtenAtVar_eq,written_eq])
  · exact .trans (b := askAt (image σ) (written h) (written k) (written i) (written r)
        (writtenAtVar p) (writtenAtVar s) (endAt (image σ)) (endAt (image σ))
        (ruleOfAt (image σ) (written c)) (written l) (written v) (written y))
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenAtVar_eq,written_eq]; rfl)

theorem repeatGroup_use (θ : Given repeatGroup σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 12)
    let k : T B Γ pos := kernel! θ (1 : Fin 12)
    let i : T B Γ pos := kernel! θ (2 : Fin 12)
    let r : T B Γ recTy := kernel! θ (3 : Fin 12)
    let p : T B (head :: Γ) expr := kernel! θ (4 : Fin 12)
    let s : T B (head :: Γ) expr := kernel! θ (5 : Fin 12)
    let b : T B (head :: Γ) seqTy := kernel! θ (6 : Fin 12)
    let d : T B Γ seqTy := kernel! θ (7 : Fin 12)
    let g : T B Γ goal := kernel! θ (8 : Fin 12)
    let l : T B Γ expr := kernel! θ (9 : Fin 12)
    let v : T B Γ expr := kernel! θ (10 : Fin 12)
    let y : T B Γ expr := kernel! θ (11 : Fin 12)
    Goes C D hs repeatGroup σ θ ↔
      (D ⟨Γ,hs,ask h k i r p s b d g l v y⟩ →
       D ⟨Γ,hs,ask h k i r p s (repeats b) (repeats d) g l v y⟩) := by
  intro h k i r p s b d g l v y
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (written h)
        (written k) (written i) (written r) (writtenAtVar p) (writtenAtVar s)
        (writtenAtVar b) (written d) (written g) (written l) (written v) (written y)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,writtenAtVar_eq,written_eq])
  · exact .trans (b := askAt (image σ) (written h) (written k) (written i) (written r)
        (writtenAtVar p) (writtenAtVar s) (repeatAt (image σ) (writtenAtVar b)) (repeatAt (image σ) (written d))
        (written g) (written l) (written v) (written y))
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenAtVar_eq,written_eq])

end


/-- The selected constructor determines the local hypothesis.
Its method lives precisely under this binder. -/
noncomputable def bindMethod (hs : Facts Judged B Γ) (c : T B Γ head) (f : T B (head :: Γ) expr)
    (w a : T B Γ expr) : Facts Judged B (expr :: Γ) :=
  method (under c) (reopenUnder expr f) (under w) (under a) (.var .zero) :: FamilyFormation.below expr hs

noncomputable def supplied (s : T B (head :: Γ) expr) : T B (head :: expr :: Γ) expr :=
  appAt noSorts (reopenUnder expr s) (.var (.succ .zero))

section

variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem ordinary_use (θ : Given ordinary σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 15)
    let k : T B Γ pos := kernel! θ (1 : Fin 15)
    let i : T B Γ pos := kernel! θ (2 : Fin 15)
    let r : T B Γ recTy := kernel! θ (3 : Fin 15)
    let p : T B (head :: Γ) expr := kernel! θ (4 : Fin 15)
    let s : T B (head :: Γ) expr := kernel! θ (5 : Fin 15)
    let f : T B (head :: Γ) expr := kernel! θ (6 : Fin 15)
    let w : T B Γ expr := kernel! θ (7 : Fin 15)
    let n : T B Γ expr := kernel! θ (8 : Fin 15)
    let b : T B (head :: Γ) seqTy := kernel! θ (9 : Fin 15)
    let d : T B Γ seqTy := kernel! θ (10 : Fin 15)
    let g : T B Γ goal := kernel! θ (11 : Fin 15)
    let l : T B (expr :: Γ) expr := kernel! θ (12 : Fin 15)
    let v : T B (expr :: Γ) expr := kernel! θ (13 : Fin 15)
    let y : T B (expr :: Γ) expr := kernel! θ (14 : Fin 15)
    Goes C D hs ordinary σ θ ↔
      (D ⟨Γ,hs,fresh (memberAt noSorts h k)⟩ ∧
       D ⟨Γ,hs,MinorInputs.ask r (memberAt noSorts h k) f w (substitute p (nameAt noSorts h k i)) (.var .zero) n⟩ ∧
       D ⟨expr :: Γ,
         bindMethod hs (nameAt noSorts h k i) f w (substitute p (nameAt noSorts h k i)),
         ask (under h) (under k) (following (under i)) (under r) (reopenUnder expr p)
           (supplied s) (reopenUnder expr b) (under d) (under g) l v y⟩ →
       D ⟨Γ,hs,ask h k i r p s (ctor f b) (ctor w d) g (lam n l) (lam n v) (field n y)⟩) := by
  intro h k i r p s f w n b d g l v y
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,newAt (image σ) (memberAt (image σ) (written h) (written k))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,MinorInputs.askAt (image σ) (written r)
        (memberAt (image σ) (written h) (written k)) (writtenAtVar f) (written w)
        (writtenAt (nameAt (image σ) (written h) (written k) (written i)) p) (.var .zero) (written n)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,writtenAtVar_eq,written_eq,writtenAt_eq])
  · refine .trans (b := ⟨expr :: Γ,
        methodAt (image σ)
          (nameAt (image σ) (writtenBelow expr h) (writtenBelow expr k) (writtenBelow expr i))
          (writtenUnderVar expr f) (writtenBelow expr w)
          (writtenUnderAt (k := expr)
            (nameAt (image σ) (writtenBelow expr h) (writtenBelow expr k) (writtenBelow expr i)) p) (.var .zero) :: FamilyFormation.below expr hs,
        askAt (image σ) (writtenBelow expr h) (writtenBelow expr k)
          (nextAt (image σ) (writtenBelow expr i)) (writtenBelow expr r) (writtenUnderVar expr p)
          (appAt (image σ) (writtenUnderVar expr s) (.var (.succ .zero)))
          (writtenUnderVar expr b) (writtenBelow expr d) (writtenBelow expr g)
          (writtenAtVar l) (writtenAtVar v) (writtenAtVar y)⟩) (by kernel_rfl) ?_
    simp only [sorts_none (image σ),writtenBelow_eq,writtenUnderVar_eq,writtenAtVar_eq]
    have name : nameAt noSorts (shift expr h) (shift expr k) (shift expr i) =
        shift expr (nameAt noSorts h k i) := rfl
    rw [name,writtenUnderAt_weaken]
    rfl
  · exact .trans (b := askAt (image σ) (written h) (written k) (written i) (written r)
        (writtenAtVar p) (writtenAtVar s) (entryAt (image σ) (writtenAtVar f) (writtenAtVar b))
        (entryAt (image σ) (written w) (written d)) (written g)
        (lamAt (image σ) (written n) (writtenAtVar l)) (lamAt (image σ) (written n) (writtenAtVar v))
        (fieldAt (image σ) (written n) (writtenAtVar y)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenAtVar_eq,written_eq]; rfl)

theorem restored_use (θ : Given restored σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 17)
    let k : T B Γ pos := kernel! θ (1 : Fin 17)
    let i : T B Γ pos := kernel! θ (2 : Fin 17)
    let r : T B Γ recTy := kernel! θ (3 : Fin 17)
    let p : T B (head :: Γ) expr := kernel! θ (4 : Fin 17)
    let s : T B (head :: Γ) expr := kernel! θ (5 : Fin 17)
    let a : T B (head :: Γ) expr := kernel! θ (6 : Fin 17)
    let c : T B Γ expr := kernel! θ (7 : Fin 17)
    let f : T B (head :: Γ) expr := kernel! θ (8 : Fin 17)
    let w : T B Γ expr := kernel! θ (9 : Fin 17)
    let n : T B Γ expr := kernel! θ (10 : Fin 17)
    let b : T B (head :: Γ) seqTy := kernel! θ (11 : Fin 17)
    let d : T B Γ seqTy := kernel! θ (12 : Fin 17)
    let g : T B Γ goal := kernel! θ (13 : Fin 17)
    let l : T B (expr :: Γ) expr := kernel! θ (14 : Fin 17)
    let v : T B (expr :: Γ) expr := kernel! θ (15 : Fin 17)
    let y : T B (expr :: Γ) expr := kernel! θ (16 : Fin 17)
    Goes C D hs restored σ θ ↔
      (D ⟨Γ,hs,MinorInputs.ask r (memberAt noSorts h k) f w c (.var .zero) n⟩ ∧
       D ⟨expr :: Γ,
         bindMethod hs (nameAt noSorts h k i) f w c,
         ask (under h) (under k) (following (under i)) (under r) (reopenUnder expr p)
           (supplied s) (reopenUnder expr b) (under d) (under g) l v y⟩ →
       D ⟨Γ,hs,ask h k i r p s (row a f b) (row c w d) g (lam n l) (lam n v) (field n y)⟩) := by
  intro h k i r p s a c f w n b d g l v y
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,MinorInputs.askAt (image σ) (written r)
        (memberAt (image σ) (written h) (written k)) (writtenAtVar f) (written w)
        (written c) (.var .zero) (written n)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,writtenAtVar_eq,written_eq])
  · refine .trans (b := ⟨expr :: Γ,
        methodAt (image σ)
          (nameAt (image σ) (writtenBelow expr h) (writtenBelow expr k) (writtenBelow expr i))
          (writtenUnderVar expr f) (writtenBelow expr w)
          (writtenBelow expr c) (.var .zero) :: FamilyFormation.below expr hs,
        askAt (image σ) (writtenBelow expr h) (writtenBelow expr k)
          (nextAt (image σ) (writtenBelow expr i)) (writtenBelow expr r) (writtenUnderVar expr p)
          (appAt (image σ) (writtenUnderVar expr s) (.var (.succ .zero)))
          (writtenUnderVar expr b) (writtenBelow expr d) (writtenBelow expr g)
          (writtenAtVar l) (writtenAtVar v) (writtenAtVar y)⟩) (by kernel_rfl) ?_
    simp only [sorts_none (image σ),writtenBelow_eq,writtenUnderVar_eq,writtenAtVar_eq]
    rfl
  · exact .trans (b := askAt (image σ) (written h) (written k) (written i) (written r)
        (writtenAtVar p) (writtenAtVar s) (rowAt (image σ) (writtenAtVar a) (writtenAtVar f) (writtenAtVar b))
        (rowAt (image σ) (written c) (written w) (written d)) (written g)
        (lamAt (image σ) (written n) (writtenAtVar l)) (lamAt (image σ) (written n) (writtenAtVar v))
        (fieldAt (image σ) (written n) (writtenAtVar y)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenAtVar_eq,written_eq]; rfl)

end

end MethodInstances
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
