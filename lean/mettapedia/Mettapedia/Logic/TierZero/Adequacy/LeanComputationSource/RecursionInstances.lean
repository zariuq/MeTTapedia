module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursionInputs
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening the parameters and motives of a recursor

The symbolic family lives under an extra head binder. Closing its
former before opening the motive must not capture the new variable.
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

namespace RecursionInstances

open Elimination (under block paramAt formerAt whereAt)
open BlockFormation (nestedAt)
open AppliedFamily (appAt field)
open UnseenValues (head sortAt)
open InductiveAdmission (abstractHead memberAt firstAt goal recursionAt)
open ContainerInstance (beneath)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos first following)
open RecursorFacts (fresh motive)
open FieldIndices.Scope (lam)


open RecursionInputs
open CopiedConstructors (nextAt)
open Introductions (Predicate)
open RecursorFacts (newAt motiveAt)
open RecursiveOccurrences (lamAt)
open Returned (fieldAt)
open ContainerInstance (shift substitute)
open MethodInstances (supplied)
open ParametricSource (ParameterTerms)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}

noncomputable section

/-- Leave the family head open and apply the parameters to the
member of ordinal k. -/
def symbolic (p : T B (head :: Γ) expr) (k : T B Γ pos) : T B (head :: Γ) expr :=
  writtenUnderAt (k := head) (memberAt noSorts (.var .zero) (shift head k)) p

def real (h : T B Γ head) (k : T B Γ pos) (p : T B (head :: Γ) expr) :=
  substitute p (memberAt noSorts h k)

def withMotive (hs : Facts Judged B Γ) (h : T B Γ head) (k : T B Γ pos)
    (p : T B (head :: Γ) expr) (t w : T B Γ expr) : Facts Judged B (expr :: Γ) :=
  motive (under (memberAt noSorts h k)) (under t) (reopenUnder expr (symbolic p k))
    (under w) (.var .zero) :: FamilyFormation.below expr hs

def withFamily (hs : Facts Judged B Γ) (h : T B Γ head) (k : T B Γ pos)
    (p : T B (head :: Γ) expr) (t : T B Γ expr) : Facts Judged B (expr :: Γ) :=
  fresh (under (memberAt noSorts h k)) :: withMotive hs h k p t (real h k p)

def supply (b : T B (head :: expr :: Γ) block) (p : T B (head :: Γ) expr) (k : T B Γ pos) :=
  reopenUnder expr (substitute (swapFirst b) (symbolic p k))

end

theorem symbolic_under (p : T B (head :: Γ) expr) (k : T B Γ pos) :
    underPair (memberAt noSorts (.var .zero) (skipPair head expr k)) p =
      reopenUnder expr (symbolic p k) := by
  rw [symbolic,← nested_argument]
  change underPair _ p = underPair (memberAt noSorts (.var .zero)
    (reopenUnder expr (shift head k))) p
  have move : reopenUnder expr (shift head k) = skipPair head expr k := by
    rw [skipPair_eq]
    simp only [reopenUnder,shift,weaken,rename_comp]
    rfl
  rw [move]

theorem supply_under (b : T B (head :: expr :: Γ) block)
    (p : T B (head :: Γ) expr) (k : T B Γ pos) :
    beneathPair (.var .zero) (underPair (memberAt noSorts (.var .zero) (skipPair head expr k)) p) b =
      supply b p k := by
  rw [symbolic_under,nested_second]
  rfl

theorem real_under (h : T B Γ head) (k : T B Γ pos) (p : T B (head :: Γ) expr) :
    writtenUnderAt (k := expr) (memberAt noSorts (writtenBelow expr h) (writtenBelow expr k)) p =
      under (real h k p) := by
  rw [writtenBelow_eq,writtenBelow_eq]
  exact writtenUnderAt_weaken expr (memberAt noSorts h k) p

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

section

variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem parameter_use (θ : Given parameter σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 12)
    let m : T B Γ level := kernel! θ (1 : Fin 12)
    let r : T B Γ recTy := kernel! θ (2 : Fin 12)
    let p : T B (head :: Γ) expr := kernel! θ (3 : Fin 12)
    let s : T B (head :: Γ) expr := kernel! θ (4 : Fin 12)
    let a : T B Γ expr := kernel! θ (5 : Fin 12)
    let b : T B (head :: expr :: Γ) block := kernel! θ (6 : Fin 12)
    let d : T B (expr :: Γ) block := kernel! θ (7 : Fin 12)
    let g : T B Γ goal := kernel! θ (8 : Fin 12)
    let l : T B (expr :: Γ) expr := kernel! θ (9 : Fin 12)
    let v : T B (expr :: Γ) expr := kernel! θ (10 : Fin 12)
    let y : T B (expr :: Γ) expr := kernel! θ (11 : Fin 12)
    Goes C D hs parameter σ θ ↔
      (D ⟨expr :: Γ,FamilyFormation.below expr hs,ask (under h) (under m) first (under r) (supplied p) (supplied s) b d
         (under g) l v y⟩ →
       D ⟨Γ,hs,ask h m first r p s (paramAt noSorts (shift head a) (swapFirst b)) (paramAt noSorts a d)
         g (lam a l) (lam a v) (field a y)⟩) := by
  intro h m r p s a b d g l v y
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Γ,FamilyFormation.below expr hs,
        askAt (image σ) (writtenBelow expr h) (writtenBelow expr m) (firstAt (image σ)) (writtenBelow expr r)
          (appAt (image σ) (writtenUnderVar expr p) (.var (.succ .zero)))
          (appAt (image σ) (writtenUnderVar expr s) (.var (.succ .zero)))
          (beneathPair (.var .zero) (.var (.succ .zero)) b) (writtenAtVar d)
          (writtenBelow expr g) (writtenAtVar l) (writtenAtVar v) (writtenAtVar y)⟩)
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),writtenBelow_eq,writtenUnderVar_eq,writtenAtVar_eq]
        erw [beneathPair_keep b]
        rfl)
  · exact .trans (b := askAt (image σ) (written h) (written m) (firstAt (image σ)) (written r)
        (writtenAtVar p) (writtenAtVar s)
        (paramAt (image σ) (writtenBelow head a) (beneathPair (.var (.succ .zero)) (.var .zero) b))
        (paramAt (image σ) (written a) (writtenAtVar d)) (written g)
        (lamAt (image σ) (written a) (writtenAtVar l)) (lamAt (image σ) (written a) (writtenAtVar v))
        (fieldAt (image σ) (written a) (writtenAtVar y)))
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq,written_eq]
        erw [beneathPair_swap b]
        rfl)

theorem methods_use (θ : Given methods σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 12)
    let m : T B Γ level := kernel! θ (1 : Fin 12)
    let k : T B Γ pos := kernel! θ (2 : Fin 12)
    let r : T B Γ recTy := kernel! θ (3 : Fin 12)
    let p : T B (head :: Γ) expr := kernel! θ (4 : Fin 12)
    let s : T B (head :: Γ) expr := kernel! θ (5 : Fin 12)
    let b : T B (head :: Γ) seqTy := kernel! θ (6 : Fin 12)
    let d : T B Γ seqTy := kernel! θ (7 : Fin 12)
    let g : T B Γ goal := kernel! θ (8 : Fin 12)
    let l : T B Γ expr := kernel! θ (9 : Fin 12)
    let v : T B Γ expr := kernel! θ (10 : Fin 12)
    let y : T B Γ expr := kernel! θ (11 : Fin 12)
    Goes C D hs methods σ θ ↔
      (D ⟨Γ,hs,MethodSources.ask h first first r p s b d g l v y⟩ →
       D ⟨Γ,hs,ask h m k r p s (whereAt noSorts b) (whereAt noSorts d) g l v y⟩) := by
  intro h m k r p s b d g l v y
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,MethodSources.askAt (image σ) (written h)
        (firstAt (image σ)) (firstAt (image σ)) (written r) (writtenAtVar p) (writtenAtVar s)
        (writtenAtVar b) (written d) (written g) (written l) (written v) (written y)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,writtenAtVar_eq,written_eq]; rfl)
  · exact .trans (b := askAt (image σ) (written h) (written m) (written k) (written r)
        (writtenAtVar p) (writtenAtVar s) (whereAt (image σ) (writtenAtVar b)) (whereAt (image σ) (written d))
        (written g) (written l) (written v) (written y))
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenAtVar_eq,written_eq])

theorem member_use (θ : Given member σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 14)
    let m : T B Γ level := kernel! θ (1 : Fin 14)
    let k : T B Γ pos := kernel! θ (2 : Fin 14)
    let r : T B Γ recTy := kernel! θ (3 : Fin 14)
    let p : T B (head :: Γ) expr := kernel! θ (4 : Fin 14)
    let s : T B (head :: Γ) expr := kernel! θ (5 : Fin 14)
    let t : T B Γ expr := kernel! θ (6 : Fin 14)
    let a : T B Γ expr := kernel! θ (7 : Fin 14)
    let b : T B (head :: expr :: Γ) block := kernel! θ (8 : Fin 14)
    let d : T B (expr :: Γ) block := kernel! θ (9 : Fin 14)
    let g : T B Γ goal := kernel! θ (10 : Fin 14)
    let l : T B (expr :: Γ) expr := kernel! θ (11 : Fin 14)
    let v : T B (expr :: Γ) expr := kernel! θ (12 : Fin 14)
    let y : T B (expr :: Γ) expr := kernel! θ (13 : Fin 14)
    Goes C D hs member σ θ ↔
      (D ⟨Γ,hs,MotiveTelescope.ask t (real h k p) (real h k p) (sortAt noSorts (under m)) a⟩ ∧
       D ⟨expr :: Γ,withFamily hs h k p t,
         ask (under h) (under m) (following (under k)) (under r) (reopenUnder expr p) (supplied s)
           (supply b p k) (under (substitute d (real h k p))) (under g) l v y⟩ →
       D ⟨Γ,hs,ask h m k r p s
         (formerAt noSorts (shift head t) (swapFirst b)) (formerAt noSorts t d)
         g (lam a l) (lam a v) (field a y)⟩) := by
  intro h m k r p s t a b d g l v y
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,
        MotiveTelescope.askAt (image σ) (written t)
          (writtenAt (memberAt (image σ) (written h) (written k)) p)
          (writtenAt (memberAt (image σ) (written h) (written k)) p)
          (sortAt (image σ) (writtenBelow expr m)) (written a)⟩)
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),writtenHyps_eq,writtenBelow_eq,written_eq,writtenAt_eq]
        rfl)
  · refine .trans (b := ⟨expr :: Γ,
        newAt (image σ) (memberAt (image σ) (writtenBelow expr h) (writtenBelow expr k)) ::
        motiveAt (image σ) (memberAt (image σ) (writtenBelow expr h) (writtenBelow expr k))
          (writtenBelow expr t)
          (underPair (memberAt (image σ) (.var .zero) (skipPair head expr k)) p)
          (writtenUnderAt (k := expr) (memberAt (image σ) (writtenBelow expr h) (writtenBelow expr k)) p)
          (.var .zero) :: FamilyFormation.below expr hs,
        askAt (image σ) (writtenBelow expr h) (writtenBelow expr m)
          (nextAt (image σ) (writtenBelow expr k)) (writtenBelow expr r) (writtenUnderVar expr p)
          (appAt (image σ) (writtenUnderVar expr s) (.var (.succ .zero)))
          (beneathPair (.var .zero)
            (underPair (memberAt (image σ) (.var .zero) (skipPair head expr k)) p) b)
          (writtenUnderAt (k := expr)
            (writtenUnderAt (k := expr) (memberAt (image σ) (writtenBelow expr h) (writtenBelow expr k)) p) d)
          (writtenBelow expr g) (writtenAtVar l) (writtenAtVar v) (writtenAtVar y)⟩)
        (by kernel_rfl) ?_
    simp only [sorts_none (image σ),writtenUnderVar_eq,writtenAtVar_eq]
    erw [supply_under b p k,symbolic_under p k,real_under h k p]
    simp only [writtenBelow_eq]
    erw [writtenUnderAt_weaken expr (real h k p) d]
    rfl
  · exact .trans (b := askAt (image σ) (written h) (written m) (written k) (written r)
        (writtenAtVar p) (writtenAtVar s)
        (formerAt (image σ) (writtenBelow head t) (beneathPair (.var (.succ .zero)) (.var .zero) b))
        (formerAt (image σ) (written t) (writtenAtVar d)) (written g)
        (lamAt (image σ) (written a) (writtenAtVar l)) (lamAt (image σ) (written a) (writtenAtVar v))
        (fieldAt (image σ) (written a) (writtenAtVar y)))
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq,written_eq]
        erw [beneathPair_swap b]
        rfl)

theorem nested_use (θ : Given nested σ B Γ) :
    let h : T B Γ head := kernel! θ (0 : Fin 16)
    let m : T B Γ level := kernel! θ (1 : Fin 16)
    let k : T B Γ pos := kernel! θ (2 : Fin 16)
    let r : T B Γ recTy := kernel! θ (3 : Fin 16)
    let p : T B (head :: Γ) expr := kernel! θ (4 : Fin 16)
    let s : T B (head :: Γ) expr := kernel! θ (5 : Fin 16)
    let f : T B (head :: Γ) expr := kernel! θ (6 : Fin 16)
    let w : T B Γ expr := kernel! θ (7 : Fin 16)
    let t : T B Γ expr := kernel! θ (8 : Fin 16)
    let a : T B Γ expr := kernel! θ (9 : Fin 16)
    let b : T B (head :: expr :: Γ) block := kernel! θ (10 : Fin 16)
    let d : T B (expr :: Γ) block := kernel! θ (11 : Fin 16)
    let g : T B Γ goal := kernel! θ (12 : Fin 16)
    let l : T B (expr :: Γ) expr := kernel! θ (13 : Fin 16)
    let v : T B (expr :: Γ) expr := kernel! θ (14 : Fin 16)
    let y : T B (expr :: Γ) expr := kernel! θ (15 : Fin 16)
    Goes C D hs nested σ θ ↔
      (D ⟨Γ,hs,MotiveTelescope.ask t w w (sortAt noSorts (under m)) a⟩ ∧
       D ⟨expr :: Γ,withMotive hs h k p t w,
         ask (under h) (under m) (following (under k)) (under r) (reopenUnder expr p) (supplied s)
           (supply b p k) (under (substitute d w)) (under g) l v y⟩ →
       D ⟨Γ,hs,ask h m k r p s
         (nestedAt noSorts f (shift head t) (swapFirst b)) (nestedAt noSorts w t d)
         g (lam a l) (lam a v) (field a y)⟩) := by
  intro h m k r p s f w t a b d g l v y
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,
        MotiveTelescope.askAt (image σ) (written t)
          (written w)
          (written w)
          (sortAt (image σ) (writtenBelow expr m)) (written a)⟩)
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),writtenHyps_eq,writtenBelow_eq,written_eq])
  · refine .trans (b := ⟨expr :: Γ,
        motiveAt (image σ) (memberAt (image σ) (writtenBelow expr h) (writtenBelow expr k))
          (writtenBelow expr t)
          (underPair (memberAt (image σ) (.var .zero) (skipPair head expr k)) p)
          (writtenBelow expr w)
          (.var .zero) :: FamilyFormation.below expr hs,
        askAt (image σ) (writtenBelow expr h) (writtenBelow expr m)
          (nextAt (image σ) (writtenBelow expr k)) (writtenBelow expr r) (writtenUnderVar expr p)
          (appAt (image σ) (writtenUnderVar expr s) (.var (.succ .zero)))
          (beneathPair (.var .zero)
            (underPair (memberAt (image σ) (.var .zero) (skipPair head expr k)) p) b)
          (writtenUnderAt (k := expr)
            (writtenBelow expr w) d)
          (writtenBelow expr g) (writtenAtVar l) (writtenAtVar v) (writtenAtVar y)⟩)
        (by kernel_rfl) ?_
    simp only [sorts_none (image σ),writtenUnderVar_eq,writtenAtVar_eq]
    erw [supply_under b p k,symbolic_under p k]
    simp only [writtenBelow_eq]
    erw [writtenUnderAt_weaken expr w d]
    rfl
  · exact .trans (b := askAt (image σ) (written h) (written m) (written k) (written r)
        (writtenAtVar p) (writtenAtVar s)
        (nestedAt (image σ) (writtenAtVar f) (writtenBelow head t) (beneathPair (.var (.succ .zero)) (.var .zero) b))
        (nestedAt (image σ) (written w) (written t) (writtenAtVar d)) (written g)
        (lamAt (image σ) (written a) (writtenAtVar l)) (lamAt (image σ) (written a) (writtenAtVar v))
        (fieldAt (image σ) (written a) (writtenAtVar y)))
      (by kernel_rfl) (by
        simp only [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq,written_eq]
        erw [beneathPair_swap b]
        rfl)

end

end RecursionInstances
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
