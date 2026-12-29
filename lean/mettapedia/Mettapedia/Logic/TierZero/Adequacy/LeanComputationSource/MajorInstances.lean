module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MajorInputs
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening the inferences for major arguments

Scanning a parameter or an original type extends the scope.
Passing a nested member substitutes its restored subject instead.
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

namespace MajorInstances

open Elimination (under block paramAt formerAt whereAt)
open BlockFormation (nestedAt)
open UnseenValues (head headSays saysAt)
open InductiveAdmission (declaration declarationAt firstAt)
open ContainerInstance (beneath shift substitute)
open DeclaredFeatures (recTy)
open ConstructorLookup (pos first following)
open CopiedConstructors (nextAt)


open MajorInputs
open Introductions (Predicate)
variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}
  (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem parameter_use (θ : Given parameter σ B Γ) :
    let k : T B Γ pos := kernel! θ (0 : Fin 3)
    let a : T B Γ expr := kernel! θ (1 : Fin 3)
    let b : T B (expr :: Γ) block := kernel! θ (2 : Fin 3)
    Goes C D hs parameter σ θ ↔
      (D ⟨expr :: Γ,FamilyFormation.below expr hs,ask b (under k)⟩ →
        D ⟨Γ,hs,ask (paramAt noSorts a b) k⟩) := by
  intro k a b
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Γ,FamilyFormation.below expr hs,
      askAt (image σ) (writtenAtVar b) (writtenBelow expr k)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenAtVar_eq,writtenBelow_eq])
  · exact .trans (b := askAt (image σ) (paramAt (image σ) (written a) (writtenAtVar b)) (written k))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq])

theorem member_use (θ : Given member σ B Γ) :
    let t : T B Γ expr := kernel! θ (0 : Fin 2)
    let b : T B (expr :: Γ) block := kernel! θ (1 : Fin 2)
    Goes C D hs member σ θ ↔
      D ⟨Γ,hs,ask (formerAt noSorts t b) first⟩ := by
  intro t b
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := askAt (image σ) (formerAt (image σ) (written t) (writtenAtVar b)) (firstAt (image σ)))
    (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq]; rfl)

theorem next_use (θ : Given next σ B Γ) :
    let t : T B Γ expr := kernel! θ (0 : Fin 3)
    let b : T B (expr :: Γ) block := kernel! θ (1 : Fin 3)
    let k : T B Γ pos := kernel! θ (2 : Fin 3)
    Goes C D hs next σ θ ↔
      (D ⟨expr :: Γ,FamilyFormation.below expr hs,ask b (under k)⟩ →
        D ⟨Γ,hs,ask (formerAt noSorts t b) (following k)⟩) := by
  intro t b k
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr :: Γ,FamilyFormation.below expr hs,
      askAt (image σ) (writtenAtVar b) (writtenBelow expr k)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenAtVar_eq,writtenBelow_eq])
  · exact .trans (b := askAt (image σ) (formerAt (image σ) (written t) (writtenAtVar b))
      (nextAt (image σ) (written k)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq]; rfl)

theorem nested_use (θ : Given nested σ B Γ) :
    let f : T B Γ expr := kernel! θ (0 : Fin 11)
    let t : T B Γ expr := kernel! θ (1 : Fin 11)
    let b : T B (expr :: Γ) block := kernel! θ (2 : Fin 11)
    let g : T B Γ head := kernel! θ (3 : Fin 11)
    let k : T B Γ pos := kernel! θ (4 : Fin 11)
    let q : T B (head :: Γ) expr := kernel! θ (5 : Fin 11)
    let d : T B Γ block := kernel! θ (6 : Fin 11)
    let l : T B Γ level := kernel! θ (7 : Fin 11)
    let e : T B Γ elimination := kernel! θ (8 : Fin 11)
    let r : T B Γ recTy := kernel! θ (9 : Fin 11)
    let y : T B Γ block := kernel! θ (10 : Fin 11)
    Goes C D hs nested σ θ ↔
      (D ⟨Γ,hs,ContainerInstance.ask f g k q d⟩ ∧ D ⟨Γ,hs,headSays g (declaration l e r y)⟩ ∧
        D ⟨Γ,hs,EquationPermission.ask e⟩ →
        D ⟨Γ,hs,ask (nestedAt noSorts f t b) first⟩) := by
  intro f t b g k q d l e r y
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,ContainerInstance.askAt (image σ) (written f)
      (written g) (written k) (writtenAtVar q) (written d)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq,writtenHyps_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,saysAt (image σ) (written g)
      (declarationAt (image σ) (written l) (written e) (written r) (written y))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,permitsAt (image σ) (written e)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenHyps_eq]; rfl)
  · exact .trans (b := askAt (image σ) (nestedAt (image σ) (written f) (written t)
      (writtenAtVar b)) (firstAt (image σ)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq]; rfl)

theorem afterNested_use (θ : Given afterNested σ B Γ) :
    let f : T B Γ expr := kernel! θ (0 : Fin 4)
    let t : T B Γ expr := kernel! θ (1 : Fin 4)
    let b : T B (expr :: Γ) block := kernel! θ (2 : Fin 4)
    let k : T B Γ pos := kernel! θ (3 : Fin 4)
    Goes C D hs afterNested σ θ ↔
      (D ⟨Γ,hs,ask (substitute b f) k⟩ →
        D ⟨Γ,hs,ask (nestedAt noSorts f t b) (following k)⟩) := by
  intro f t b k
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,askAt (image σ) (writtenAt (written f) b) (written k)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAt_eq,writtenHyps_eq])
  · exact .trans (b := askAt (image σ) (nestedAt (image σ) (written f) (written t)
      (writtenAtVar b)) (nextAt (image σ) (written k)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq]; rfl)

end MajorInstances
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
