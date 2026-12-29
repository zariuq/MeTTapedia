module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HalvesReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Opening all premises of the binary-digits rule

Both uses of a digit function are supplied independently. The
recursive call and the last result use the same local expression.
The final operand is introduced after the bound proof, so that
proof remains at the first operand's own bound.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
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

namespace HalvesReading

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open GuardedPremises (Query Facts unit empty)
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (objects)
open Ordinary (From)
open Introductions (Predicate)
open UnseenValues (head convert convertAt)
open Arithmetic (operation)
open AppliedFamily (appAt)
open NumericReading (numeralsAt computesAt)
open Elimination (inside bindsAt)
open QuotientMembers (writtenUnder underN writtenUnder_replicate)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

open LoopTerms (scopeAt useOne useTwo useThree)
open LoopInputs (x₀ x₁ x₂ x₃ x₄ fiveAt old)
open LoopJudgments (rounds roundsAt)
open RelationReading (test testAt)
open Arithmetic (Operation)
open Returned (fieldAt)
open IterationReading (opAt)

open LoopInputs (fourAt shiftTwo old_succ old_zero)
open RoundsReading (callAt)
open ResidueReading (modOp)

open Arithmetic (bit digitwiseTerm)
open LoopJudgments (chosen chosenAt)
open IterationReading (helperAt)
open AdditionReading (addAt)
open EuclidReading (initialAt)

open EuclidReading (pair second secondType up afterPair written_pair)
open AdditionReading (twice twice_eq under_two)

abbrev last (hs : Facts Judged B Ω) (N S Z : T B Ω expr) (Q : T B (scopeAt 2 Ω) expr) :=
  inside (second hs true N S Z Q) (underN 3 N)

def writtenLast (τ : Parameter [] → Ty H V) (hs : Facts Judged B Ω)
    (N S : T B Ω expr) (Q : T B (scopeAt 2 Ω) expr) :=
  bindsAt τ x₀ (up 4 N) ::
    bindsAt τ x₁ (useTwo 4 Q (appAt τ (up 4 S) x₂) (appAt τ (up 4 S) x₃)) ::
    bindsAt τ x₂ (up 4 N) :: bindsAt τ x₃ (up 4 N) :: old 4 hs

theorem written_last (τ : Parameter [] → Ty H V) (hs : Facts Judged B Ω)
    (N S Z : T B Ω expr) (Q : T B (scopeAt 2 Ω) expr) :
    writtenLast τ hs N S Q = last hs N S Z Q := by
  rw [writtenLast,sorts_none τ]
  simp only [up,writtenUnder_replicate]
  have change : useTwo 4 Q (appAt noSorts (underN 4 S) x₂) (appAt noSorts (underN 4 S) x₃) =
      under (under (secondType true S Z Q)) :=
    (shiftTwo 3 Q (appAt noSorts (underN 3 S) x₁) (appAt noSorts (underN 3 S) x₂)).trans
      (congrArg under (shiftTwo 2 Q (appAt noSorts (underN 2 S) x₀) (appAt noSorts (underN 2 S) x₁)))
  rw [change,old_succ,old_succ,old_succ,old_succ,old_zero]
  rfl

private theorem all_premises {α : Type} {P : α → Prop} {a b c d e f g h i j k l m n o p q r s t u v : α} :
    (∀ x ∈ [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,s,t,u,v], P x) ↔
      P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ P f ∧ P g ∧ P h ∧ P i ∧ P j ∧ P k ∧ P l ∧
        P m ∧ P n ∧ P o ∧ P p ∧ P q ∧ P r ∧ P s ∧ P t ∧ P u ∧ P v := by simp

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

set_option maxHeartbeats 4500000 in
theorem use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given clause σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 26)
    let f : T B Ω expr := kernel! θ (1 : Fin 26)
    let g : T B Ω expr := kernel! θ (2 : Fin 26)
    let e : T B Ω expr := kernel! θ (3 : Fin 26)
    let d : T B Ω expr := kernel! θ (4 : Fin 26)
    let m : T B Ω expr := kernel! θ (5 : Fin 26)
    let u : T B Ω expr := kernel! θ (6 : Fin 26)
    let t : T B Ω expr := kernel! θ (7 : Fin 26)
    let c : T B Ω expr := kernel! θ (8 : Fin 26)
    let i : T B Ω bit := kernel! θ (9 : Fin 26)
    let j : T B Ω bit := kernel! θ (10 : Fin 26)
    let k : T B Ω bit := kernel! θ (11 : Fin 26)
    let I : T B Ω expr := kernel! θ (12 : Fin 26)
    let J : T B Ω expr := kernel! θ (13 : Fin 26)
    let K : T B Ω expr := kernel! θ (14 : Fin 26)
    let N : T B Ω expr := kernel! θ (15 : Fin 26)
    let Z : T B Ω expr := kernel! θ (16 : Fin 26)
    let S : T B Ω expr := kernel! θ (17 : Fin 26)
    let R : T B Ω expr := kernel! θ (18 : Fin 26)
    let yes : T B Ω expr := kernel! θ (19 : Fin 26)
    let no : T B Ω expr := kernel! θ (20 : Fin 26)
    let Q : T B (scopeAt 2 Ω) expr := kernel! θ (21 : Fin 26)
    let low : T B (expr::Ω) expr := kernel! θ (22 : Fin 26)
    let high : T B (expr::Ω) expr := kernel! θ (23 : Fin 26)
    let a : T B (scopeAt 4 Ω) expr := kernel! θ (24 : Fin 26)
    let b : T B (scopeAt 4 Ω) expr := kernel! θ (25 : Fin 26)
    let p := fourAt a
    let r := fourAt b
    Goes C D hs clause σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h (test .equal R yes no) e⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h Operation.div.term d⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h Operation.mod.term m⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h Operation.add.term u⟩ ∧
       D ⟨Ω,hs,rounds h f g (swapFirst Q)⟩ ∧
       D ⟨Ω,hs,convert (binaryAt noSorts t no no) no R⟩ ∧
       D ⟨Ω,hs,chosen i yes no I⟩ ∧ D ⟨Ω,hs,convert (binaryAt noSorts t no yes) I R⟩ ∧
       D ⟨Ω,hs,chosen j yes no J⟩ ∧ D ⟨Ω,hs,convert (binaryAt noSorts t yes no) J R⟩ ∧
       D ⟨Ω,hs,chosen k yes no K⟩ ∧ D ⟨Ω,hs,convert (binaryAt noSorts t yes yes) K R⟩ ∧
       D ⟨expr::Ω,inside hs N,convert low (lowAt noSorts (under e) (under m) (under S) (under Z)) (under R)⟩ ∧
       D ⟨expr::Ω,inside hs N,convert high (highAt noSorts (under d) (under S) (under Z)) (under N)⟩ ∧
       D ⟨scopeAt 2 Ω,pair hs N,convert (selectAt noSorts (underN 2 c) (underN 2 yes) x₁ x₀) x₁ (underN 2 N)⟩ ∧
       D ⟨scopeAt 2 Ω,pair hs N,convert (selectAt noSorts (underN 2 c) (underN 2 no) x₁ x₀) x₀ (underN 2 N)⟩ ∧
       D ⟨scopeAt 3 Ω,second hs false N S Z Q,convert (initialAt noSorts (underN 3 g) (underN 3 S) (underN 3 Z))
         (selectAt noSorts (underN 3 c) (binaryAt noSorts (underN 3 t) (underN 3 no) (underN 3 yes)) x₂
           (underN 3 Z)) (underN 3 N)⟩ ∧
       D ⟨scopeAt 3 Ω,second hs true N S Z Q,convert (rightAt noSorts (underN 3 g) (underN 3 S) (underN 3 Z))
         (selectAt noSorts (underN 3 c) (binaryAt noSorts (underN 3 t) (underN 3 yes) (underN 3 no))
           (appAt noSorts (underN 3 S) x₂) (underN 3 Z)) (underN 3 N)⟩ ∧
       D ⟨scopeAt 4 Ω,last hs N S Z Q,convert p p (useTwo 4 Q x₂ (useOne 4 high x₃))⟩ ∧
       D ⟨scopeAt 4 Ω,last hs N S Z Q,convert r
         (callAt noSorts (underN 4 g) x₂ (useOne 4 high x₃) (useOne 4 high x₀) p) (underN 4 N)⟩ ∧
       D ⟨scopeAt 4 Ω,last hs N S Z Q,convert (bothAt noSorts (underN 4 g) (underN 4 S))
         (resultAt noSorts (underN 4 c) (underN 4 t) (underN 4 S) (underN 4 u)
           (useOne 4 low x₃) (useOne 4 low x₀) r) (underN 4 N)⟩ →
       D ⟨Ω,hs,computesAt noSorts h (digitwiseTerm i j k) f⟩) := by
  intro h f g e d m u t c i j k I J K N Z S R yes no Q low high a b p r
  refine imp_congr (all_premises.trans
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))))))))))))))))))))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h)
        (testAt (image σ) .equal (written R) (written yes) (written no)) (written e)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h) (helperAt (image σ) .right) (written d)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq];rfl)
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h) (modOp (image σ)) (written m)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq];rfl)
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h) (addAt (image σ)) (written u)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq];rfl)
  · exact .trans (b := ⟨Ω,writtenHyps hs,roundsAt (image σ) (written h) (written f) (written g)
        (useTwo 2 Q x₁ x₀)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,LoopTerms.pair_base])
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ)
        (binaryAt (image σ) (written t) (written no) (written no)) (written no) (written R)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,chosenAt (image σ) (written i) (written yes) (written no) (written I)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ)
        (binaryAt (image σ) (written t) (written no) (written yes)) (written I) (written R)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,chosenAt (image σ) (written j) (written yes) (written no) (written J)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ)
        (binaryAt (image σ) (written t) (written yes) (written no)) (written J) (written R)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,chosenAt (image σ) (written k) (written yes) (written no) (written K)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ)
        (binaryAt (image σ) (written t) (written yes) (written yes)) (written K) (written R)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨expr::Ω,bindsAt (image σ) x₀ (writtenBelow expr N) :: FamilyFormation.below expr hs,
      convertAt (image σ) (writtenAtVar low)
        (lowAt (image σ) (writtenBelow expr e) (writtenBelow expr m) (writtenBelow expr S) (writtenBelow expr Z))
        (writtenBelow expr R)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq];rfl)
  · exact .trans (b := ⟨expr::Ω,bindsAt (image σ) x₀ (writtenBelow expr N) :: FamilyFormation.below expr hs,
      convertAt (image σ) (writtenAtVar high)
        (highAt (image σ) (writtenBelow expr d) (writtenBelow expr S) (writtenBelow expr Z)) (writtenBelow expr N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq];rfl)
  · exact .trans (b := ⟨scopeAt 2 Ω,bindsAt (image σ) x₀ (up 2 N) :: bindsAt (image σ) x₁ (up 2 N) :: twice hs,
      convertAt (image σ) (selectAt (image σ) (up 2 c) (up 2 yes) x₁ x₀) x₁ (up 2 N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),up,writtenUnder_replicate,twice_eq];rfl)
  · exact .trans (b := ⟨scopeAt 2 Ω,bindsAt (image σ) x₀ (up 2 N) :: bindsAt (image σ) x₁ (up 2 N) :: twice hs,
      convertAt (image σ) (selectAt (image σ) (up 2 c) (up 2 no) x₁ x₀) x₀ (up 2 N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),up,writtenUnder_replicate,twice_eq];rfl)
  · exact .trans (b := ⟨scopeAt 3 Ω,afterPair (image σ) hs false N S Z Q,convertAt (image σ)
      (initialAt (image σ) (up 3 g) (up 3 S) (up 3 Z))
      (selectAt (image σ) (up 3 c) (binaryAt (image σ) (up 3 t) (up 3 no) (up 3 yes)) x₂ (up 3 Z)) (up 3 N)⟩)
      (by kernel_rfl) (by simp only [written_pair,sorts_none (image σ),up,writtenUnder_replicate])
  · exact .trans (b := ⟨scopeAt 3 Ω,afterPair (image σ) hs true N S Z Q,convertAt (image σ)
      (rightAt (image σ) (up 3 g) (up 3 S) (up 3 Z))
      (selectAt (image σ) (up 3 c) (binaryAt (image σ) (up 3 t) (up 3 yes) (up 3 no))
        (appAt (image σ) (up 3 S) x₂) (up 3 Z)) (up 3 N)⟩)
      (by kernel_rfl) (by simp only [written_pair,sorts_none (image σ),up,writtenUnder_replicate])
  · exact .trans (b := ⟨scopeAt 4 Ω,writtenLast (image σ) hs N S Q,
      convertAt (image σ) p p (useTwo 4 Q x₂ (useOne 4 high x₃))⟩)
      (by kernel_rfl) (by simp only [written_last (Z := Z),sorts_none (image σ)])
  · exact .trans (b := ⟨scopeAt 4 Ω,writtenLast (image σ) hs N S Q,
      convertAt (image σ) r (callAt (image σ) (up 4 g) x₂ (useOne 4 high x₃) (useOne 4 high x₀) p) (up 4 N)⟩)
      (by kernel_rfl) (by simp only [written_last (Z := Z),sorts_none (image σ),up,writtenUnder_replicate])
  · exact .trans (b := ⟨scopeAt 4 Ω,writtenLast (image σ) hs N S Q,
      convertAt (image σ) (bothAt (image σ) (up 4 g) (up 4 S))
        (resultAt (image σ) (up 4 c) (up 4 t) (up 4 S) (up 4 u)
          (useOne 4 low x₃) (useOne 4 low x₀) r) (up 4 N)⟩)
      (by kernel_rfl) (by simp only [written_last (Z := Z),sorts_none (image σ),up,writtenUnder_replicate])
  · exact .trans (b := computesAt (image σ) (written h) (digitsAt (image σ) (written i) (written j) (written k)) (written f))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq];rfl)

end
end HalvesReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
