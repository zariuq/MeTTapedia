module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RepetitionReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The eleven premises of repeated subtraction

Reading the comparison under the five binders keeps the hypotheses
in the order of the declaration. The bound witness depends on the
divisor, the successor of the current bound and the current dividend.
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

namespace RepetitionReading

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
open LoopJudgments (takes takesAt)
open RelationReading (test testAt)
open Arithmetic (Operation)
open Returned (fieldAt)
open IterationReading (opAt)

abbrev initial (hs : Facts Judged B Ω) (N : T B Ω expr) := inside (inside hs N) (under N)

abbrev entry (hs : Facts Judged B Ω) (N e S Z w R : T B Ω expr) :=
  entryAt noSorts (underN 2 e) (underN 2 S) (underN 2 Z) (underN 2 w) (underN 2 R) :: initial hs N

abbrev parameters (hs : Facts Judged B Ω) (N : T B Ω expr) (P : T B (expr :: Ω) expr) :=
  inside (inside (initial hs N) (useOne 2 P x₁)) (underN 3 N)

abbrev bound (S : T B Ω expr) (Q : T B (scopeAt 3 Ω) expr) :=
  useThree 4 Q x₃ (appAt noSorts (underN 4 S) x₀) x₂

abbrev cycle (hs : Facts Judged B Ω) (N e S w R : T B Ω expr)
    (P : T B (expr :: Ω) expr) (Q : T B (scopeAt 3 Ω) expr) :=
  testAtStep noSorts (underN 5 e) (underN 5 w) (underN 5 R) ::
    inside (parameters hs N P) (bound S Q)

abbrev signature (N : T B Ω expr) (P : T B (expr :: Ω) expr) (Q : T B (scopeAt 3 Ω) expr) :=
  signatureAt noSorts N P (underN 2 N) (underN 3 N) (useThree 4 Q x₃ x₁ x₀) (underN 5 N)

abbrev raised (n : Nat) (x : T B Ω expr) := writtenUnder (List.replicate n expr) x

def writtenEntry (τ : Parameter [] → Ty H V) (hs : Facts Judged B Ω) (N e S Z w R : T B Ω expr) :=
  entryAt τ (raised 2 e) (raised 2 S) (raised 2 Z) (raised 2 w) (raised 2 R) ::
    bindsAt τ x₀ (raised 2 N) :: bindsAt τ x₁ (raised 2 N) :: old 2 hs

def writtenCycle (τ : Parameter [] → Ty H V) (hs : Facts Judged B Ω) (N e S w R : T B Ω expr)
    (P : T B (expr :: Ω) expr) (Q : T B (scopeAt 3 Ω) expr) :=
  testAtStep τ (raised 5 e) (raised 5 w) (raised 5 R) ::
    bindsAt τ x₀ (useThree 5 Q x₄ (appAt τ (raised 5 S) x₁) x₃) ::
    bindsAt τ x₁ (raised 5 N) :: bindsAt τ x₂ (useOne 5 P x₄) ::
    bindsAt τ x₃ (raised 5 N) :: bindsAt τ x₄ (raised 5 N) :: old 5 hs

theorem written_entry (τ : Parameter [] → Ty H V) (hs : Facts Judged B Ω) (N e S Z w R : T B Ω expr) :
    writtenEntry τ hs N e S Z w R = entry hs N e S Z w R := by
  rw [writtenEntry,sorts_none τ]
  simp only [raised,writtenUnder_replicate]
  rw [LoopInputs.old_succ,LoopInputs.old_succ,LoopInputs.old_zero]
  rfl

theorem written_cycle (τ : Parameter [] → Ty H V) (hs : Facts Judged B Ω) (N e S w R : T B Ω expr)
    (P : T B (expr :: Ω) expr) (Q : T B (scopeAt 3 Ω) expr) :
    writtenCycle τ hs N e S w R P Q = cycle hs N e S w R P Q := by
  rw [writtenCycle,sorts_none τ]
  simp only [raised,writtenUnder_replicate]
  rw [LoopInputs.later,LoopInputs.prior,LoopInputs.old_succ,LoopInputs.old_succ,LoopInputs.old_succ,
    LoopInputs.old_succ,LoopInputs.old_succ,LoopInputs.old_zero]
  rfl

private theorem eleven {α : Type} {P : α → Prop} {a b c d e f g h i j k : α} :
    (∀ p ∈ [a,b,c,d,e,f,g,h,i,j,k], P p) ↔
      P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ P f ∧ P g ∧ P h ∧ P i ∧ P j ∧ P k := by simp

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

set_option maxHeartbeats 2500000 in
theorem use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given clause σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 18)
    let f : T B Ω expr := kernel! θ (1 : Fin 18)
    let W : T B (expr::Ω) expr := kernel! θ (2 : Fin 18)
    let K : T B (expr::Ω) expr := kernel! θ (3 : Fin 18)
    let g : T B Ω expr := kernel! θ (4 : Fin 18)
    let e : T B Ω expr := kernel! θ (5 : Fin 18)
    let u : T B Ω expr := kernel! θ (6 : Fin 18)
    let N : T B Ω expr := kernel! θ (7 : Fin 18)
    let Z : T B Ω expr := kernel! θ (8 : Fin 18)
    let S : T B Ω expr := kernel! θ (9 : Fin 18)
    let R : T B Ω expr := kernel! θ (10 : Fin 18)
    let yes : T B Ω expr := kernel! θ (11 : Fin 18)
    let no : T B Ω expr := kernel! θ (12 : Fin 18)
    let P : T B (expr :: Ω) expr := kernel! θ (13 : Fin 18)
    let Q : T B (scopeAt 3 Ω) expr := kernel! θ (14 : Fin 18)
    let a : T B (scopeAt 2 Ω) expr := kernel! θ (15 : Fin 18)
    let b : T B (scopeAt 2 Ω) expr := kernel! θ (16 : Fin 18)
    let c : T B (scopeAt 5 Ω) expr := kernel! θ (17 : Fin 18)
    let p := useTwo 2 a x₁ x₀
    let q := useTwo 2 b x₁ x₀
    let j := fiveAt c
    Goes C D hs clause σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h (test .atMost R yes no) e⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h Operation.sub.term u⟩ ∧
       D ⟨Ω,hs,convert g g (signature N P Q)⟩ ∧
       D ⟨scopeAt 2 Ω,entry hs N e S Z no R,convert (wrapperAt noSorts (underN 2 f))
         (useOne 2 W x₀) (underN 2 N)⟩ ∧
       D ⟨scopeAt 2 Ω,entry hs N e S Z yes R,convert p p (useOne 2 P x₁)⟩ ∧
       D ⟨scopeAt 2 Ω,entry hs N e S Z yes R,convert q q
         (useThree 2 Q x₁ (appAt noSorts (underN 2 S) x₀) x₀)⟩ ∧
       D ⟨scopeAt 2 Ω,entry hs N e S Z yes R,convert (wrapperAt noSorts (underN 2 f))
         (initialAt noSorts (underN 2 g) p (underN 2 S) q) (underN 2 N)⟩ ∧
       D ⟨scopeAt 5 Ω,cycle hs N e S no R P Q,convert (currentAt noSorts (underN 5 g) (underN 5 S))
         (useOne 5 W x₃) (underN 5 N)⟩ ∧
       D ⟨scopeAt 5 Ω,cycle hs N e S yes R P Q,convert j j
         (useThree 5 Q x₄ x₁ (diffAt noSorts (underN 5 u)))⟩ ∧
       D ⟨scopeAt 5 Ω,cycle hs N e S yes R P Q,convert (currentAt noSorts (underN 5 g) (underN 5 S))
         (useOne 5 K (recurseAt noSorts (underN 5 g) (underN 5 u) j)) (underN 5 N)⟩ →
       D ⟨Ω,hs,takes h f W K⟩) := by
  intro h f W K g e u N Z S R yes no P Q a b c p q j
  refine imp_congr (eleven.trans
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))))))))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h)
        (testAt (image σ) .atMost (written R) (written yes) (written no)) (written e)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h) (opAt (image σ) .sub) (written u)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq];rfl)
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written g) (written g)
        (signatureAt (image σ) (written N) (writtenAtVar P) (raised 2 N) (raised 3 N)
          (useThree 4 Q x₃ x₁ x₀) (raised 5 N))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenAtVar_eq,
        raised,writtenUnder_replicate])
  · exact .trans (b := ⟨scopeAt 2 Ω,writtenEntry (image σ) hs N e S Z no R,
        convertAt (image σ) (wrapperAt (image σ) (raised 2 f)) (useOne 2 W x₀) (raised 2 N)⟩)
      (by kernel_rfl) (by simp only [written_entry,sorts_none (image σ),raised,writtenUnder_replicate])
  · exact .trans (b := ⟨scopeAt 2 Ω,writtenEntry (image σ) hs N e S Z yes R,
        convertAt (image σ) p p (useOne 2 P x₁)⟩)
      (by kernel_rfl) (by simp only [written_entry,sorts_none (image σ)])
  · exact .trans (b := ⟨scopeAt 2 Ω,writtenEntry (image σ) hs N e S Z yes R,
        convertAt (image σ) q q (useThree 2 Q x₁ (appAt (image σ) (raised 2 S) x₀) x₀)⟩)
      (by kernel_rfl) (by simp only [written_entry,sorts_none (image σ),raised,writtenUnder_replicate])
  · exact .trans (b := ⟨scopeAt 2 Ω,writtenEntry (image σ) hs N e S Z yes R,
        convertAt (image σ) (wrapperAt (image σ) (raised 2 f))
          (initialAt (image σ) (raised 2 g) p (raised 2 S) q) (raised 2 N)⟩)
      (by kernel_rfl) (by simp only [written_entry,sorts_none (image σ),raised,writtenUnder_replicate])
  · exact .trans (b := ⟨scopeAt 5 Ω,writtenCycle (image σ) hs N e S no R P Q,
        convertAt (image σ) (currentAt (image σ) (raised 5 g) (raised 5 S))
          (useOne 5 W x₃) (raised 5 N)⟩)
      (by kernel_rfl) (by simp only [written_cycle,sorts_none (image σ),raised,writtenUnder_replicate])
  · exact .trans (b := ⟨scopeAt 5 Ω,writtenCycle (image σ) hs N e S yes R P Q,
        convertAt (image σ) j j (useThree 5 Q x₄ x₁ (diffAt (image σ) (raised 5 u)))⟩)
      (by kernel_rfl) (by simp only [written_cycle,sorts_none (image σ),raised,writtenUnder_replicate])
  · exact .trans (b := ⟨scopeAt 5 Ω,writtenCycle (image σ) hs N e S yes R P Q,
        convertAt (image σ) (currentAt (image σ) (raised 5 g) (raised 5 S))
          (useOne 5 K (recurseAt (image σ) (raised 5 g) (raised 5 u) j)) (raised 5 N)⟩)
      (by kernel_rfl) (by simp only [written_cycle,sorts_none (image σ),raised,writtenUnder_replicate])
  · exact .trans (b := takesAt (image σ) (written h) (written f) (writtenAtVar W) (writtenAtVar K))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq])

end
end RepetitionReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
