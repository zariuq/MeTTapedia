module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DecisionReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IterationReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The open equations of the iterated translation

The inner and outer applications share the function and the predecessor.
Both arguments of the conclusion may be convertible to numerals.
The addition method and its offset occur in the equation at zero.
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

namespace TranslationReading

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

open Arithmetic (digits givesJudgment Operation)
open NumericReading (numeralAt outputAt)
open AdditionReading (addAt twice twice_eq under_two)
open DecisionReading (sumAt)
open AppliedFamily (field)

section
variable (τ : Parameter [] → Ty H V)

def signatureAt (N : T B Ω expr) (N₁ : T B (expr::Ω) expr) (N₂ : T B (expr::expr::Ω) expr) :=
  Returned.fieldAt τ N (Returned.fieldAt τ N₁ N₂)

def baseAt (h : T B (expr::Ω) head) (g a N Z : T B (expr::Ω) expr) (d : T B (expr::Ω) digits) :=
  convertAt τ (appAt τ (appAt τ g Z) (.var .zero))
    (appAt τ (appAt τ a (.var .zero)) (numeralAt τ h d)) N

def stepAt (g N S : T B (expr::expr::Ω) expr) :=
  let i : T B (expr::expr::Ω) expr := .var (.succ .zero)
  let y : T B (expr::expr::Ω) expr := .var .zero
  convertAt τ (appAt τ (appAt τ g (appAt τ S i)) y)
    (appAt τ (appAt τ g i) (appAt τ (appAt τ g i) y)) N

def resultAt (h : T B Ω head) (g n x N : T B Ω expr) (m : T B Ω digits) :=
  convertAt τ (appAt τ (appAt τ g n) x) (numeralAt τ h m) N
end

abbrev signature (N : T B Ω expr) := field N (field (under N) (under (under N)))
abbrev base (h : T B Ω head) (g a N Z : T B Ω expr) (d : T B Ω digits) :=
  baseAt noSorts (under h) (under g) (under a) (under N) (under Z) (under d)
abbrev step (g N S : T B Ω expr) :=
  stepAt noSorts (under (under g)) (under (under N)) (under (under S))

def sites : List Nat := evaluated% [names.idxOf "IteratedTranslation"]

def clause : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("h",head),("g",expr),("a",expr),("N",expr),("Z",expr),
    ("S",expr),("n",expr),("x",expr),("j",digits),("k",digits),("d",digits),("t",digits),("m",digits)]
  let h {Γ} : T (unknowns E) Γ head := .op (.inr (.mk (0 : Fin 13))) .nil
  let g {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (1 : Fin 13))) .nil
  let a {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (2 : Fin 13))) .nil
  let N {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (3 : Fin 13))) .nil
  let Z {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (4 : Fin 13))) .nil
  let S {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (5 : Fin 13))) .nil
  let n {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (6 : Fin 13))) .nil
  let x {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (7 : Fin 13))) .nil
  let j {Γ} : T (unknowns E) Γ digits := .op (.inr (.mk (8 : Fin 13))) .nil
  let k {Γ} : T (unknowns E) Γ digits := .op (.inr (.mk (9 : Fin 13))) .nil
  let d {Γ} : T (unknowns E) Γ digits := .op (.inr (.mk (10 : Fin 13))) .nil
  let t {Γ} : T (unknowns E) Γ digits := .op (.inr (.mk (11 : Fin 13))) .nil
  let m {Γ} : T (unknowns E) Γ digits := .op (.inr (.mk (12 : Fin 13))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (computesAt noSorts h (addAt noSorts) a),
    premise [] (convert g g (signatureAt noSorts N N N)),
    premise [] (convert n (numeralAt noSorts h j) N),
    premise [] (convert x (numeralAt noSorts h k) N),
    .claim ⟨[expr],[bindsAt noSorts (.var .zero) N],baseAt noSorts h g a N Z d⟩,
    .claim ⟨[expr,expr],[bindsAt noSorts (.var .zero) N,bindsAt noSorts (.var (.succ .zero)) N],
      stepAt noSorts g N S⟩,
    premise [] (outputAt noSorts (IterationReading.opAt noSorts .left) d j t),
    premise [] (sumAt noSorts k t m)],resultAt noSorts h g n x N m)

theorem read : readings (withRules logicText (part logicText.rules sites)) = .ok [clause] := by
  kernel_reflexivity

private theorem nine {α : Type} {P : α → Prop} {a b c d e f g h i : α} :
    (∀ p ∈ [a,b,c,d,e,f,g,h,i], P p) ↔
      P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ P f ∧ P g ∧ P h ∧ P i := by simp

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given clause σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 13)
    let g : T B Ω expr := kernel! θ (1 : Fin 13)
    let a : T B Ω expr := kernel! θ (2 : Fin 13)
    let N : T B Ω expr := kernel! θ (3 : Fin 13)
    let Z : T B Ω expr := kernel! θ (4 : Fin 13)
    let S : T B Ω expr := kernel! θ (5 : Fin 13)
    let n : T B Ω expr := kernel! θ (6 : Fin 13)
    let x : T B Ω expr := kernel! θ (7 : Fin 13)
    let j : T B Ω digits := kernel! θ (8 : Fin 13)
    let k : T B Ω digits := kernel! θ (9 : Fin 13)
    let d : T B Ω digits := kernel! θ (10 : Fin 13)
    let t : T B Ω digits := kernel! θ (11 : Fin 13)
    let m : T B Ω digits := kernel! θ (12 : Fin 13)
    Goes C D hs clause σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h (addAt noSorts) a⟩ ∧
       D ⟨Ω,hs,convert g g (signature N)⟩ ∧
       D ⟨Ω,hs,convert n (numeralAt noSorts h j) N⟩ ∧
       D ⟨Ω,hs,convert x (numeralAt noSorts h k) N⟩ ∧
       D ⟨expr::Ω,inside hs N,base h g a N Z d⟩ ∧
       D ⟨expr::expr::Ω,inside (inside hs N) (under N),step g N S⟩ ∧
       D ⟨Ω,hs,givesJudgment Operation.shiftLeft.term d j t⟩ ∧
       D ⟨Ω,hs,sumAt noSorts k t m⟩ →
       D ⟨Ω,hs,resultAt noSorts h g n x N m⟩) := by
  intro h g a N Z S n x j k d t m
  refine imp_congr (nine.trans
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))))))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h) (addAt (image σ)) (written a)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written g) (written g)
        (signatureAt (image σ) (written N) (writtenBelow expr N) (writtenUnder [expr,expr] N))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenBelow_eq,under_two]; rfl)
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written n)
        (numeralAt (image σ) (written h) (written j)) (written N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written x)
        (numeralAt (image σ) (written h) (written k)) (written N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨expr::Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr N) :: FamilyFormation.below expr hs,
      baseAt (image σ) (writtenBelow expr h) (writtenBelow expr g) (writtenBelow expr a)
        (writtenBelow expr N) (writtenBelow expr Z) (writtenBelow expr d)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq]; rfl)
  · exact .trans (b := ⟨expr::expr::Ω,
      bindsAt (image σ) (.var .zero) (writtenUnder [expr,expr] N) ::
      bindsAt (image σ) (.var (.succ .zero)) (writtenUnder [expr,expr] N) :: twice hs,
      stepAt (image σ) (writtenUnder [expr,expr] g) (writtenUnder [expr,expr] N)
        (writtenUnder [expr,expr] S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),under_two,twice_eq]; rfl)
  · exact .trans (b := ⟨Ω,writtenHyps hs,outputAt (image σ) (IterationReading.opAt (image σ) .left)
        (written d) (written j) (written t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq]; rfl)
  · exact .trans (b := ⟨Ω,writtenHyps hs,sumAt (image σ) (written k) (written t) (written m)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := resultAt (image σ) (written h) (written g) (written n)
        (written x) (written N) (written m))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

end
end TranslationReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
