module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ShortcutReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TranslationReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The logarithm by successive halvings

The initial call uses the operand as a bound. The recursive step
decrements that bound while it halves the operand. Both conditional
premises compare the operand with two.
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

namespace HalvingsReading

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

open Arithmetic (Operation)
open RelationReading (test testAt)
open ResidueReading (logOp)
open IterationReading (helperAt)
open TranslationReading (signatureAt signature)
open ShortcutReading (firstAt)
open AdditionReading (twice twice_eq under_two)

section
variable (τ : Parameter [] → Ty H V)
def enterAt (f g N : T B (expr::Ω) expr) :=
  let x : T B (expr::Ω) expr := .var .zero
  convertAt τ (appAt τ f x) (appAt τ (appAt τ g x) x) N

def guardAt (e S Z answer R : T B (expr::expr::Ω) expr) :=
  let x : T B (expr::expr::Ω) expr := .var (.succ .zero)
  convertAt τ (appAt τ (appAt τ e (appAt τ S (appAt τ S Z))) x) answer R

def branchAt (big : Bool) (g d S Z N : T B (expr::expr::Ω) expr) :=
  let x : T B (expr::expr::Ω) expr := .var (.succ .zero)
  let n : T B (expr::expr::Ω) expr := .var .zero
  let half := appAt τ (appAt τ d x) (appAt τ S (appAt τ S Z))
  convertAt τ (appAt τ (appAt τ g (appAt τ S n)) x)
    (if big then appAt τ S (appAt τ (appAt τ g n) half) else Z) N
end

abbrev start (f g N : T B Ω expr) := enterAt noSorts (under f) (under g) (under N)
abbrev branch (big : Bool) (g d S Z N : T B Ω expr) :=
  branchAt noSorts big (under (under g)) (under (under d)) (under (under S))
    (under (under Z)) (under (under N))

abbrev withAnswer (hs : Facts Judged B Ω) (N e S Z answer R : T B Ω expr) :=
  guardAt noSorts (under (under e)) (under (under S)) (under (under Z))
    (under (under answer)) (under (under R)) :: inside (inside hs N) (under N)

def sites : List Nat := evaluated% [names.idxOf "Halvings"]

def clause : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("h",head),("f",expr),("g",expr),("e",expr),("d",expr),
    ("N",expr),("Z",expr),("S",expr),("B",expr),("T",expr),("F",expr)]
  let h {Γ} : T (unknowns E) Γ head := .op (.inr (.mk (0 : Fin 11))) .nil
  let f {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (1 : Fin 11))) .nil
  let g {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (2 : Fin 11))) .nil
  let e {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (3 : Fin 11))) .nil
  let d {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (4 : Fin 11))) .nil
  let N {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (5 : Fin 11))) .nil
  let Z {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (6 : Fin 11))) .nil
  let S {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (7 : Fin 11))) .nil
  let R {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (8 : Fin 11))) .nil
  let yes {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (9 : Fin 11))) .nil
  let no {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (10 : Fin 11))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (computesAt noSorts h (test .atMost R yes no) e),
    premise [] (computesAt noSorts h (helperAt noSorts .right) d),
    premise [] (convert g g (signatureAt noSorts N N N)),
    .claim ⟨[expr],[bindsAt noSorts (.var .zero) N],enterAt noSorts f g N⟩,
    .claim ⟨[expr],[bindsAt noSorts (.var .zero) N],firstAt noSorts g Z N⟩,
    .claim ⟨[expr,expr],[guardAt noSorts e S Z no R,bindsAt noSorts (.var .zero) N,
      bindsAt noSorts (.var (.succ .zero)) N],branchAt noSorts false g d S Z N⟩,
    .claim ⟨[expr,expr],[guardAt noSorts e S Z yes R,bindsAt noSorts (.var .zero) N,
      bindsAt noSorts (.var (.succ .zero)) N],branchAt noSorts true g d S Z N⟩],
    computesAt noSorts h (logOp noSorts) f)

theorem read : readings (withRules logicText (part logicText.rules sites)) = .ok [clause] := by
  kernel_reflexivity

private theorem eight {α : Type} {P : α → Prop} {a b c d e f g h : α} :
    (∀ p ∈ [a,b,c,d,e,f,g,h], P p) ↔ P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ P f ∧ P g ∧ P h := by simp

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given clause σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 11)
    let f : T B Ω expr := kernel! θ (1 : Fin 11)
    let g : T B Ω expr := kernel! θ (2 : Fin 11)
    let e : T B Ω expr := kernel! θ (3 : Fin 11)
    let d : T B Ω expr := kernel! θ (4 : Fin 11)
    let N : T B Ω expr := kernel! θ (5 : Fin 11)
    let Z : T B Ω expr := kernel! θ (6 : Fin 11)
    let S : T B Ω expr := kernel! θ (7 : Fin 11)
    let R : T B Ω expr := kernel! θ (8 : Fin 11)
    let yes : T B Ω expr := kernel! θ (9 : Fin 11)
    let no : T B Ω expr := kernel! θ (10 : Fin 11)
    Goes C D hs clause σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h (test .atMost R yes no) e⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h Operation.div.term d⟩ ∧
       D ⟨Ω,hs,convert g g (signature N)⟩ ∧
       D ⟨expr::Ω,inside hs N,start f g N⟩ ∧
       D ⟨expr::Ω,inside hs N,ShortcutReading.start g Z N⟩ ∧
       D ⟨expr::expr::Ω,withAnswer hs N e S Z no R,branch false g d S Z N⟩ ∧
       D ⟨expr::expr::Ω,withAnswer hs N e S Z yes R,branch true g d S Z N⟩ →
       D ⟨Ω,hs,computesAt noSorts h (logOp noSorts) f⟩) := by
  intro h f g e d N Z S R yes no
  refine imp_congr (eight.trans
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))))))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h)
        (testAt (image σ) .atMost (written R) (written yes) (written no)) (written e)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h) (helperAt (image σ) .right) (written d)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq];rfl)
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written g) (written g)
        (signatureAt (image σ) (written N) (writtenBelow expr N) (writtenUnder [expr,expr] N))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenBelow_eq,under_two]; rfl)
  · exact .trans (b := ⟨expr::Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr N) :: FamilyFormation.below expr hs,
      enterAt (image σ) (writtenBelow expr f) (writtenBelow expr g) (writtenBelow expr N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq]; rfl)
  · exact .trans (b := ⟨expr::Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr N) :: FamilyFormation.below expr hs,
      firstAt (image σ) (writtenBelow expr g) (writtenBelow expr Z) (writtenBelow expr N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq]; rfl)
  · exact .trans (b := ⟨expr::expr::Ω,
      guardAt (image σ) (writtenUnder [expr,expr] e) (writtenUnder [expr,expr] S)
        (writtenUnder [expr,expr] Z) (writtenUnder [expr,expr] no) (writtenUnder [expr,expr] R) ::
      bindsAt (image σ) (.var .zero) (writtenUnder [expr,expr] N) ::
      bindsAt (image σ) (.var (.succ .zero)) (writtenUnder [expr,expr] N) :: twice hs,
      branchAt (image σ) false (writtenUnder [expr,expr] g) (writtenUnder [expr,expr] d)
        (writtenUnder [expr,expr] S) (writtenUnder [expr,expr] Z) (writtenUnder [expr,expr] N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),under_two,twice_eq]; rfl)
  · exact .trans (b := ⟨expr::expr::Ω,
      guardAt (image σ) (writtenUnder [expr,expr] e) (writtenUnder [expr,expr] S)
        (writtenUnder [expr,expr] Z) (writtenUnder [expr,expr] yes) (writtenUnder [expr,expr] R) ::
      bindsAt (image σ) (.var .zero) (writtenUnder [expr,expr] N) ::
      bindsAt (image σ) (.var (.succ .zero)) (writtenUnder [expr,expr] N) :: twice hs,
      branchAt (image σ) true (writtenUnder [expr,expr] g) (writtenUnder [expr,expr] d)
        (writtenUnder [expr,expr] S) (writtenUnder [expr,expr] Z) (writtenUnder [expr,expr] N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),under_two,twice_eq]; rfl)
  · exact .trans (b := computesAt (image σ) (written h) (logOp (image σ)) (written f))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

end
end HalvingsReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
