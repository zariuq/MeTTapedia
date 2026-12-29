module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PredecessorReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumeralSteps
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Predecessor and addition at arbitrary arguments

The predecessor clauses require a digit judgement. Addition at
zero and at a successor uses typed arguments directly. In the zero
clause the first argument need only be convertible to the answer.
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

namespace ArithmeticUse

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
open Arithmetic (digits operation givesJudgment)
open AppliedFamily (appAt)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

open NumericReading (numeralsAt numeralAt computesAt)
open NumeralSteps (firstAt nextAt)
open PredecessorReading (predAt)
open AdditionReading (addAt)

section
variable (τ : Parameter [] → Ty H V)
def priorAt (h : T B Ω head) (f : T B Ω expr) (n m : T B Ω digits) (N : T B Ω expr) :=
  convertAt τ (appAt τ f (numeralAt τ h m)) (numeralAt τ h n) N

def plusZeroAt (f x y z N : T B Ω expr) :=
  convertAt τ (appAt τ (appAt τ f x) z) y N

def plusNextAt (f x y s N : T B Ω expr) :=
  convertAt τ (appAt τ (appAt τ f x) (appAt τ s y)) (appAt τ s (appAt τ (appAt τ f x) y)) N
end

def predecessors : List Nat := evaluated% (["Precedes","PrecedesZero"].map names.idxOf)
def additions : List Nat := evaluated% (["PlusZero","PlusNext"].map names.idxOf)

def prior : ProjectionInputs.Rule predecessors :=
  let E := scope (names := []) [("h",head),("f",expr),("n",digits),("m",digits),("N",expr),("Z",expr),("S",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 7))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 7))) .nil
  let n : T (unknowns E) [] digits := .op (.inr (.mk (2 : Fin 7))) .nil
  let m : T (unknowns E) [] digits := .op (.inr (.mk (3 : Fin 7))) .nil
  let N : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 7))) .nil
  let Z : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 7))) .nil
  let S : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 7))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (computesAt noSorts h (predAt noSorts) f),
    premise [] (nextAt noSorts n m)],
    priorAt noSorts h f n m N)

def initial : ProjectionInputs.Rule predecessors :=
  let E := scope (names := []) [("h",head),("f",expr),("N",expr),("Z",expr),("S",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 5))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 5))) .nil
  let N : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 5))) .nil
  let Z : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 5))) .nil
  let S : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (computesAt noSorts h (predAt noSorts) f)],
    priorAt noSorts h f (firstAt noSorts) (firstAt noSorts) N)

def plusZero : ProjectionInputs.Rule additions :=
  let E := scope (names := []) [("h",head),("f",expr),("x",expr),("y",expr),("N",expr),("Z",expr),("S",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 7))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 7))) .nil
  let x : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 7))) .nil
  let y : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 7))) .nil
  let N : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 7))) .nil
  let Z : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 7))) .nil
  let S : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 7))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (computesAt noSorts h (addAt noSorts) f),
    premise [] (convert x y N)],
    plusZeroAt noSorts f x y Z N)

def plusNext : ProjectionInputs.Rule additions :=
  let E := scope (names := []) [("h",head),("f",expr),("x",expr),("y",expr),("N",expr),("Z",expr),("S",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 7))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 7))) .nil
  let x : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 7))) .nil
  let y : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 7))) .nil
  let N : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 7))) .nil
  let Z : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 7))) .nil
  let S : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 7))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (computesAt noSorts h (addAt noSorts) f),
    premise [] (convert x x N),
    premise [] (convert y y N)],
    plusNextAt noSorts f x y S N)

theorem read_predecessors :
    readings (withRules logicText (part logicText.rules predecessors)) = .ok [prior,initial] := by
  kernel_reflexivity

theorem read_additions :
    readings (withRules logicText (part logicText.rules additions)) = .ok [plusZero,plusNext] := by
  kernel_reflexivity

private theorem four_claims {α : Type} {P : α → Prop} {a b c d : α} :
    (∀ p ∈ [a,b,c,d], P p) ↔ P a ∧ P b ∧ P c ∧ P d := by simp

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem prior_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given prior σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 7)
    let f : T B Ω expr := kernel! θ (1 : Fin 7)
    let n : T B Ω digits := kernel! θ (2 : Fin 7)
    let m : T B Ω digits := kernel! θ (3 : Fin 7)
    let N : T B Ω expr := kernel! θ (4 : Fin 7)
    let Z : T B Ω expr := kernel! θ (5 : Fin 7)
    let S : T B Ω expr := kernel! θ (6 : Fin 7)
    Goes C D hs prior σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h (predAt noSorts) f⟩ ∧
       D ⟨Ω,hs,nextAt noSorts n m⟩ →
       D ⟨Ω,hs,priorAt noSorts h f n m N⟩) := by
  intro h f n m N Z S
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,
        numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,
        computesAt (image σ) (written h) (predAt (image σ)) (written f)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,
        nextAt (image σ) (written n) (written m)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := priorAt (image σ) (written h) (written f) (written n) (written m) (written N))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem initial_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given initial σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 5)
    let f : T B Ω expr := kernel! θ (1 : Fin 5)
    let N : T B Ω expr := kernel! θ (2 : Fin 5)
    let Z : T B Ω expr := kernel! θ (3 : Fin 5)
    let S : T B Ω expr := kernel! θ (4 : Fin 5)
    Goes C D hs initial σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h (predAt noSorts) f⟩ →
       D ⟨Ω,hs,priorAt noSorts h f (firstAt noSorts) (firstAt noSorts) N⟩) := by
  intro h f N Z S
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,
        numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,
        computesAt (image σ) (written h) (predAt (image σ)) (written f)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := priorAt (image σ) (written h) (written f) (firstAt (image σ)) (firstAt (image σ)) (written N))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem plusZero_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given plusZero σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 7)
    let f : T B Ω expr := kernel! θ (1 : Fin 7)
    let x : T B Ω expr := kernel! θ (2 : Fin 7)
    let y : T B Ω expr := kernel! θ (3 : Fin 7)
    let N : T B Ω expr := kernel! θ (4 : Fin 7)
    let Z : T B Ω expr := kernel! θ (5 : Fin 7)
    let S : T B Ω expr := kernel! θ (6 : Fin 7)
    Goes C D hs plusZero σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h (addAt noSorts) f⟩ ∧
       D ⟨Ω,hs,convert x y N⟩ →
       D ⟨Ω,hs,plusZeroAt noSorts f x y Z N⟩) := by
  intro h f x y N Z S
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,
        numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,
        computesAt (image σ) (written h) (addAt (image σ)) (written f)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,
        convertAt (image σ) (written x) (written y) (written N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := plusZeroAt (image σ) (written f) (written x) (written y) (written Z) (written N))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem plusNext_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given plusNext σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 7)
    let f : T B Ω expr := kernel! θ (1 : Fin 7)
    let x : T B Ω expr := kernel! θ (2 : Fin 7)
    let y : T B Ω expr := kernel! θ (3 : Fin 7)
    let N : T B Ω expr := kernel! θ (4 : Fin 7)
    let Z : T B Ω expr := kernel! θ (5 : Fin 7)
    let S : T B Ω expr := kernel! θ (6 : Fin 7)
    Goes C D hs plusNext σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h (addAt noSorts) f⟩ ∧
       D ⟨Ω,hs,convert x x N⟩ ∧
       D ⟨Ω,hs,convert y y N⟩ →
       D ⟨Ω,hs,plusNextAt noSorts f x y S N⟩) := by
  intro h f x y N Z S
  refine imp_congr (four_claims.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_)))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,
        numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,
        computesAt (image σ) (written h) (addAt (image σ)) (written f)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,
        convertAt (image σ) (written x) (written x) (written N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,
        convertAt (image σ) (written y) (written y) (written N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := plusNextAt (image σ) (written f) (written x) (written y) (written S) (written N))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

end
end ArithmeticUse
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
