module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RelationReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Arithmetic evidence for the two comparisons

The negative answers require a strict order proof in the appropriate direction. A non-strict positive answer has a witness for the difference.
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

namespace DecisionReading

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
open Arithmetic (operation digits Statement)
open AppliedFamily (appAt)
open NumericReading (numeralsAt computesAt numeralAt appliedAt)
open Elimination (inside bindsAt)
open QuotientMembers (writtenUnder)
open AdditionReading (twice twice_eq under_two)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

open RelationReading (Relation test testAt)

inductive Apart
  | smaller | larger | above

def Apart.question : Apart → Relation
  | .smaller | .larger => .equal
  | .above => .atMost

def lessAt (τ : Parameter [] → Ty H V) (x y : T B Ω digits) : J B Ω :=
  ⟨⟨.inl (judgment% "less"),τ⟩,.cons x (.cons y .nil)⟩

def sumAt (τ : Parameter [] → Ty H V) (x y z : T B Ω digits) : J B Ω :=
  ⟨⟨.inl (judgment% "sum"),τ⟩,.cons x (.cons y (.cons z .nil))⟩

def Apart.smallerAt (u : Apart) (τ : Parameter [] → Ty H V) (x y : T B Ω digits) : J B Ω :=
  match u with
  | .smaller => lessAt τ x y
  | .larger | .above => lessAt τ y x

def sites : List Nat := evaluated%
  (["IsEqual","IsLess","IsGreater","IsAtMost","IsNotAtMost"].map names.idxOf)
abbrev Rule := ProjectionInputs.Rule sites

def equal : Rule :=
  let E := scope (names := []) [("h",head),("f",expr),("a",digits),("B",expr),("T",expr),("F",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 6))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 6))) .nil
  let a : T (unknowns E) [] digits := .op (.inr (.mk (2 : Fin 6))) .nil
  let R : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 6))) .nil
  let yes : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 6))) .nil
  let no : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 6))) .nil
  .mk [] E ([premise [] (computesAt noSorts h (test .equal R yes no) f)],
    convert (appliedAt noSorts h f a a) yes R)

def apart (u : Apart) : Rule :=
  let E := scope (names := []) [("h",head),("f",expr),("a",digits),("b",digits),("B",expr),("T",expr),("F",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 7))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 7))) .nil
  let a : T (unknowns E) [] digits := .op (.inr (.mk (2 : Fin 7))) .nil
  let b : T (unknowns E) [] digits := .op (.inr (.mk (3 : Fin 7))) .nil
  let R : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 7))) .nil
  let yes : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 7))) .nil
  let no : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 7))) .nil
  .mk [] E ([premise [] (computesAt noSorts h (test u.question R yes no) f),
    premise [] (u.smallerAt noSorts a b)],convert (appliedAt noSorts h f a b) no R)

def le : Rule :=
  let E := scope (names := []) [("h",head),("f",expr),("a",digits),("b",digits),("d",digits),("B",expr),("T",expr),("F",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 8))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 8))) .nil
  let a : T (unknowns E) [] digits := .op (.inr (.mk (2 : Fin 8))) .nil
  let b : T (unknowns E) [] digits := .op (.inr (.mk (3 : Fin 8))) .nil
  let d : T (unknowns E) [] digits := .op (.inr (.mk (4 : Fin 8))) .nil
  let R : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 8))) .nil
  let yes : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 8))) .nil
  let no : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 8))) .nil
  .mk [] E ([premise [] (computesAt noSorts h (test .atMost R yes no) f),
    premise [] (sumAt noSorts a d b)],convert (appliedAt noSorts h f a b) yes R)

theorem read :
    readings (withRules logicText (part logicText.rules sites)) =
      .ok [equal,apart .smaller,apart .larger,le,apart .above] := by
  kernel_reflexivity

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem use_equal (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given equal σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 6)
    let f : T B Ω expr := kernel! θ (1 : Fin 6)
    let a : T B Ω digits := kernel! θ (2 : Fin 6)
    let R : T B Ω expr := kernel! θ (3 : Fin 6)
    let yes : T B Ω expr := kernel! θ (4 : Fin 6)
    let no : T B Ω expr := kernel! θ (5 : Fin 6)
    Goes C D hs equal σ θ ↔
      (D ⟨Ω,hs,computesAt noSorts h (test .equal R yes no) f⟩ →
        D ⟨Ω,hs,convert (appliedAt noSorts h f a a) yes R⟩) := by
  intro h f a R yes no
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h)
      (testAt (image σ) .equal (written R) (written yes) (written no)) (written f)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := convertAt (image σ)
      (appliedAt (image σ) (written h) (written f) (written a) (written a)) (written yes) (written R))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem use_apart (u : Apart) (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given (apart u) σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 7)
    let f : T B Ω expr := kernel! θ (1 : Fin 7)
    let a : T B Ω digits := kernel! θ (2 : Fin 7)
    let b : T B Ω digits := kernel! θ (3 : Fin 7)
    let R : T B Ω expr := kernel! θ (4 : Fin 7)
    let yes : T B Ω expr := kernel! θ (5 : Fin 7)
    let no : T B Ω expr := kernel! θ (6 : Fin 7)
    Goes C D hs (apart u) σ θ ↔
      (D ⟨Ω,hs,computesAt noSorts h (test u.question R yes no) f⟩ ∧
        D ⟨Ω,hs,u.smallerAt noSorts a b⟩ →
        D ⟨Ω,hs,convert (appliedAt noSorts h f a b) no R⟩) := by
  intro h f a b R yes no
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h)
      (testAt (image σ) u.question (written R) (written yes) (written no)) (written f)⟩)
      (by cases u <;> kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,u.smallerAt (image σ) (written a) (written b)⟩)
      (by cases u <;> kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := convertAt (image σ)
      (appliedAt (image σ) (written h) (written f) (written a) (written b)) (written no) (written R))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem use_le (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given le σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 8)
    let f : T B Ω expr := kernel! θ (1 : Fin 8)
    let a : T B Ω digits := kernel! θ (2 : Fin 8)
    let b : T B Ω digits := kernel! θ (3 : Fin 8)
    let d : T B Ω digits := kernel! θ (4 : Fin 8)
    let R : T B Ω expr := kernel! θ (5 : Fin 8)
    let yes : T B Ω expr := kernel! θ (6 : Fin 8)
    let no : T B Ω expr := kernel! θ (7 : Fin 8)
    Goes C D hs le σ θ ↔
      (D ⟨Ω,hs,computesAt noSorts h (test .atMost R yes no) f⟩ ∧
        D ⟨Ω,hs,sumAt noSorts a d b⟩ →
        D ⟨Ω,hs,convert (appliedAt noSorts h f a b) yes R⟩) := by
  intro h f a b d R yes no
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h)
      (testAt (image σ) .atMost (written R) (written yes) (written no)) (written f)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,sumAt (image σ) (written a) (written d) (written b)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := convertAt (image σ)
      (appliedAt (image σ) (written h) (written f) (written a) (written b)) (written yes) (written R))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

private def six {P : Fin 6 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) (f : P 5) : ∀ i, P i := fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f

private def seven {P : Fin 7 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) (f : P 5) (g : P 6) : ∀ i, P i :=
  fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g

private def eight {P : Fin 8 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) (f : P 5) (g : P 6) (h : P 7) : ∀ i, P i :=
  fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | 7 => h

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    {h : T B Ω head} {f R yes no : T B Ω expr} {a b d : T B Ω digits}

theorem same (law : From A ⟨Ω,hs,computesAt noSorts h (test .equal R yes no) f⟩)
    (a : T B Ω digits) : From A ⟨Ω,hs,convert (appliedAt noSorts h f a a) yes R⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From A) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I equal List.mem_cons_self
  exact (use_equal hs noSorts (six (kernel! h) (kernel! f) (kernel! a)
    (kernel! R) (kernel! yes) (kernel! no))).mp (hold _ _ _ hs) law

theorem different (u : Apart) (law : From A ⟨Ω,hs,computesAt noSorts h (test u.question R yes no) f⟩)
    (smaller : From A ⟨Ω,hs,u.smallerAt noSorts a b⟩) :
    From A ⟨Ω,hs,convert (appliedAt noSorts h f a b) no R⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have within : apart u ∈ [equal,apart .smaller,apart .larger,le,apart .above] := by cases u <;> simp
  have hold := LocalBinding.included (D := From A) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I (apart u) within
  exact (use_apart u hs noSorts (seven (kernel! h) (kernel! f) (kernel! a) (kernel! b)
    (kernel! R) (kernel! yes) (kernel! no))).mp (hold _ _ _ hs) ⟨law,smaller⟩

theorem at_most (law : From A ⟨Ω,hs,computesAt noSorts h (test .atMost R yes no) f⟩)
    (diff : From A ⟨Ω,hs,sumAt noSorts a d b⟩) :
    From A ⟨Ω,hs,convert (appliedAt noSorts h f a b) yes R⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From A) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I le (by simp)
  exact (use_le hs noSorts (eight (kernel! h) (kernel! f) (kernel! a) (kernel! b) (kernel! d)
    (kernel! R) (kernel! yes) (kernel! no))).mp (hold _ _ _ hs) ⟨law,diff⟩

end

end DecisionReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
