module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ApplicationJudgment
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursiveOccurrences
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Discharging an open comparison in the source logic

A variable lookup cannot be replaced by a lookup of a compound term. Abstraction and application close the open comparison before beta discharges the variable on both sides.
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

namespace BinderDischarge

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open GuardedPremises (Query Facts)
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (objects)
open AppliedFamily (appAt field)
open UnseenValues (convert convertAt sortAt)
open Elimination (inside bindsAt)
open RecursiveOccurrences (lamAt)
open ContainerInstance (substitute)
open Introductions (Predicate)

def sites : List Nat := evaluated% (["Symm","Trans","Lam","Beta"].map names.idxOf)
abbrev Rule := ProjectionInputs.Rule sites

noncomputable section

def reverseRule : Rule :=
  let E := scope (names := []) [("a",expr),("b",expr),("T",expr)]
  let a : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 3))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 3))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 3))) .nil
  .mk [] E ([premise [] (convert a b t)],convert b a t)

def composeRule : Rule :=
  let E := scope (names := []) [("a",expr),("b",expr),("c",expr),("T",expr)]
  let a : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 4))) .nil
  let b : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let c : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 4))) .nil
  let t : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] (convert a b t),premise [] (convert b c t)],convert a c t)

def abstractRule : Rule :=
  let E := scope (names := []) [("A",expr),("C",expr),("u",level),("b",.arrow expr expr),
      ("d",.arrow expr expr),("B",.arrow expr expr)]
    [("b",1),("d",1),("B",1),("b",1),("d",1),("B",1),
      ("A",0),("C",0),("u",0),("b",0),("d",0),("B",0)]
  let a {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (0 : Fin 6))) .nil
  let c : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 6))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 6))) .nil
  let b : T (unknowns E) [expr] expr := .op (.inr (.mk (3 : Fin 6))) (.cons (.var .zero) .nil)
  let d : T (unknowns E) [expr] expr := .op (.inr (.mk (4 : Fin 6))) (.cons (.var .zero) .nil)
  let t : T (unknowns E) [expr] expr := .op (.inr (.mk (5 : Fin 6))) (.cons (.var .zero) .nil)
  .mk [] E ([premise [] (convert a c (sortAt noSorts u)),
    .claim ⟨[expr],[bindsAt noSorts (.var .zero) a],convert b d t⟩],
    convert (lamAt noSorts a b) (lamAt noSorts c d) (field a t))

def betaRule : Rule :=
  let E := scope (names := []) [("A",expr),("e",.arrow expr expr),("B",.arrow expr expr),("a",expr)]
    [("e",1),("e",1),("B",1),("e",1),("e",1),("B",1),("A",0),("e",0),("B",0),("a",0)]
  let A {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (0 : Fin 4))) .nil
  let e {Γ} (x : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (1 : Fin 4))) (.cons x .nil)
  let t {Γ} (x : T (unknowns E) Γ expr) : T (unknowns E) Γ expr :=
    .op (.inr (.mk (2 : Fin 4))) (.cons x .nil)
  let a : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 4))) .nil
  let x : T (unknowns E) [expr] expr := .var .zero
  .mk [] E ([.claim ⟨[expr],[bindsAt noSorts x A],convert (e x) (e x) (t x)⟩,
    premise [] (convert a a A)],convert (appAt noSorts (lamAt noSorts A (e x)) a) (e a) (t a))

theorem read : readings (withRules logicText (part logicText.rules sites)) =
    .ok [reverseRule,composeRule,abstractRule,betaRule] := by kernel_reflexivity

end


variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {C : GuardedPremises.Interpretation B} {D : Predicate B}

section
variable (hs : Facts Judged B Γ) (σ : Parameter [] → Ty H V)

theorem reverse_use (θ : Given reverseRule σ B Γ) :
    let a : T B Γ expr := kernel! θ (0 : Fin 3)
    let b : T B Γ expr := kernel! θ (1 : Fin 3)
    let t : T B Γ expr := kernel! θ (2 : Fin 3)
    Goes C D hs reverseRule σ θ ↔
      (D ⟨Γ,hs,convert a b t⟩ → D ⟨Γ,hs,convert b a t⟩) := by
  intro a b t
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written a) (written b) (written t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := convertAt (image σ) (written b) (written a) (written t))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem compose_use (θ : Given composeRule σ B Γ) :
    let a : T B Γ expr := kernel! θ (0 : Fin 4)
    let b : T B Γ expr := kernel! θ (1 : Fin 4)
    let c : T B Γ expr := kernel! θ (2 : Fin 4)
    let t : T B Γ expr := kernel! θ (3 : Fin 4)
    Goes C D hs composeRule σ θ ↔
      (D ⟨Γ,hs,convert a b t⟩ ∧ D ⟨Γ,hs,convert b c t⟩ → D ⟨Γ,hs,convert a c t⟩) := by
  intro a b c t
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written a) (written b) (written t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written b) (written c) (written t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := convertAt (image σ) (written a) (written c) (written t))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem abstract_use (θ : Given abstractRule σ B Γ) :
    let a : T B Γ expr := kernel! θ (0 : Fin 6)
    let c : T B Γ expr := kernel! θ (1 : Fin 6)
    let u : T B Γ level := kernel! θ (2 : Fin 6)
    let b : T B (expr::Γ) expr := kernel! θ (3 : Fin 6)
    let d : T B (expr::Γ) expr := kernel! θ (4 : Fin 6)
    let t : T B (expr::Γ) expr := kernel! θ (5 : Fin 6)
    Goes C D hs abstractRule σ θ ↔
      (D ⟨Γ,hs,convert a c (sortAt noSorts u)⟩ ∧ D ⟨expr::Γ,inside hs a,convert b d t⟩ →
        D ⟨Γ,hs,convert (lamAt noSorts a b) (lamAt noSorts c d) (field a t)⟩) := by
  intro a c u b d t
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written a) (written c)
      (sortAt (image σ) (written u))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨expr::Γ,
      bindsAt (image σ) (.var .zero) (writtenBelow expr a) :: FamilyFormation.below expr hs,
      convertAt (image σ) (writtenAtVar b) (writtenAtVar d) (writtenAtVar t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := convertAt (image σ)
      (lamAt (image σ) (written a) (writtenAtVar b))
      (lamAt (image σ) (written c) (writtenAtVar d))
      (Returned.fieldAt (image σ) (written a) (writtenAtVar t)))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq]; rfl)

theorem beta_use (θ : Given betaRule σ B Γ) :
    let A : T B Γ expr := kernel! θ (0 : Fin 4)
    let e : T B (expr::Γ) expr := kernel! θ (1 : Fin 4)
    let t : T B (expr::Γ) expr := kernel! θ (2 : Fin 4)
    let a : T B Γ expr := kernel! θ (3 : Fin 4)
    Goes C D hs betaRule σ θ ↔
      (D ⟨expr::Γ,inside hs A,convert e e t⟩ ∧ D ⟨Γ,hs,convert a a A⟩ →
        D ⟨Γ,hs,convert (appAt noSorts (lamAt noSorts A e) a) (substitute e a) (substitute t a)⟩) := by
  intro A e t a
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨expr::Γ,
      bindsAt (image σ) (.var .zero) (writtenBelow expr A) :: FamilyFormation.below expr hs,
      convertAt (image σ) (writtenAtVar e) (writtenAtVar e) (writtenAtVar t)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq]; rfl)
  · exact .trans (b := ⟨Γ,writtenHyps hs,convertAt (image σ) (written a) (written a) (written A)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := convertAt (image σ)
      (appAt (image σ) (lamAt (image σ) (written A) (writtenAtVar e)) (written a))
      (writtenAt (written a) e) (writtenAt (written a) t))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq,writtenAtVar_eq,writtenAt_eq])
end


variable (closed : (pageOf logicText).Closed B D) {hs : Facts Judged B Γ}
    {x y z a c A A' t : T B Γ expr} {b d U : T B (expr::Γ) expr} {u : T B Γ level}

include closed

theorem reverse (h : D ⟨Γ,hs,convert x y t⟩) : D ⟨Γ,hs,convert y x t⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have yes := LocalBinding.included read (by kernel_reflexivity) closed I reverseRule List.mem_cons_self
  exact (reverse_use hs noSorts (three (kernel! x) (kernel! y) (kernel! t))).mp (yes _ _ _ hs) h

theorem compose (left : D ⟨Γ,hs,convert x y t⟩) (right : D ⟨Γ,hs,convert y z t⟩) :
    D ⟨Γ,hs,convert x z t⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have yes := LocalBinding.included read (by kernel_reflexivity) closed I composeRule
    (List.mem_cons_of_mem _ List.mem_cons_self)
  exact (compose_use hs noSorts (four (kernel! x) (kernel! y) (kernel! z) (kernel! t))).mp
    (yes _ _ _ hs) ⟨left,right⟩

theorem abstracted (dom : D ⟨Γ,hs,convert A A' (sortAt noSorts u)⟩)
    (body : D ⟨expr::Γ,inside hs A,convert b d U⟩) :
    D ⟨Γ,hs,convert (lamAt noSorts A b) (lamAt noSorts A' d) (field A U)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have yes := LocalBinding.included read (by kernel_reflexivity) closed I abstractRule
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let θ : Given abstractRule noSorts B Γ := fun (i : Fin 6) => match i with
    | 0 => kernel! A
    | 1 => kernel! A'
    | 2 => kernel! u
    | 3 => kernel! b
    | 4 => kernel! d
    | 5 => kernel! U
  exact (abstract_use hs noSorts θ).mp (yes _ _ _ hs) ⟨dom,body⟩

theorem beta (body : D ⟨expr::Γ,inside hs A,convert b b U⟩) (arg : D ⟨Γ,hs,convert a a A⟩) :
    D ⟨Γ,hs,convert (appAt noSorts (lamAt noSorts A b) a) (substitute b a) (substitute U a)⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have yes := LocalBinding.included read (by kernel_reflexivity) closed I betaRule
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  exact (beta_use hs noSorts (four (kernel! A) (kernel! b) (kernel! U) (kernel! a))).mp
    (yes _ _ _ hs) ⟨body,arg⟩

/-- For typing alone the beta clause suffices. -/
theorem typed (body : D ⟨expr::Γ,inside hs A,convert b b U⟩) (arg : D ⟨Γ,hs,convert a a A⟩) :
    D ⟨Γ,hs,convert (substitute b a) (substitute b a) (substitute U a)⟩ :=
  let step := beta closed body arg
  compose closed (reverse closed step) step

/-- The cut is admissible even for comparisons that were obtained
using extra issued declarations in the surrounding logic. -/
theorem cut (dom : D ⟨Γ,hs,convert A A (sortAt noSorts u)⟩)
    (body : D ⟨expr::Γ,inside hs A,convert b d U⟩) (arg : D ⟨Γ,hs,convert a a A⟩) :
    D ⟨Γ,hs,convert (substitute b a) (substitute d a) (substitute U a)⟩ := by
  have rev := reverse closed body
  have left := beta closed (compose closed body rev) arg
  have right := beta closed (compose closed rev body) arg
  exact compose closed (reverse closed left) (compose closed
    (ApplicationJudgment.derive closed (abstracted closed dom body) arg) right)

/-- When the two contributors supplied different witnesses, the beta
step on the right has its own result type. It must first be transported
to the result type on the left. -/
theorem along {v : T B Γ level} (dom : D ⟨Γ,hs,convert A A (sortAt noSorts u)⟩)
    (body : D ⟨expr::Γ,inside hs A,convert b d U⟩) (args : D ⟨Γ,hs,convert a c A⟩)
    (types : D ⟨Γ,hs,convert (substitute U a) (substitute U c) (sortAt noSorts v)⟩) :
    D ⟨Γ,hs,convert (substitute b a) (substitute d c) (substitute U a)⟩ := by
  have rev := reverse closed body
  have back := reverse closed args
  have left := beta closed (compose closed body rev) (compose closed args back)
  have right := beta closed (compose closed rev body) (compose closed back args)
  exact compose closed (reverse closed left) (compose closed
    (ApplicationJudgment.derive closed (abstracted closed dom body) args)
    (FieldSorting.change_type closed (reverse closed types) right))

/-- Comparison of the instantiated types follows by the same construction
one universe up. The sort itself ignores the witness. -/
theorem congruence {v : T B Γ level} (dom : D ⟨Γ,hs,convert A A (sortAt noSorts u)⟩)
    (family : D ⟨expr::Γ,inside hs A,convert U U (under (sortAt noSorts v))⟩)
    (body : D ⟨expr::Γ,inside hs A,convert b d U⟩) (args : D ⟨Γ,hs,convert a c A⟩) :
    D ⟨Γ,hs,convert (substitute b a) (substitute d c) (substitute U a)⟩ := by
  have drop (x : T B Γ expr) : substitute (under (sortAt noSorts v)) x = sortAt noSorts v :=
    inst_weaken (S := ParametricSource.ParameterTerms Terms B) _ _
  have back := reverse closed args
  have left := beta closed family (compose closed args back)
  have right := beta closed family (compose closed back args)
  have middle := ApplicationJudgment.derive closed (abstracted closed dom family) args
  rw [drop] at left right middle
  exact along closed dom body args
    (compose closed (reverse closed left) (compose closed middle right))

end BinderDischarge
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
