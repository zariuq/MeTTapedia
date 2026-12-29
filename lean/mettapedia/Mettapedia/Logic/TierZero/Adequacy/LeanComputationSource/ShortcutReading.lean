module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ResidueReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RelationReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IterationReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The comparison guarding a fast remainder

Both branches bind the divisor and the predecessor of the dividend.
They differ in the answer to the same order comparison. Only the
positive branch applies the general remainder function.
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

namespace ShortcutReading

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
open ResidueReading (modOp)
open AdditionReading (twice twice_eq under_two)

section
variable (τ : Parameter [] → Ty H V)
def firstAt (f Z N : T B (expr::Ω) expr) :=
  convertAt τ (appAt τ (appAt τ f Z) (.var .zero)) Z N

def guardAt (e S answer R : T B (expr::expr::Ω) expr) :=
  let v : T B (expr::expr::Ω) expr := .var (.succ .zero)
  convertAt τ (appAt τ (appAt τ e v) (appAt τ S (.var .zero))) answer R

def branchAt (big : Bool) (f g S N : T B (expr::expr::Ω) expr) :=
  let v : T B (expr::expr::Ω) expr := .var (.succ .zero)
  let x := appAt τ S (.var .zero)
  convertAt τ (appAt τ (appAt τ f x) v) (if big then appAt τ (appAt τ g x) v else x) N
end

abbrev start (f Z N : T B Ω expr) := firstAt noSorts (under f) (under Z) (under N)

abbrev branch (big : Bool) (f g S N : T B Ω expr) :=
  branchAt noSorts big (under (under f)) (under (under g)) (under (under S)) (under (under N))

abbrev withAnswer (hs : Facts Judged B Ω) (N e S answer R : T B Ω expr) :=
  guardAt noSorts (under (under e)) (under (under S)) (under (under answer)) (under (under R)) ::
    inside (inside hs N) (under N)

def sites : List Nat := evaluated% [names.idxOf "RemainderFirst"]

def clause : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("h",head),("f",expr),("g",expr),("e",expr),("N",expr),
    ("Z",expr),("S",expr),("B",expr),("T",expr),("F",expr)]
  let h {Γ} : T (unknowns E) Γ head := .op (.inr (.mk (0 : Fin 10))) .nil
  let f {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (1 : Fin 10))) .nil
  let g {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (2 : Fin 10))) .nil
  let e {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (3 : Fin 10))) .nil
  let N {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (4 : Fin 10))) .nil
  let Z {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (5 : Fin 10))) .nil
  let S {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (6 : Fin 10))) .nil
  let R {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (7 : Fin 10))) .nil
  let yes {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (8 : Fin 10))) .nil
  let no {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (9 : Fin 10))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (computesAt noSorts h (test .atMost R yes no) e),
    premise [] (computesAt noSorts h (modOp noSorts) g),
    .claim ⟨[expr],[bindsAt noSorts (.var .zero) N],firstAt noSorts f Z N⟩,
    .claim ⟨[expr,expr],[guardAt noSorts e S no R,bindsAt noSorts (.var .zero) N,
      bindsAt noSorts (.var (.succ .zero)) N],branchAt noSorts false f g S N⟩,
    .claim ⟨[expr,expr],[guardAt noSorts e S yes R,bindsAt noSorts (.var .zero) N,
      bindsAt noSorts (.var (.succ .zero)) N],branchAt noSorts true f g S N⟩],
    computesAt noSorts h (modOp noSorts) f)

theorem read : readings (withRules logicText (part logicText.rules sites)) = .ok [clause] := by
  kernel_reflexivity

private theorem six {α : Type} {P : α → Prop} {a b c d e f : α} :
    (∀ p ∈ [a,b,c,d,e,f], P p) ↔ P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ P f := by simp

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given clause σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 10)
    let f : T B Ω expr := kernel! θ (1 : Fin 10)
    let g : T B Ω expr := kernel! θ (2 : Fin 10)
    let e : T B Ω expr := kernel! θ (3 : Fin 10)
    let N : T B Ω expr := kernel! θ (4 : Fin 10)
    let Z : T B Ω expr := kernel! θ (5 : Fin 10)
    let S : T B Ω expr := kernel! θ (6 : Fin 10)
    let R : T B Ω expr := kernel! θ (7 : Fin 10)
    let yes : T B Ω expr := kernel! θ (8 : Fin 10)
    let no : T B Ω expr := kernel! θ (9 : Fin 10)
    Goes C D hs clause σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h (test .atMost R yes no) e⟩ ∧
       D ⟨Ω,hs,computesAt noSorts h Operation.mod.term g⟩ ∧
       D ⟨expr::Ω,inside hs N,start f Z N⟩ ∧
       D ⟨expr::expr::Ω,withAnswer hs N e S no R,branch false f g S N⟩ ∧
       D ⟨expr::expr::Ω,withAnswer hs N e S yes R,branch true f g S N⟩ →
       D ⟨Ω,hs,computesAt noSorts h Operation.mod.term f⟩) := by
  intro h f g e N Z S R yes no
  refine imp_congr (six.trans
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h)
        (testAt (image σ) .atMost (written R) (written yes) (written no)) (written e)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h) (modOp (image σ)) (written g)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq];rfl)
  · exact .trans (b := ⟨expr::Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr N) :: FamilyFormation.below expr hs,
      firstAt (image σ) (writtenBelow expr f) (writtenBelow expr Z) (writtenBelow expr N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenBelow_eq]; rfl)
  · exact .trans (b := ⟨expr::expr::Ω,
      guardAt (image σ) (writtenUnder [expr,expr] e) (writtenUnder [expr,expr] S)
        (writtenUnder [expr,expr] no) (writtenUnder [expr,expr] R) ::
      bindsAt (image σ) (.var .zero) (writtenUnder [expr,expr] N) ::
      bindsAt (image σ) (.var (.succ .zero)) (writtenUnder [expr,expr] N) :: twice hs,
      branchAt (image σ) false (writtenUnder [expr,expr] f) (writtenUnder [expr,expr] g)
        (writtenUnder [expr,expr] S) (writtenUnder [expr,expr] N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),under_two,twice_eq]; rfl)
  · exact .trans (b := ⟨expr::expr::Ω,
      guardAt (image σ) (writtenUnder [expr,expr] e) (writtenUnder [expr,expr] S)
        (writtenUnder [expr,expr] yes) (writtenUnder [expr,expr] R) ::
      bindsAt (image σ) (.var .zero) (writtenUnder [expr,expr] N) ::
      bindsAt (image σ) (.var (.succ .zero)) (writtenUnder [expr,expr] N) :: twice hs,
      branchAt (image σ) true (writtenUnder [expr,expr] f) (writtenUnder [expr,expr] g)
        (writtenUnder [expr,expr] S) (writtenUnder [expr,expr] N)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),under_two,twice_eq]; rfl)
  · exact .trans (b := computesAt (image σ) (written h) (modOp (image σ)) (written f))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq];rfl)

end
end ShortcutReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
