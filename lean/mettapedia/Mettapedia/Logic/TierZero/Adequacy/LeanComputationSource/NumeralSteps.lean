module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericImport
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Reading a literal at zero and at successor

One source inference exposes zero. The other requires a separate proof of the successor relation on digits.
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

namespace NumeralSteps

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
open Arithmetic (digits Statement zeroTerm)
open AppliedFamily (appAt)
open NumericReading (numeralsAt numeralAt)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

def firstAt (τ : Parameter [] → Ty H V) : T B Ω digits :=
  .op (.inl ⟨.declared ⟨.inl (operation% "Zero"),τ⟩,rfl⟩) .nil

def nextAt (τ : Parameter [] → Ty H V) (x y : T B Ω digits) : J B Ω :=
  ⟨⟨.inl (judgment% "next"),τ⟩,.cons x (.cons y .nil)⟩

def sites : List Nat := evaluated% (["NumberZero","NumberNext"].map names.idxOf)
abbrev Rule := ProjectionInputs.Rule sites

def base : Rule :=
  let E := scope (names := []) [("h",head),("N",expr),("Z",expr),("S",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 4))) .nil
  let N : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 4))) .nil
  let Z : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 4))) .nil
  let S : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 4))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S)],
    convert (numeralAt noSorts h zeroTerm) Z N)

def step : Rule :=
  let E := scope (names := []) [("h",head),("n",digits),("m",digits),("N",expr),("Z",expr),("S",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 6))) .nil
  let n : T (unknowns E) [] digits := .op (.inr (.mk (1 : Fin 6))) .nil
  let m : T (unknowns E) [] digits := .op (.inr (.mk (2 : Fin 6))) .nil
  let N : T (unknowns E) [] expr := .op (.inr (.mk (3 : Fin 6))) .nil
  let Z : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 6))) .nil
  let S : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 6))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),premise [] (nextAt noSorts n m)],
    convert (numeralAt noSorts h m) (appAt noSorts S (numeralAt noSorts h n)) N)

theorem read :
    readings (withRules logicText (part logicText.rules sites)) = .ok [base,step] := by
  kernel_reflexivity

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem first_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given base σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 4)
    let N : T B Ω expr := kernel! θ (1 : Fin 4)
    let Z : T B Ω expr := kernel! θ (2 : Fin 4)
    let S : T B Ω expr := kernel! θ (3 : Fin 4)
    Goes C D hs base σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ → D ⟨Ω,hs,convert (numeralAt noSorts h zeroTerm) Z N⟩) := by
  intro h N Z S
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := convertAt (image σ)
      (numeralAt (image σ) (written h) (firstAt (image σ))) (written Z) (written N))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq]; rfl)

theorem next_use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given step σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 6)
    let n : T B Ω digits := kernel! θ (1 : Fin 6)
    let m : T B Ω digits := kernel! θ (2 : Fin 6)
    let N : T B Ω expr := kernel! θ (3 : Fin 6)
    let Z : T B Ω expr := kernel! θ (4 : Fin 6)
    let S : T B Ω expr := kernel! θ (5 : Fin 6)
    Goes C D hs step σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧ D ⟨Ω,hs,nextAt noSorts n m⟩ →
        D ⟨Ω,hs,convert (numeralAt noSorts h m) (appAt noSorts S (numeralAt noSorts h n)) N⟩) := by
  intro h n m N Z S
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,nextAt (image σ) (written n) (written m)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := convertAt (image σ) (numeralAt (image σ) (written h) (written m))
      (appAt (image σ) (written S) (numeralAt (image σ) (written h) (written n))) (written N))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

private def six {P : Fin 6 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4)
    (f : P 5) : ∀ i, P i := fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f

theorem expose {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    {h : T B Ω head} {N Z S : T B Ω expr}
    (family : From A ⟨Ω,hs,numeralsAt noSorts h N Z S⟩) :
    From A ⟨Ω,hs,convert (numeralAt noSorts h zeroTerm) Z N⟩ ∧
    ∀ n m, From A ⟨Ω,hs,nextAt noSorts n m⟩ →
      From A ⟨Ω,hs,convert (numeralAt noSorts h m) (appAt noSorts S (numeralAt noSorts h n)) N⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From A) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I
  constructor
  · exact (first_use hs noSorts (four (kernel! h) (kernel! N) (kernel! Z) (kernel! S))).mp
      (hold base List.mem_cons_self _ _ _ hs) family
  · intro n m more
    exact (next_use hs noSorts (six (kernel! h) (kernel! n) (kernel! m) (kernel! N) (kernel! Z) (kernel! S))).mp
      (hold step (List.mem_cons_of_mem _ List.mem_cons_self) _ _ _ hs) ⟨family,more⟩

end

end NumeralSteps
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
