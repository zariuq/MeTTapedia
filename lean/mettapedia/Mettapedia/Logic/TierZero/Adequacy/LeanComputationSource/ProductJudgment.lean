module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldFormation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionInputs
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldSorting
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Introducing dependent products in the source logic

The second comparison uses the fresh variable at the first domain. The two bodies retain their native binding argument.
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

namespace ProductJudgment

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open GuardedPremises (Query Facts unit empty)
open Mettapedia.GSLT.LanguageDef
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open scoped UnseenValues
open ParametricSource (objects)
open Ordinary (From)
open Elimination (inside bindsAt)
open AppliedFamily (field)
open UnseenValues (convert convertAt sortAt sameLevel)

def sites : List Nat := evaluated% [names.idxOf "Pi"]
abbrev sourceRules : List (Scheme H ParametricDecode.Rule) := part logicText.rules sites
abbrev Rule := Reading (withRules logicText sourceRules)

noncomputable section

def product : Rule :=
  let E := scope (names := []) [("A",expr),("C",expr),("u",level),("v",level),
    ("b",.arrow expr expr),("d",.arrow expr expr)]
    [("b",1),("d",1),("b",1),("d",1),("A",0),("C",0),("u",0),("v",0),("b",0),("d",0)]
  let a {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (0 : Fin 6))) .nil
  let c : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 6))) .nil
  let u : T (unknowns E) [] level := .op (.inr (.mk (2 : Fin 6))) .nil
  let v {Γ} : T (unknowns E) Γ level := .op (.inr (.mk (3 : Fin 6))) .nil
  let b : T (unknowns E) [expr] expr := .op (.inr (.mk (4 : Fin 6))) (.cons (.var .zero) .nil)
  let d : T (unknowns E) [expr] expr := .op (.inr (.mk (5 : Fin 6))) (.cons (.var .zero) .nil)
  .mk [] E ([premise [] (convert a c (sortAt noSorts u)),
    .claim ⟨[expr],[bindsAt noSorts (.var .zero) a],convert b d (sortAt noSorts v)⟩],
    convert (field a b) (field c d) (sortAt noSorts (ProjectionInputs.productAt noSorts u v)))

theorem read : readings (withRules logicText sourceRules) = .ok [product] := by kernel_reflexivity

theorem present : [product] = (part (found logicText) sites).map (·.within sourceRules) := by
  have within : ∀ i ∈ sites, i < logicText.rules.length := by
    have result : sites.all (Nat.blt · logicText.rules.length) = true := by kernel_reflexivity
    exact fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp result i mem)
  exact Except.ok.inj (read.symm.trans (readings_part logic_coded.1 within))

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)}
    {Ω : List (Ty H V)} {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

theorem use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given product σ B Ω) :
    let a : T B Ω expr := kernel! θ (0 : Fin 6)
    let c : T B Ω expr := kernel! θ (1 : Fin 6)
    let u : T B Ω level := kernel! θ (2 : Fin 6)
    let v : T B Ω level := kernel! θ (3 : Fin 6)
    let b : T B (expr::Ω) expr := kernel! θ (4 : Fin 6)
    let d : T B (expr::Ω) expr := kernel! θ (5 : Fin 6)
    Goes C D hs product σ θ ↔
      (D ⟨Ω,hs,convert a c (sortAt noSorts u)⟩ ∧
        D ⟨expr::Ω,inside hs a,convert b d (sortAt noSorts (under v))⟩ →
        D ⟨Ω,hs,convert (field a b) (field c d) (sortAt noSorts (ProjectionInputs.productAt noSorts u v))⟩) := by
  intro a c u v b d
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_)
    (premise_strict σ θ hs _ ?_))) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,convertAt (image σ) (written a) (written c)
      (sortAt (image σ) (written u))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenHyps_eq,written_eq,written_eq,written_eq])
  · exact .trans (b := ⟨expr::Ω,
      bindsAt (image σ) (.var .zero) (writtenBelow expr a) :: FamilyFormation.below expr hs,
      convertAt (image σ) (writtenAtVar b) (writtenAtVar d) (sortAt (image σ) (writtenBelow expr v))⟩)
      (by kernel_rfl) (by rw [sorts_none (image σ),writtenBelow_eq,writtenAtVar_eq,writtenAtVar_eq,
        writtenBelow_eq]; rfl)
  · exact .trans (b := convertAt (image σ)
      (Returned.fieldAt (image σ) (written a) (writtenAtVar b))
      (Returned.fieldAt (image σ) (written c) (writtenAtVar d))
      (sortAt (image σ) (ProjectionInputs.productAt (image σ) (written u) (written v))))
      (by kernel_rfl) (by rw [sorts_none (image σ),written_eq,writtenAtVar_eq,written_eq,
        writtenAtVar_eq,written_eq,written_eq]; rfl)

private def six {P : Fin 6 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4) (f : P 5) :
    ∀ i, P i := fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f

theorem derive (closed : (pageOf logicText).Closed B D) {hs : Facts Judged B Ω}
    {a c : T B Ω expr} {b d : T B (expr::Ω) expr} {u v : T B Ω level}
    (dom : D ⟨Ω,hs,convert a c (sortAt noSorts u)⟩)
    (cod : D ⟨expr::Ω,inside hs a,convert b d (sortAt noSorts (under v))⟩) :
    D ⟨Ω,hs,convert (field a b) (field c d) (sortAt noSorts (ProjectionInputs.productAt noSorts u v))⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have all := ((closed_iff_readings (readings_found logic_coded.1) B I D).mp ((closedOf_split _ I
    (ofClaims_of_fits fits_logic) D).mp (((pageOf logicText).closed_logic B I D).mpr closed))).2
  have holds : ∀ j ∈ [product], j.Holds B I D := by
    rw [present,List.forall_mem_map]
    exact fun j m => all j (mem_of_part m)
  exact (use hs noSorts (six (kernel! a) (kernel! c) (kernel! u) (kernel! v)
    (kernel! b) (kernel! d))).mp (holds _ List.mem_cons_self _ _ _ hs) ⟨dom,cod⟩

end

end ProductJudgment
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
