module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IterationReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Computing a residue without expanding the power

The direct nested call requires permissions for both functions. The logarithm needs its own unary permission. Each answer comes from the arithmetic judgments read by the same logic.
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

namespace ResidueReading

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

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

noncomputable section

section
variable (τ : Parameter [] → Ty H V)
def logOp : T B Ω operation := .op (.inl ⟨.declared ⟨.inl (operation% "Log"),τ⟩,rfl⟩) .nil

def modOp : T B Ω operation := .op (.inl ⟨.declared ⟨.inl (operation% "Mod"),τ⟩,rfl⟩) .nil

def residueAt (a b m r : T B Ω digits) : J B Ω :=
  ⟨⟨.inl (judgment% "residue"),τ⟩,.cons a (.cons b (.cons m (.cons r .nil)))⟩

def logarithmAt (a b : T B Ω digits) : J B Ω :=
  ⟨⟨.inl (judgment% "logarithm"),τ⟩,.cons a (.cons b .nil)⟩

def nested (h : T B Ω head) (f g : T B Ω expr) (a b m : T B Ω digits) : T B Ω expr :=
  appAt τ (appAt τ f (appliedAt τ h g a b)) (numeralAt τ h m)
end

def sites : List Nat := evaluated% (["ComputesResidue","ComputesLogarithm"].map names.idxOf)
abbrev Rule := ProjectionInputs.Rule sites

open IterationReading (opAt)

def residue : Rule :=
  let E := scope (names := []) [("h",head),("f",expr),("g",expr),("a",digits),("b",digits),
    ("m",digits),("r",digits),("N",expr),("Z",expr),("S",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 10))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 10))) .nil
  let g : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 10))) .nil
  let a : T (unknowns E) [] digits := .op (.inr (.mk (3 : Fin 10))) .nil
  let b : T (unknowns E) [] digits := .op (.inr (.mk (4 : Fin 10))) .nil
  let m : T (unknowns E) [] digits := .op (.inr (.mk (5 : Fin 10))) .nil
  let r : T (unknowns E) [] digits := .op (.inr (.mk (6 : Fin 10))) .nil
  let N : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 10))) .nil
  let Z : T (unknowns E) [] expr := .op (.inr (.mk (8 : Fin 10))) .nil
  let S : T (unknowns E) [] expr := .op (.inr (.mk (9 : Fin 10))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),premise [] (computesAt noSorts h (modOp noSorts) f),
    premise [] (computesAt noSorts h (opAt noSorts .pow) g),premise [] (residueAt noSorts a b m r)],
    convert (nested noSorts h f g a b m) (numeralAt noSorts h r) N)

def logarithm : Rule :=
  let E := scope (names := []) [("h",head),("f",expr),("a",digits),("b",digits),("N",expr),("Z",expr),("S",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 7))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 7))) .nil
  let a : T (unknowns E) [] digits := .op (.inr (.mk (2 : Fin 7))) .nil
  let b : T (unknowns E) [] digits := .op (.inr (.mk (3 : Fin 7))) .nil
  let N : T (unknowns E) [] expr := .op (.inr (.mk (4 : Fin 7))) .nil
  let Z : T (unknowns E) [] expr := .op (.inr (.mk (5 : Fin 7))) .nil
  let S : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 7))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),premise [] (computesAt noSorts h (logOp noSorts) f),
    premise [] (logarithmAt noSorts a b)],
    convert (appAt noSorts f (numeralAt noSorts h a)) (numeralAt noSorts h b) N)

theorem read :
    readings (withRules logicText (part logicText.rules sites)) = .ok [residue,logarithm] := by
  kernel_reflexivity

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

private theorem four_premises {α : Type} {P : α → Prop} {a b c d : α} :
    (∀ p ∈ [a,b,c,d], P p) ↔ P a ∧ P b ∧ P c ∧ P d := by simp

theorem use_residue (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given residue σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 10)
    let f : T B Ω expr := kernel! θ (1 : Fin 10)
    let g : T B Ω expr := kernel! θ (2 : Fin 10)
    let a : T B Ω digits := kernel! θ (3 : Fin 10)
    let b : T B Ω digits := kernel! θ (4 : Fin 10)
    let m : T B Ω digits := kernel! θ (5 : Fin 10)
    let r : T B Ω digits := kernel! θ (6 : Fin 10)
    let N : T B Ω expr := kernel! θ (7 : Fin 10)
    let Z : T B Ω expr := kernel! θ (8 : Fin 10)
    let S : T B Ω expr := kernel! θ (9 : Fin 10)
    Goes C D hs residue σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧ D ⟨Ω,hs,computesAt noSorts h (modOp noSorts) f⟩ ∧
        D ⟨Ω,hs,computesAt noSorts h (opAt noSorts .pow) g⟩ ∧ D ⟨Ω,hs,residueAt noSorts a b m r⟩ →
        D ⟨Ω,hs,convert (nested noSorts h f g a b m) (numeralAt noSorts h r) N⟩) := by
  intro h f g a b m r N Z S
  refine imp_congr (four_premises.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_)
      (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h) (modOp (image σ)) (written f)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h) (opAt (image σ) .pow) (written g)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,residueAt (image σ) (written a) (written b) (written m) (written r)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := convertAt (image σ) (nested (image σ) (written h)
      (written f) (written g) (written a) (written b) (written m))
      (numeralAt (image σ) (written h) (written r)) (written N))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

theorem use_log (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given logarithm σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 7)
    let f : T B Ω expr := kernel! θ (1 : Fin 7)
    let a : T B Ω digits := kernel! θ (2 : Fin 7)
    let b : T B Ω digits := kernel! θ (3 : Fin 7)
    let N : T B Ω expr := kernel! θ (4 : Fin 7)
    let Z : T B Ω expr := kernel! θ (5 : Fin 7)
    let S : T B Ω expr := kernel! θ (6 : Fin 7)
    Goes C D hs logarithm σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧ D ⟨Ω,hs,computesAt noSorts h (logOp noSorts) f⟩ ∧
        D ⟨Ω,hs,logarithmAt noSorts a b⟩ →
        D ⟨Ω,hs,convert (appAt noSorts f (numeralAt noSorts h a)) (numeralAt noSorts h b) N⟩) := by
  intro h f a b N Z S
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h) (logOp (image σ)) (written f)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,logarithmAt (image σ) (written a) (written b)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := convertAt (image σ)
      (appAt (image σ) (written f) (numeralAt (image σ) (written h) (written a)))
      (numeralAt (image σ) (written h) (written b)) (written N))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

private def ten {P : Fin 10 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (e : P 4)
    (f : P 5) (g : P 6) (h : P 7) (i : P 8) (j : P 9) : ∀ i, P i :=
  fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | 7 => h | 8 => i | 9 => j

private def seven {P : Fin 7 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) (f : P 5) (g : P 6) : ∀ i, P i :=
  fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g

variable {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    {h : T B Ω head} {f g N Z S : T B Ω expr} {a b m r : T B Ω digits}

theorem reduce (family : From A ⟨Ω,hs,numeralsAt noSorts h N Z S⟩)
    (outer : From A ⟨Ω,hs,computesAt noSorts h Arithmetic.Operation.mod.term f⟩)
    (inner : From A ⟨Ω,hs,computesAt noSorts h Arithmetic.Operation.pow.term g⟩)
    (answer : From A ⟨Ω,hs,(Statement.residue a b m r).judgment⟩) :
    From A ⟨Ω,hs,convert (nested noSorts h f g a b m) (numeralAt noSorts h r) N⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From A) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I residue List.mem_cons_self
  exact (use_residue hs noSorts (ten (kernel! h) (kernel! f) (kernel! g) (kernel! a) (kernel! b)
    (kernel! m) (kernel! r) (kernel! N) (kernel! Z) (kernel! S))).mp
    (hold _ _ _ hs) ⟨family,outer,inner,answer⟩

theorem log (family : From A ⟨Ω,hs,numeralsAt noSorts h N Z S⟩)
    (law : From A ⟨Ω,hs,computesAt noSorts h (logOp noSorts) f⟩)
    (answer : From A ⟨Ω,hs,(Statement.logarithm a b).judgment⟩) :
    From A ⟨Ω,hs,convert (appAt noSorts f (numeralAt noSorts h a)) (numeralAt noSorts h b) N⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From A) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I logarithm (List.mem_cons_of_mem _ List.mem_cons_self)
  exact (use_log hs noSorts (seven (kernel! h) (kernel! f) (kernel! a) (kernel! b)
    (kernel! N) (kernel! Z) (kernel! S))).mp (hold _ _ _ hs) ⟨family,law,answer⟩

end

end ResidueReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
