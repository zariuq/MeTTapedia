module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LiteralSyntax
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LocalBinding
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The use of an arithmetic operation in a conversion

Read Computes from the authored logic. Family recognition, the operation equations and digit evaluation are separate premises.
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

namespace NumericReading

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

section
variable (τ : Parameter [] → Ty H V)
def numeralsAt (h : T B Ω head) (n z s : T B Ω expr) : J B Ω :=
  ⟨⟨.inl (judgment% "numerals"),τ⟩,.cons h (.cons n (.cons z (.cons s .nil)))⟩

def computesAt (h : T B Ω head) (o : T B Ω operation) (f : T B Ω expr) : J B Ω :=
  ⟨⟨.inl (judgment% "computes"),τ⟩,.cons h (.cons o (.cons f .nil))⟩

def outputAt (o : T B Ω operation) (a b c : T B Ω digits) : J B Ω :=
  ⟨⟨.inl (judgment% "gives"),τ⟩,.cons o (.cons a (.cons b (.cons c .nil)))⟩

def numeralAt (h : T B Ω head) (a : T B Ω digits) : T B Ω expr :=
  .op (.inl ⟨.declared ⟨.inl (operation% "lean:lit"),τ⟩,rfl⟩)
    (.cons (.op (.inl ⟨.declared ⟨.inl (operation% "Number"),τ⟩,rfl⟩) (.cons h (.cons a .nil))) .nil)

def appliedAt (h : T B Ω head) (f : T B Ω expr) (a b : T B Ω digits) :=
  appAt τ (appAt τ f (numeralAt τ h a)) (numeralAt τ h b)
end

def sites : List Nat := evaluated% [names.idxOf "Computes"]

def clause : ProjectionInputs.Rule sites :=
  let E := scope (names := []) [("h",head),("o",operation),("f",expr),("a",digits),("b",digits),
    ("c",digits),("N",expr),("Z",expr),("S",expr)]
    [("h",0),("o",0),("f",0),("a",0),("b",0),("c",0),("N",0),("Z",0),("S",0)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 9))) .nil
  let o : T (unknowns E) [] operation := .op (.inr (.mk (1 : Fin 9))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 9))) .nil
  let a : T (unknowns E) [] digits := .op (.inr (.mk (3 : Fin 9))) .nil
  let b : T (unknowns E) [] digits := .op (.inr (.mk (4 : Fin 9))) .nil
  let c : T (unknowns E) [] digits := .op (.inr (.mk (5 : Fin 9))) .nil
  let N : T (unknowns E) [] expr := .op (.inr (.mk (6 : Fin 9))) .nil
  let Z : T (unknowns E) [] expr := .op (.inr (.mk (7 : Fin 9))) .nil
  let S : T (unknowns E) [] expr := .op (.inr (.mk (8 : Fin 9))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),premise [] (computesAt noSorts h o f),
    premise [] (givesJudgment o a b c)],convert (appliedAt noSorts h f a b) (numeralAt noSorts h c) N)

theorem read :
    readings (withRules logicText (part logicText.rules sites)) = .ok [clause] := by
  kernel_reflexivity

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem use (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given clause σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 9)
    let o : T B Ω operation := kernel! θ (1 : Fin 9)
    let f : T B Ω expr := kernel! θ (2 : Fin 9)
    let a : T B Ω digits := kernel! θ (3 : Fin 9)
    let b : T B Ω digits := kernel! θ (4 : Fin 9)
    let c : T B Ω digits := kernel! θ (5 : Fin 9)
    let N : T B Ω expr := kernel! θ (6 : Fin 9)
    let Z : T B Ω expr := kernel! θ (7 : Fin 9)
    let S : T B Ω expr := kernel! θ (8 : Fin 9)
    Goes C D hs clause σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧ D ⟨Ω,hs,computesAt noSorts h o f⟩ ∧
        D ⟨Ω,hs,givesJudgment o a b c⟩ →
        D ⟨Ω,hs,convert (appliedAt noSorts h f a b) (numeralAt noSorts h c) N⟩) := by
  intro h o f a b c N Z S
  refine imp_congr (forall_three.trans (and_congr (premise_strict σ θ hs _ ?_)
    (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_))))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,computesAt (image σ) (written h) (written o) (written f)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,outputAt (image σ) (written o) (written a) (written b) (written c)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq]; rfl)
  · exact .trans (b := convertAt (image σ)
      (appliedAt (image σ) (written h) (written f) (written a) (written b))
      (numeralAt (image σ) (written h) (written c)) (written N))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq])

private def nine {P : Fin 9 → Type} (a : P 0) (b : P 1) (c : P 2) (d : P 3)
    (e : P 4) (f : P 5) (g : P 6) (h : P 7) (i : P 8) : ∀ j, P j :=
  fun | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | 7 => h | 8 => i

theorem conversion {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Ω}
    {h : T B Ω head} {f N Z S : T B Ω expr} {o : T B Ω operation} {a b c : T B Ω digits}
    (family : From A ⟨Ω,hs,numeralsAt noSorts h N Z S⟩)
    (law : From A ⟨Ω,hs,computesAt noSorts h o f⟩)
    (value : From A ⟨Ω,hs,givesJudgment o a b c⟩) :
    From A ⟨Ω,hs,convert (appliedAt noSorts h f a b) (numeralAt noSorts h c) N⟩ := by
  obtain ⟨I⟩ := exists_interpretation B
  have hold := LocalBinding.included (D := From A) read (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I clause List.mem_cons_self
  exact (use hs noSorts (nine (kernel! h) (kernel! o) (kernel! f)
    (kernel! a) (kernel! b) (kernel! c) (kernel! N) (kernel! Z) (kernel! S))).mp
    (hold _ _ _ hs) ⟨family,law,value⟩
end

end NumericReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
