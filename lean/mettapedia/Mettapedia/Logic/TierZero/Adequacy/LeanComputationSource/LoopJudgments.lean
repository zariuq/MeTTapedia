module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ResidueReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LoopOpening
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IterationReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The higher-order loop judgments

Repeated subtraction receives two functions, one for stopping and
one for the return from a recursive call. Bounded rounds receive
a proof family over two variables. Taking the quotient or the
remainder amounts to supplying different functions to the same loop.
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

namespace LoopJudgments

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
open ParametricSource (ParameterTerms)
open Arithmetic (bit bitTerm)
open ResidueReading (modOp)
open AdditionReading (twice twice_eq under_two)

def abstractOperand {s : Ty H V} (t : T B (expr :: Ω) s) : T B Ω (.arrow expr s) :=
  .op (.inl ⟨.lambda expr s,rfl⟩)
    (kernel! (show Args (ParameterTerms Terms B) [([expr],s)] Ω from .cons t .nil))

section
variable (τ : Parameter [] → Ty H V)

def takesAt (h : T B Ω head) (f : T B Ω expr) (stop back : T B (expr :: Ω) expr) : J B Ω :=
  ⟨⟨.inl (judgment% "takes"),τ⟩,
    .cons h (.cons f (.cons (abstractOperand stop) (.cons (abstractOperand back) .nil)))⟩

def roundsAt (h : T B Ω head) (f g : T B Ω expr) (Q : T B (expr :: expr :: Ω) expr) : J B Ω :=
  ⟨⟨.inl (judgment% "rounds"),τ⟩,
    .cons h (.cons f (.cons g (.cons (abstractOperand (abstractOperand Q)) .nil)))⟩

def chosenAt (i : T B Ω bit) (x y z : T B Ω expr) : J B Ω :=
  ⟨⟨.inl (judgment% "chosen"),τ⟩,.cons i (.cons x (.cons y (.cons z .nil)))⟩

def switch : Bool → T B Ω bit
  | true => .op (.inl ⟨.declared ⟨.inl (operation% "On"),τ⟩,rfl⟩) .nil
  | false => .op (.inl ⟨.declared ⟨.inl (operation% "Off"),τ⟩,rfl⟩) .nil
end

abbrev takes (h : T B Ω head) (f : T B Ω expr) (stop back : T B (expr :: Ω) expr) :=
  takesAt noSorts h f stop back
abbrev rounds (h : T B Ω head) (f g : T B Ω expr) (Q : T B (expr :: expr :: Ω) expr) :=
  roundsAt noSorts h f g Q
abbrev chosen (i : T B Ω bit) (x y z : T B Ω expr) := chosenAt noSorts i x y z

def sites : List Nat := evaluated% (["Division","Remainder"].map names.idxOf)
abbrev Rule := ProjectionInputs.Rule sites

def division : Rule :=
  let E := scope (names := []) [("h",head),("f",expr),("N",expr),("Z",expr),("S",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 5))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 5))) .nil
  let N : T (unknowns E) [] expr := .op (.inr (.mk (2 : Fin 5))) .nil
  let Z {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (3 : Fin 5))) .nil
  let S {Γ} : T (unknowns E) Γ expr := .op (.inr (.mk (4 : Fin 5))) .nil
  .mk [] E ([premise [] (numeralsAt noSorts h N Z S),
    premise [] (takes h f Z (appAt noSorts S (.var .zero)))],
    computesAt noSorts h (IterationReading.helperAt noSorts .right) f)

def remainder : Rule :=
  let E := scope (names := []) [("h",head),("f",expr)]
  let h : T (unknowns E) [] head := .op (.inr (.mk (0 : Fin 2))) .nil
  let f : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([premise [] (takes h f (.var .zero) (.var .zero))],
    computesAt noSorts h (modOp noSorts) f)

theorem read : readings (withRules logicText (part logicText.rules sites)) = .ok [division,remainder] := by
  kernel_reflexivity

def choices : List Nat := evaluated% (["ChosenOn","ChosenOff"].map names.idxOf)

def choice (i : Bool) : ProjectionInputs.Rule choices :=
  let E := scope (names := []) [("x",expr),("y",expr)]
  let x : T (unknowns E) [] expr := .op (.inr (.mk (0 : Fin 2))) .nil
  let y : T (unknowns E) [] expr := .op (.inr (.mk (1 : Fin 2))) .nil
  .mk [] E ([],chosen (bitTerm i) x y (if i then x else y))

theorem read_choices : readings (withRules logicText (part logicText.rules choices)) =
    .ok [choice true,choice false] := by kernel_reflexivity

variable [DecidableEq V] {C : GuardedPremises.Interpretation B} {D : Predicate B}

theorem divide (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given division σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 5)
    let f : T B Ω expr := kernel! θ (1 : Fin 5)
    let N : T B Ω expr := kernel! θ (2 : Fin 5)
    let Z : T B Ω expr := kernel! θ (3 : Fin 5)
    let S : T B Ω expr := kernel! θ (4 : Fin 5)
    Goes C D hs division σ θ ↔
      (D ⟨Ω,hs,numeralsAt noSorts h N Z S⟩ ∧
       D ⟨Ω,hs,takes h f (under Z) (appAt noSorts (under S) (.var .zero))⟩ →
       D ⟨Ω,hs,computesAt noSorts h Operation.div.term f⟩) := by
  intro h f N Z S
  refine imp_congr (forall_two.trans (and_congr (premise_strict σ θ hs _ ?_) (premise_strict σ θ hs _ ?_)))
    (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,numeralsAt (image σ) (written h) (written N) (written Z) (written S)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := ⟨Ω,writtenHyps hs,takesAt (image σ) (written h) (written f)
        (writtenBelow expr Z) (appAt (image σ) (writtenBelow expr S) (.var .zero))⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq,writtenBelow_eq])
  · exact .trans (b := computesAt (image σ) (written h) (IterationReading.helperAt (image σ) .right) (written f))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq];rfl)

theorem remain (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V) (θ : Given remainder σ B Ω) :
    let h : T B Ω head := kernel! θ (0 : Fin 2)
    let f : T B Ω expr := kernel! θ (1 : Fin 2)
    Goes C D hs remainder σ θ ↔
      (D ⟨Ω,hs,takes h f (.var .zero) (.var .zero)⟩ →
       D ⟨Ω,hs,computesAt noSorts h Operation.mod.term f⟩) := by
  intro h f
  refine imp_congr (forall_one.trans (premise_strict σ θ hs _ ?_)) (conclusion_strict σ θ hs _ ?_)
  · exact .trans (b := ⟨Ω,writtenHyps hs,takesAt (image σ) (written h) (written f) (.var .zero) (.var .zero)⟩)
      (by kernel_rfl) (by simp only [sorts_none (image σ),writtenHyps_eq,written_eq])
  · exact .trans (b := computesAt (image σ) (written h) (modOp (image σ)) (written f))
      (by kernel_rfl) (by simp only [sorts_none (image σ),written_eq];rfl)

theorem choose (i : Bool) (hs : Facts Judged B Ω) (σ : Parameter [] → Ty H V)
    (θ : Given (choice i) σ B Ω) :
    let x : T B Ω expr := kernel! θ (0 : Fin 2)
    let y : T B Ω expr := kernel! θ (1 : Fin 2)
    Goes C D hs (choice i) σ θ ↔ D ⟨Ω,hs,chosen (bitTerm i) x y (if i then x else y)⟩ := by
  intro x y
  refine (imp_iff_right fun _ none => (List.not_mem_nil none).elim).trans (conclusion_strict σ θ hs _ ?_)
  exact .trans (b := chosenAt (image σ) (switch (image σ) i) (written x) (written y)
      (if i then written x else written y)) (by cases i <;> kernel_rfl)
    (by cases i <;> simp only [sorts_none (image σ),written_eq] <;> rfl)

end
end LoopJudgments
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
