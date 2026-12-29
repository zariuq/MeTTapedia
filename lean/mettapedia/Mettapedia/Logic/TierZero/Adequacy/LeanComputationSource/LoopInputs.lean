module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LoopJudgments
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Several simultaneous local operands

The five-argument witness of repeated subtraction and the four-
argument witnesses of bounded rounds are used at their full
telescopes. Earlier local facts and proof families pass under
each new binder in the same order as the arguments.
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

namespace LoopInputs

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

open LoopTerms (scopeAt useOne useTwo useThree)
open ContextualAssignment (joinSub)
open GuardedPremises (liftCaller)

abbrev x₀ : T B (expr :: Ω) expr := .var .zero
abbrev x₁ : T B (scopeAt 2 Ω) expr := .var (.succ .zero)
abbrev x₂ : T B (scopeAt 3 Ω) expr := .var (.succ (.succ .zero))
abbrev x₃ : T B (scopeAt 4 Ω) expr := .var (.succ (.succ (.succ .zero)))
abbrev x₄ : T B (scopeAt 5 Ω) expr := .var (.succ (.succ (.succ (.succ .zero))))

def fourAt (p : T B (scopeAt 4 Ω) expr) : T B (scopeAt 4 Ω) expr :=
  Mettapedia.OSLF.Binding.bind (joinSub (S := ParameterTerms Terms B) (dependencies := [expr,expr,expr,expr])
    (argsToSub (S := ParameterTerms Terms B) (bs := [expr,expr,expr,expr])
      (.cons (bs := []) x₃ (.cons (bs := []) x₂ (.cons (bs := []) x₁ (.cons (bs := []) x₀ .nil)))))
    (liftCaller (List.replicate 4 expr) (unit (Δ := Ω) B))) p

def fiveAt (p : T B (scopeAt 5 Ω) expr) : T B (scopeAt 5 Ω) expr :=
  Mettapedia.OSLF.Binding.bind (joinSub (S := ParameterTerms Terms B) (dependencies := [expr,expr,expr,expr,expr])
    (argsToSub (S := ParameterTerms Terms B) (bs := [expr,expr,expr,expr,expr])
      (.cons (bs := []) x₄ (.cons (bs := []) x₃ (.cons (bs := []) x₂
        (.cons (bs := []) x₁ (.cons (bs := []) x₀ .nil))))))
    (liftCaller (List.replicate 5 expr) (unit (Δ := Ω) B))) p

def old (n : Nat) (hs : Facts Judged B Ω) :=
  hs.map (·.weaken (List.replicate n expr))

theorem old_zero (hs : Facts Judged B Ω) : old 0 hs = hs := writtenHyps_eq hs

theorem old_succ (n : Nat) (hs : Facts Judged B Ω) :
    old (n+1) hs = FamilyFormation.below expr (old n hs) := by
  unfold old FamilyFormation.below
  simp only [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,HypotheticalJudgments.JudgmentAt.weaken,renameArgs_comp]
  rfl

theorem shiftOne (n : Nat) (p : T B (expr :: Ω) expr) (x : T B (scopeAt n Ω) expr) :
    useOne (n+1) p (under x) = under (useOne n p x) := by
  unfold under weaken useOne
  rw [rename_bind]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ p) ?_
  funext s v
  cases v <;> rfl

theorem shiftTwo (n : Nat) (p : T B (scopeAt 2 Ω) expr) (x y : T B (scopeAt n Ω) expr) :
    useTwo (n+1) p (under x) (under y) = under (useTwo n p x y) := by
  unfold under weaken useTwo
  rw [rename_bind]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ p) ?_
  funext s v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

theorem shiftThree (n : Nat) (p : T B (scopeAt 3 Ω) expr) (x y z : T B (scopeAt n Ω) expr) :
    useThree (n+1) p (under x) (under y) (under z) = under (useThree n p x y z) := by
  unfold under weaken useThree
  rw [rename_bind]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ p) ?_
  funext s v
  match v with
  | .zero | .succ .zero | .succ (.succ .zero) | .succ (.succ (.succ _)) => rfl

theorem prior (p : T B (expr :: Ω) expr) : useOne 5 p x₄ = under (under (under (useOne 2 p x₁))) := by
  change useOne 5 p (under (under (under x₁))) = _
  rw [shiftOne,shiftOne,shiftOne]

theorem later (q : T B (scopeAt 3 Ω) expr) (s : T B Ω expr) :
    useThree 5 q x₄ (appAt noSorts (underN 5 s) x₁) x₃ =
      under (useThree 4 q x₃ (appAt noSorts (underN 4 s) x₀) x₂) :=
  shiftThree 4 q x₃ (appAt noSorts (underN 4 s) x₀) x₂

end
end LoopInputs
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
