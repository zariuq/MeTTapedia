module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ExpressionSyntax
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Inserting binders in an expression context

Lifting a de Bruijn expression past new binders commutes with reading
it in the binding signature. This includes the bodies of functions,
products and local definitions.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
namespace FamilyIndices
open Elimination (under)
open AppliedFamily (field appAt)
open FieldIndices
open Mettapedia.Languages.Lean

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ Δ : List (Ty H V)}

noncomputable section

abbrev R (B : Frame (Constructor.signature Terms V)) (Γ Δ : List (Ty H V)) :=
  Ren (ParametricSource.ParameterTerms Terms B) Γ Δ

def move (ρ : R B Γ Δ) (env : Scope B Γ) : Scope B Δ where
  localAt i := (env.localAt i).map (fun t => rename ρ t)
  universeAt u := rename ρ (env.universeAt u)
  constantAt n us := rename ρ (env.constantAt n us)
  recordAt n := (rename ρ (env.recordAt n).1, rename ρ (env.recordAt n).2)
  literalAt l := rename ρ (env.literalAt l)

/-- A field opens a variable. Moving the surrounding parameters past
it leaves this variable in place. -/
theorem push (ρ : R B Γ Δ) (env : Scope B Γ) :
    move (liftRen ρ [expr]) env.push = (move ρ env).push := by
  unfold move Scope.push
  congr 1
  · funext i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Option.map_map, Function.comp_def, under, weaken, rename_comp]
      rfl
  all_goals simp only [under, weaken, rename_comp]; rfl

theorem position (ρ : R B Γ Δ) (n : Nat) :
    rename ρ (Scope.position n) = Scope.position n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ConstructorLookup.following (rename ρ (Scope.position n)) =
      ConstructorLookup.following (Scope.position n)
    exact congrArg _ ih

set_option smartUnfolding true in
theorem natural (e : Spec.Expr) (ρ : R B Γ Δ) (env : Scope B Γ) :
    (move ρ env).write e = (env.write e).map (fun t => rename ρ t) := by
  induction e generalizing Γ Δ with
  | bvar | const | sort | lit => rfl
  | app f a ihf iha =>
    simp only [Scope.write, ihf, iha]
    cases env.write f <;> cases env.write a <;> rfl
  | lam a b iha ihb | forallE a b iha ihb =>
    simp only [Scope.write, iha, ← push, ihb]
    cases env.write a <;> cases env.push.write b <;> rfl
  | letE a v b iha ihv ihb =>
    simp only [Scope.write, iha, ihv, ← push, ihb]
    cases env.write a <;> cases env.write v <;> cases env.push.write b <;> rfl
  | proj s n e ih =>
    simp only [Scope.write, ih]
    cases env.write e with
    | none => rfl
    | some a =>
      have exact_project (u : T B Γ Articles.name) (i : T B Γ ConstructorLookup.pos) :
          rename ρ (Scope.project (u,i) n a) =
          Scope.project (B := B) (rename ρ u,rename ρ i) n (rename ρ a) := by
        unfold Scope.project
        simp only [rename,renameArgs]
        congr 4
        exact position ρ n
      exact congrArg some (exact_project (env.recordAt s).1 (env.recordAt s).2).symm

end

/-- The new variable represents the type former. It must not be used
to resolve any of the original de Bruijn indices. A subsequent field
of the constructor, in contrast, is introduced with Scope.push. -/
noncomputable def outside (env : Scope B Γ) : Scope B (expr :: Γ) :=
  move (fun _ x => .succ x) env

theorem outside_write (env : Scope B Γ) (e : Spec.Expr) :
    (outside env).write e = (env.write e).map (fun t => under t) :=
  natural e _ env

end FamilyIndices

namespace ScopeShift

open Elimination (under)
open FieldIndices (Scope)
open Mettapedia.Languages.Lean

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {before after : Scope B Γ} {n i : Nat}

/-- A gap of n positions in the source, starting outside i local
binders. The target context may contain further names, for example
type formers that are invisible to expression indices. -/
structure Gap (before after : Scope B Γ) (n i : Nat) : Prop where
  position : ∀ j, after.localAt (if j < i then j else j + n) = before.localAt j
  universes : after.universeAt = before.universeAt
  constants : after.constantAt = before.constantAt
  records : after.recordAt = before.recordAt
  literals : after.literalAt = before.literalAt

theorem Gap.push (change : Gap before after n i) :
    Gap before.push after.push n (i+1) := by
  constructor
  · intro j
    cases j with
    | zero => rfl
    | succ j =>
      have same : (if j+1 < i+1 then j+1 else j+1+n) =
          (if j < i then j else j+n) + 1 := by split <;> split <;> omega
      rw [same]
      simp only [Scope.push,change.position]
  all_goals simp only [Scope.push,change.universes,change.constants,change.records,change.literals]

theorem Gap.write (change : Gap before after n i) (e : Spec.Expr) :
    after.write (e.liftN n i) = before.write e := by
  induction e generalizing Γ i with
  | bvar j => rw [Spec.Expr.liftN_bvar,Scope.write,Scope.write,change.position]
  | sort => rw [Spec.Expr.liftN,Scope.write,Scope.write,change.universes]
  | const => rw [Spec.Expr.liftN,Scope.write,Scope.write,change.constants]
  | lit => rw [Spec.Expr.liftN,Scope.write,Scope.write,change.literals]
  | app _ _ f a => rw [Spec.Expr.liftN,Scope.write,Scope.write,f change,a change]
  | lam _ _ a b | forallE _ _ a b => rw [Spec.Expr.liftN,Scope.write,Scope.write,a change,b change.push]
  | letE _ _ _ a v b =>
    rw [Spec.Expr.liftN,Scope.write,Scope.write,a change,v change,b change.push]
  | proj _ _ _ a => rw [Spec.Expr.liftN,Scope.write,Scope.write,a change,change.records]

theorem one (env : Scope B Γ) : Gap (FamilyIndices.outside env) env.push 1 0 := by
  constructor
  · intro j
    rw [ite_eq_right (Nat.not_lt_zero _)]
    rfl
  all_goals rfl

/-- Raising the source through a real binder has exactly the effect
of weakening its higher-order representation. This holds for errors
as well as for successfully represented terms. -/
theorem push_write (env : Scope B Γ) (e : Spec.Expr) :
    env.push.write (e.liftN 1) = (env.write e).map (fun x => under x) :=
  ((one env).write e).trans (FamilyIndices.outside_write env e)

theorem apply_fresh {s : Spec.Expr} {t : T B Γ expr} {env : Scope B Γ}
    (given : env.write s = some t) :
    env.push.write (.app (s.liftN 1) (.bvar 0)) = some (AppliedFamily.appAt noSorts (under t) (.var .zero)) := by
  rw [Scope.write,push_write,given]
  rfl

theorem capture (env : Scope B Γ) :
    env.push.push.write ((Spec.Expr.bvar 0).liftN 1) = some (.var (.succ .zero)) ∧
    env.push.push.write ((Spec.Expr.bvar 0).liftN 1) ≠ env.push.push.write (.bvar 0) := by
  rw [push_write]
  exact ⟨rfl,fun eq => by cases eq⟩

end ScopeShift
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
