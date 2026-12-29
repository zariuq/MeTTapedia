module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerContexts

/-!
# Family variables under level substitution

Crossing a constructor field lifts every owner. A former also adds
itself to the vector. The distinction matters when a recursive field
mentions a different member of the block.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean
open Mettapedia.OSLF.Binding (Var)
open FamilyFormation.WrittenOut
open Files (Names)
open FieldIndices (Scope)
open UnseenValues (expr)
open ScopedConstructors (Owners liftOwners)
open Determined (Telescope)
open AppliedFamily (field appAt)
open PublicMotives (introduced)

namespace CallerLevels

noncomputable section

open Change (apply under_apply)

variable {K N : Type} {Γ Δ : List (Ty H Empty)} {P : Set Spec.Expr}
    {src : Scope (Names K) Γ} {dst : Scope (Names N) Δ}
    {σ : Change K N Γ Δ} {xs : Owners Γ} {ys : Owners Δ} {x : Var Γ expr} {y : Var Δ expr}

def Tracks (σ : Change K N Γ Δ) (xs : Owners Γ) (ys : Owners Δ) :=
  List.Forall₂ (fun x y => apply σ (.var x) = .var y) xs ys

theorem next (atVar : apply σ (.var x) = .var y) :
    apply σ.extend (.var (.succ x)) = .var (.succ y) :=
  (under_apply σ (.var x)).trans (congrArg Elimination.under atVar)

theorem Tracks.field (ok : Tracks σ xs ys) :
    Tracks σ.extend (liftOwners xs) (liftOwners ys) := by
  induction ok with
  | nil => exact .nil
  | cons h _ ih => exact .cons (next h) ih

theorem Tracks.former (ok : Tracks σ xs ys) :
    Tracks σ.extend (introduced xs) (introduced ys) := by
  induction ok with
  | nil => exact .cons rfl .nil
  | cons h _ ih => exact .cons (next h) ih

theorem Tracks.lookup (ok : Tracks σ xs ys) {i : Nat} (hit : xs[i]? = some x) :
    ∃ z, ys[i]? = some z ∧ apply σ (.var x) = .var z := by
  induction ok generalizing i with
  | nil => cases hit
  | cons h _ ih =>
    cases i with
    | zero => cases hit; exact ⟨_,rfl,h⟩
    | succ i => exact ih hit

def telescope : {Γ Δ : List (Ty H Empty)} → Change K N Γ Δ →
    Telescope (Names K) Γ → Telescope (Names N) Δ
  | _,_,σ,.result is => .result (is.map (fun x => apply σ x))
  | _,_,σ,.add a rest => .add (apply σ a) (telescope σ.extend rest)

theorem indices (σ : Change K N Γ Δ) (f : T (Names K) Γ expr) (is : List (T (Names K) Γ expr)) :
    apply σ (Returned.indices f is) =
      Returned.indices (apply σ f) (is.map (fun x => apply σ x)) := by
  induction is generalizing f with
  | nil => rfl
  | cons i _ ih => exact ih (appAt noSorts f i)

theorem expression (atVar : apply σ (.var x) = .var y) (ts : Telescope (Names K) Γ) :
    apply σ (ts.expression x) = (telescope σ ts).expression y := by
  induction ts generalizing Δ with
  | result is => rw [telescope,Telescope.expression,Telescope.expression,indices,atVar]
  | add a rest ih =>
    rw [telescope,Telescope.expression,Telescope.expression]
    exact congrArg (field (apply σ a)) (ih (next atVar))

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
