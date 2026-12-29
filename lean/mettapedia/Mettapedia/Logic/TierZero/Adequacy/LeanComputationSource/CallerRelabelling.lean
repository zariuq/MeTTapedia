module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerRendering

/-!
# Relabelling the free names of a family declaration

Level parameters and expression variables are bound. A change of
alphabet never moves either kind of variable. Consequently a type
built entirely from local expressions can be read in any dictionary.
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
open FamilyFormation.WrittenOut (T)
open Files (Names)
open FieldIndices (Scope)
open UnseenValues (expr)
open RecursorSubstitution (Map)
open FamilyFormation.WrittenOut (noSorts)
open CodedDerivations (Places)
open Lean4Lean (VLevel)
open Ordinary (params)
open Spec (Expr)
open FamilyIndices (outside)
open Elimination (under)

namespace CallerLevels

noncomputable section

variable {K N : Type} {Γ Δ Ω Ξ : List (Ty H Empty)} {P : Set Spec.Expr}
    {src : Scope (Names K) Γ} {dst : Scope (Names N) Δ}
    {σ : Change K N Γ Δ} {τ : Change K N Ω Ξ}
    {src' : Scope (Names K) Ω} {dst' : Scope (Names N) Ξ}

inductive Internal : Expr → Prop where
  | bvar (i) : Internal (.bvar i)
  | sort (l) : Internal (.sort l)
  | app {a b} : Internal a → Internal b → Internal (.app a b)
  | lam {a b} : Internal a → Internal b → Internal (.lam a b)
  | forallE {a b} : Internal a → Internal b → Internal (.forallE a b)
  | letE {a v b} : Internal a → Internal v → Internal b → Internal (.letE a v b)

structure LocalMap (σ : Change K N Γ Δ) (src : Scope (Names K) Γ)
    (dst : Scope (Names N) Δ) : Prop where
  slot : ∀ i, (src.localAt i).map (fun x => σ.apply x) = dst.localAt i
  level : ∀ l, σ.apply (src.universeAt l) = dst.universeAt l

theorem LocalMap.push (ok : LocalMap σ src dst) : LocalMap σ.extend src.push dst.push where
  slot := by
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Scope.push,← ok.slot,Option.map_map,Function.comp_def,Change.under_apply]
  level l := (σ.under_apply _).trans (congrArg under (ok.level l))

theorem LocalMap.former (ok : LocalMap σ src dst) :
    LocalMap σ.extend (outside src) (outside dst) where
  slot := by
    intro i
    change ((src.localAt i).map under).map _ = (dst.localAt i).map under
    simp only [← ok.slot,Option.map_map,Function.comp_def,Change.under_apply]
  level l := (σ.under_apply _).trans (congrArg under (ok.level l))

theorem LocalMap.extend (ok : LocalMap σ src dst) (path : Crossing σ src dst τ src' dst') :
    LocalMap τ src' dst' := by
  induction path with
  | start => exact ok
  | binder _ ih => exact ih.push
  | former _ ih => exact ih.former

theorem Internal.read {e : Expr} (plain : Internal e) (ok : LocalMap σ src dst) :
    (src.write e).map (fun x => σ.apply x) = dst.write e := by
  induction plain generalizing Γ Δ with
  | bvar i => exact ok.slot i
  | sort l =>
    change some (UnseenValues.sortAt noSorts (σ.apply (src.universeAt l))) = _
    rw [ok.level]
    rfl
  | @app a b _ _ left right =>
    rw [Scope.write,Scope.write,← left ok,← right ok]
    cases src.write a <;> cases src.write b <;> rfl
  | @lam a b _ _ left right | @forallE a b _ _ left right =>
    rw [Scope.write,Scope.write,← left ok,← right ok.push]
    cases src.write a <;> cases src.push.write b <;> rfl
  | @letE a v b _ _ _ dom val rest =>
    rw [Scope.write,Scope.write,← dom ok,← val ok,← rest ok.push]
    cases src.write a <;> cases src.write v <;> cases src.push.write b <;> rfl

theorem LocalMap.carries (ok : LocalMap σ src dst) {k : Nat}
    (left : ScopedConstructors.Width src k) (right : ScopedConstructors.Width dst k) :
    Carries {x | Internal x} σ src dst := by
  refine ⟨⟨k,left,right⟩,?_⟩
  intro Ω Ξ τ a b path e plain w written
  rw [← Internal.read plain (ok.extend path),written]
  rfl

variable (f : K → N) (M : Places K) (L : Places N) (n : Nat)

theorem level_parameter (i : Nat) :
    Change.transport f (LevelFacts.read M n (.param i)) = LevelFacts.read L n (.param i) := by
  by_cases inside : i < n
  · have eq := LevelTransport.recover M (LevelTransport.variableAt n i inside)
    have eq' := LevelTransport.recover L (LevelTransport.variableAt n i inside)
    rw [LevelTransport.at_variable] at eq eq'
    rw [eq,eq']
    rfl
  · have away {J : Type} (R : Places J) {Ω : List (Ty H Empty)} (e : LevelAgreement.context [] n = Ω) :
        LevelFacts.atScope R n e (.param i) = UnseenValues.zeroAt noSorts := by
      subst Ω
      change LevelAgreement.parameters (B := Names J) noParameters R [] n i = _
      rw [LevelAgreement.parameters,dite_eq_right inside]
      rfl
    rw [LevelFacts.read,LevelFacts.read,away,away]
    rfl

theorem level_at (l : VLevel) :
    Change.transport f (LevelFacts.read M n l) = LevelFacts.read L n l := by
  rw [LevelFacts.read,LevelFacts.read,PageLevels.encode_at,PageLevels.encode_at]
  induction l with
  | zero => rfl
  | param i => exact level_parameter f M L n i
  | succ a ih => exact congrArg (FieldSorting.riseAt noSorts) ih
  | max a b ih jh => exact congrArg₂ FieldLevels.sup ih jh
  | imax a b ih jh => exact congrArg₂ (ProjectionInputs.productAt noSorts) ih jh

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
