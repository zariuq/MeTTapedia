module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerAction

/-!
# Transport beneath parameters, formers and fields

Only the domains retained by the declaration have to be preserved
as terms. A recursive field additionally checks that its original
type is in scope. Equal local widths preserve that test even when
the recursive names have been reassigned.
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
open FamilyIndices (outside)
open ScopedConstructors (Width)
open ReadbackSpecialization (Agrees)
open MotiveReading (reindex)
open Lean4Lean (VLevel)

namespace CallerLevels

noncomputable section

variable {K N : Type} {Γ Δ Ω Ξ : List (Ty H Empty)} {P : Set Spec.Expr}
    {src : Scope (Names K) Γ} {dst : Scope (Names N) Δ}
    {σ : Change K N Γ Δ} {τ : Change K N Ω Ξ}
    {src' : Scope (Names K) Ω} {dst' : Scope (Names N) Ξ}

inductive Crossing (σ : Change K N Γ Δ) (src : Scope (Names K) Γ) (dst : Scope (Names N) Δ) :
    {Ω Ξ : List (Ty H Empty)} → Change K N Ω Ξ → Scope (Names K) Ω → Scope (Names N) Ξ → Prop where
  | start : Crossing σ src dst σ src dst
  | binder {Ω Ξ : List (Ty H Empty)} {τ : Change K N Ω Ξ} {a b} :
      Crossing σ src dst τ a b → Crossing σ src dst τ.extend a.push b.push
  | former {Ω Ξ : List (Ty H Empty)} {τ : Change K N Ω Ξ} {a b} :
      Crossing σ src dst τ a b → Crossing σ src dst τ.extend (outside a) (outside b)

theorem Crossing.trans {Ω' Ξ' : List (Ty H Empty)} {υ : Change K N Ω' Ξ'} {a b}
    (first : Crossing σ src dst τ src' dst') (rest : Crossing τ src' dst' υ a b) :
    Crossing σ src dst υ a b := by
  induction rest with
  | start => exact first
  | binder _ ih => exact ih.binder
  | former _ ih => exact ih.former

structure Carries (P : Set Spec.Expr) (σ : Change K N Γ Δ)
    (src : Scope (Names K) Γ) (dst : Scope (Names N) Δ) : Prop where
  widths : ∃ k, Width src k ∧ Width dst k
  words : ∀ {Ω Ξ} {τ : Change K N Ω Ξ} {a b}, Crossing σ src dst τ a b →
    ∀ e ∈ P, ∀ w, a.write e = some w → b.write e = some (τ.apply w)

theorem Carries.push (ok : Carries P σ src dst) :
    Carries P σ.extend src.push dst.push := by
  obtain ⟨k,s,t⟩ := ok.widths
  exact ⟨⟨k+1,s.push,t.push⟩,fun path => ok.words ((Crossing.binder .start).trans path)⟩

theorem Carries.former (ok : Carries P σ src dst) :
    Carries P σ.extend (outside src) (outside dst) := by
  obtain ⟨k,s,t⟩ := ok.widths
  exact ⟨⟨k,s.outside,t.outside⟩,fun path => ok.words ((Crossing.former .start).trans path)⟩

theorem Carries.written (ok : Carries P σ src dst) {e : Spec.Expr} {w : T (Names K) Γ expr}
    (used : e ∈ P) (printed : src.write e = some w) : dst.write e = some (σ.apply w) :=
  ok.words .start e used w printed

theorem Carries.bound (ok : Carries P σ src dst) {e : Spec.Expr} {w : T (Names K) Γ expr}
    (printed : src.write e = some w) : ∃ w', dst.write e = some w' := by
  obtain ⟨k,s,t⟩ := ok.widths
  exact Option.isSome_iff_exists.mp ((ScopedConstructors.write_iff t e).mpr
    ((ScopedConstructors.write_iff s e).mp (Option.isSome_iff_exists.mpr ⟨_,printed⟩)))

theorem through {src : Scope (Names N) Γ} {δ : Map (Names N) Γ Δ}
    {us : List VLevel} (ok : Agrees δ us src dst) {k : Nat}
    (left : Width src k) (right : Width dst k) :
    Carries Set.univ (Change.same δ) src (reindex dst us) := by
  refine ⟨⟨k,left,right⟩,?_⟩
  intro Ω Ξ τ a b path e _ w printed
  have move : ∃ (ρ : Map (Names N) Ω Ξ) (env : Scope (Names N) Ξ),
      τ = Change.same ρ ∧ b = reindex env us ∧ Agrees ρ us a env := by
    clear w printed
    induction path with
    | start => exact ⟨δ,dst,rfl,rfl,ok⟩
    | binder _ ih =>
      obtain ⟨ρ,env,rfl,rfl,next⟩ := ih
      exact ⟨_,env.push,rfl,rfl,next.push⟩
    | former _ ih =>
      obtain ⟨ρ,env,rfl,rfl,next⟩ := ih
      exact ⟨_,outside env,rfl,rfl,former next⟩
  obtain ⟨ρ,env,rfl,rfl,same⟩ := move
  rw [Change.fixed]
  exact written same printed

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
