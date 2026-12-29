module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilyContext

/-!
# The level named at the end of a family signature

Index binders contribute no additional level assumptions. Following
the written products to their common result sort recovers the actual
level comparison, including for families using constants, records
and numerals from earlier declarations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.Languages.Lean.Spec
open CoreReadback (Book)
open FamilyFormation
open FieldIndices (Scope)
open Articles (Judged)
open Files (Names Issued)
open Ordinary (From)
open GuardedPremises (Facts)
open ReadbackScope (Reads Universe)
open UnseenValues (expr sameLevel)
open SelectedSpine (TermAt)
open MixedReadback (Correspondence)
open FieldFormation (arity)
open Lean4Lean (VLevel)

namespace FamilyReading

noncomputable section

variable {N : Type} {U : Nat} {R : Book N U}
    {D : ReadbackScope.Reader N U R.names} {Ω : List (Ty H Empty)}
    {hs : Facts Judged (Names N) Ω} {env : Scope (Names N) Ω}
    {Γ xs : List Expr} {a : TermAt N Ω} {u v : VLevel}

structure Levels (R : Book N U) (env : Scope (Names N) Ω) (hs : Facts Judged (Names N) Ω) : Prop where
  scale : Universe R.places U env
  distinct : ScopeReflection.Separates U R.names R.names env env
  locals : ContextualAssumptions.Locals hs
  equal : ∀ ⦃u v : VLevel⦄, u.WF U → v.WF U → u ≈ v →
    From (Issued R.old) ⟨Ω,hs,sameLevel (env.universeAt u) (env.universeAt v)⟩

theorem Context.forward_levels (ctx : Context R env hs Γ) (book : MixedReadback.Forward R) : Levels R env hs := by
  obtain ⟨_,keep,path⟩ := ctx.ordinary
  obtain ⟨scale,distinct⟩ := book.scope path
  exact ⟨scale,distinct,ctx.locals,fun _ _ left right eq =>
    Substitutive.more (MixedTransport.move R.old) (ConversionLibrary.levelEq path book.entries.levels
      left right eq) (fun _ m => keep.subset m)⟩

theorem Context.universes (ctx : Context R env hs Γ) (book : Correspondence R D) : Levels R env hs :=
  ctx.forward_levels book.forward

theorem Levels.under (ctx : Levels R env hs) : Levels R env.push (FamilyFormation.below expr hs) :=
  ⟨ctx.scale.push,ctx.distinct.bind,ctx.locals.below _,fun _ _ left right eq =>
    Substitutive.weaken (MixedTransport.move R.old) [expr] (ctx.equal left right eq)⟩

theorem Levels.same (ctx : Levels R env hs) (left : u.WF U) (right : v.WF U) :
    From (Issued R.old) ⟨Ω,hs,sameLevel (env.universeAt u) (env.universeAt v)⟩ ↔ u ≈ v := by
  refine ⟨fun answer => ?_,ctx.equal left right⟩
  obtain ⟨_,_,a,b,first,second,agree⟩ := ctx.scale.compare ctx.locals answer
  obtain rfl := ctx.distinct.level _ _ left a first
  obtain rfl := ctx.distinct.level _ _ right b second
  exact agree

theorem Levels.clear (ctx : Levels R env hs) : ∀ j ∈ hs, FieldFormation.arityFree j := by
  intro j mem
  cases ctx.locals _ mem <;> unfold FieldFormation.arityFree <;> nofun

theorem Levels.arity (ctx : Levels R env hs) (right : v.WF U)
    (read : Reads U R.names env a (.forallTel xs (.sort u))) :
    From (Issued R.old) ⟨Ω,hs,FieldFormation.arity a (env.universeAt v)⟩ ↔ u.WF U ∧ u ≈ v := by
  have clean : ∀ j, Issued R.old j → FieldFormation.arityFree j := by
    rintro _ ⟨_,_,rfl⟩
    nofun
  induction xs generalizing Ω with
  | nil =>
    obtain ⟨left,_,word⟩ := read
    rw [Expr.forallTel_nil,Scope.write] at word
    cases word
    rw [FieldFormation.arity_iff clean ctx.clear]
    constructor
    · rintro ⟨same⟩
      exact ⟨left,(ctx.same left right).mp same⟩
    · exact fun h => .sort ((ctx.same h.1 right).mpr h.2)
  | cons x xs ih =>
    obtain ⟨l,n,w⟩ := read
    obtain ⟨_,_,_,tail,rfl⟩ := EveryProduct.written_field.mp w
    have result := ih ctx.under ⟨l.2,n.2,tail⟩
    refine Iff.trans ?_ result
    rw [FieldFormation.arity_iff clean ctx.clear]
    constructor
    · intro step
      cases step with
      | index _ later => exact later
    · exact fun later => .index _ later

end
end FamilyReading
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
