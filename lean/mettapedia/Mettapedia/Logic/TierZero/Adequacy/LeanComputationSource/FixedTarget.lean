module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadDirectory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopeSubstitution

/-!
# A motive coordinate omitted by a public recursor

A fixed target is printed as zero. The head comparison rules can
replace it by another expression for the same level. Such a spelling
is unambiguous when every printed recursor at the same family position
uses the fixed target. The condition quantifies over substitutions so
that it continues to hold beneath binders and after instantiation.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.Lean
open FamilyFormation.WrittenOut (T noSorts)
open UnseenValues (head level zeroAt)
open RecursorSubstitution (Map apply)
open Files (Names)
open QuotientMembers (recursor)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open FieldIndices (Scope)
open Spec

namespace FixedTarget

noncomputable section

variable {N : Type} {Γ Δ : List (Ty H Empty)} {U : Nat} {env dst : Scope (Names N) Γ}
    {out : Scope (Names N) Δ} {f h : T (Names N) Γ head} {m : T (Names N) Γ level} {c d : Name}
    {ls ms : List VLevel}

def Fixed (env : Scope (Names N) Γ) (f : T (Names N) Γ head) :=
  ∀ ⦃Ω⦄ (σ : Map (Names N) Γ Ω) ⦃c ls m⦄,
    apply σ (env.constantAt c ls) = recursor (apply σ f) m → m = zeroAt noSorts

theorem Fixed.here (fixed : Fixed env f) (eq : env.constantAt c ls = recursor f m) :
    m = zeroAt noSorts := by
  apply fixed (fun _ x => .var x) (c := c) (ls := ls)
  unfold apply
  rw [bind_id,bind_id,eq]

theorem Fixed.move (fixed : Fixed env f) (σ : Map (Names N) Γ Δ)
    (same : ∀ c ls, apply σ (env.constantAt c ls) = out.constantAt c ls) :
    Fixed out (apply σ f) := by
  intro Ω τ c ls m eq
  rw [← same] at eq
  unfold apply at eq
  rw [bind_comp,bind_comp] at eq
  exact fixed _ eq

inductive Form (U : Nat) (env : Scope (Names N) Γ) (c : Name) (ls : List VLevel) :
    T (Names N) Γ head → Prop where
  | exact {h : T (Names N) Γ head} : env.constantAt c ls = h → Form U env c ls h
  | omitted {f : T (Names N) Γ head} {m : T (Names N) Γ level} {v : VLevel} :
      env.constantAt c ls = recursor f (zeroAt noSorts) → Fixed env f →
      v.WF U → VLevel.zero ≈ v → env.universeAt v = m → Form U env c ls (recursor f m)

theorem Form.move (read : Form U env c ls h) (σ : Map (Names N) Γ Δ)
    (levels : ∀ u, apply σ (env.universeAt u) = out.universeAt u)
    (same : ∀ c ls, apply σ (env.constantAt c ls) = out.constantAt c ls) :
    Form U out c ls (apply σ h) := by
  cases read with
  | exact eq => exact .exact ((same _ _).symm.trans (congrArg (apply σ) eq))
  | omitted eq fixed valid equivalent value =>
    exact .omitted ((same _ _).symm.trans (congrArg (apply σ) eq)) (fixed.move σ same)
      valid equivalent ((levels _).symm.trans (congrArg (apply σ) value))

theorem Form.unique (x : Form U env c ls h) (y : Form U dst d ms h)
    (same : env.constantAt = dst.constantAt) :
    env.constantAt c ls = dst.constantAt d ms := by
  cases x with
  | exact l =>
    cases y with
    | exact r => exact l.trans r.symm
    | omitted r fixed _ _ _ =>
      rw [same] at l
      rw [same,l,r,fixed.here l]
  | omitted l fixed _ _ _ =>
    cases y with
    | exact r =>
      rw [← same] at r
      rw [← same,l,r,fixed.here r]
    | omitted r _ _ _ _ => exact l.trans r.symm

theorem Form.recursorAt (read : Form U env c ls (recursor f m)) :
    ∃ k, env.constantAt c ls = recursor f k := by
  cases read with
  | exact eq => exact ⟨_,eq⟩
  | omitted eq _ _ _ _ => exact ⟨_,eq⟩

end
end FixedTarget
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
