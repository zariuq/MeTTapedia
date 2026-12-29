module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FixedTarget
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerDirectory

/-!
# Fixed recursor positions in a public directory

The address and member number determine whether an extra universe
argument is present. Substituting for the surrounding variables
can change the level expressions but cannot change that address.
A fallback caused by a missing argument has a bare name.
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
open QuotientMembers (member recursor)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open FieldIndices (Scope)
open Spec

namespace FixedTarget

noncomputable section

variable {N : Type} {Γ Δ : List (Ty H Empty)} {U : Nat} {env : Scope (Names N) Γ}
    {f h : T (Names N) Γ head} {m : T (Names N) Γ level} {c : Name} {ls : List VLevel}

open CodedDerivations (Places)
open PublicDirectory (Book)
open HeadLevels (spine fromOutside)
open HeadDirectory (order Site Target)
open FieldIndices.Scope (position)
open UnseenValues (atLevel expr)
open ReadbackSpecialization (Layers)
open Elimination (under)

variable {D : Book N} {M : Places N} {a b : N} {j : Nat} {L : VLevel → T (Names N) Γ level}
    {us vs : List VLevel} {u : VLevel}

def render (D : Book N) (L : VLevel → T (Names N) Γ level) (c : Name) (ls : List VLevel) :
    T (Names N) Γ head :=
  match (order D.target (D.address c).1 (D.address c).2).split ls with
  | none => spine L (D.names.names c) ls
  | some (us,u) => Site.finish (spine L (D.address c).1 us) (L u) (D.address c).2

def Layout (D : Book N) (env : Scope (Names N) Γ) :=
  ∀ c ls, env.constantAt c ls = render D env.universeAt c ls

theorem Layout.start (D : Book N) (M : Places N) (U : Nat) : Layout D (D.scope M U) := by
  intro c ls
  change D.atName M U c ls = render D (LevelFacts.read M U) c ls
  rw [Book.atName,HeadDirectory.render,render]
  cases (order D.target (D.address c).1 (D.address c).2).split ls <;> rfl

theorem outside (σ : Map (Names N) Γ Δ) (L : VLevel → T (Names N) Γ level)
    (a : N) (us : List VLevel) :
    apply σ (fromOutside L a us) = fromOutside (fun u => apply σ (L u)) a us := by
  induction us with
  | nil => rfl
  | cons u us ih => exact congrArg (fun h => atLevel h (apply σ (L u))) ih

theorem move (σ : Map (Names N) Γ Δ) (L : VLevel → T (Names N) Γ level)
    (D : Book N) (c : Name) (ls : List VLevel) :
    apply σ (render D L c ls) = render D (fun u => apply σ (L u)) c ls := by
  rw [render,render]
  cases (order D.target (D.address c).1 (D.address c).2).split ls with
  | none => exact outside σ L _ _
  | some p => simp only [CallerLevels.finish,spine,outside]

theorem Layout.push (layout : Layout D env) : Layout D env.push := by
  intro c ls
  change under (env.constantAt c ls) = _
  rw [layout]
  have result := move (Δ := expr :: Γ) (fun _ x => .var (.succ x)) env.universeAt D c ls
  unfold apply at result
  simp only [bind_var_eq_rename] at result
  exact result

theorem Layout.layers (path : Layers (D.scope M U) env) : Layout D env := by
  induction path with
  | start => exact .start _ _ _
  | push _ ih => exact ih.push

theorem address (same : fromOutside L a us = fromOutside L b vs) : a = b := by
  induction us generalizing vs with
  | nil => cases vs <;> cases same; rfl
  | cons u us ih =>
    cases vs with
    | nil => cases same
    | cons v vs =>
      have prior {g g' : T (Names N) Γ head} {m m' : T (Names N) Γ level}
          (eq : atLevel g m = atLevel g' m') : g = g' := by cases eq; rfl
      exact ih (prior same)

theorem exposed (same : render D L c ls = recursor (member (spine L a us) (position j)) m) :
    D.address c = (a,.part (.recursor j)) ∧ ∃ vs u, (D.target a j).split ls = some (vs,u) ∧ L u = m := by
  rw [render] at same
  generalize D.address c = x at same ⊢
  obtain ⟨b,s⟩ := x
  cases splitAt : (order D.target b s).split ls with
  | none =>
    rw [splitAt] at same
    have impossible := HeadDirectory.bare (s := .part (.recursor j)) (u := m)
      (h := spine L a us) L same
    cases impossible
  | some p =>
    rw [splitAt] at same
    cases s with
    | ordinary =>
      have impossible := HeadDirectory.bare (s := .part (.recursor j)) (u := m)
        (h := spine L a us) L same
      cases impossible
    | quotientInduction => cases same
    | part role =>
      cases role with
      | member | ctor => cases same
      | recursor k =>
        obtain ⟨heads,level⟩ := HeadDirectory.recursor_parts
          (f := member (spine L b p.1) (position k)) (x := L p.2) same
        obtain ⟨base,rfl⟩ := HeadDirectory.member_parts heads
        obtain rfl := address base
        exact ⟨rfl,p.1,p.2,splitAt,level⟩

theorem Layout.fixed (layout : Layout D env) (zero : env.universeAt .zero = zeroAt noSorts)
    (mode : D.target a j = .fixed) (us : List VLevel) :
    Fixed env (member (spine env.universeAt a us) (position j)) := by
  intro Ω σ c ls m eq
  have shift : apply σ (member (spine env.universeAt a us) (position j)) =
      member (spine (fun u => apply σ (env.universeAt u)) a us) (position j) :=
    congrArg₂ member (outside σ _ _ _) (RecursorSubstitution.position σ j)
  rw [layout,move,shift] at eq
  obtain ⟨_,vs,u,splitAt,rfl⟩ := exposed eq
  rw [mode,Target.split] at splitAt
  cases splitAt
  rw [zero]
  rfl

end
end FixedTarget
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
