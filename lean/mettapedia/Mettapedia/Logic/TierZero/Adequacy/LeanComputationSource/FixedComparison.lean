module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FixedDirectory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.GeneratedHeads

/-!
# Recovering the argument vector on the right of a head comparison

The proof reads an arbitrary public directory at its actual addresses.
It covers fixed, leading and second target coordinates, and the bare
fallback for short argument lists. The right coordinate in a fixed
call is observed up to level equivalence and is absent from the
reference argument vector.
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
open FamilyFormation.WrittenOut (T)
open UnseenValues (head)
open Files (Names)
open QuotientMembers (member recursor)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open FieldIndices (Scope)
open Spec

namespace FixedTarget

noncomputable section

variable {N : Type} {Γ : List (Ty H Empty)} {U : Nat} {env : Scope (Names N) Γ}
    {h : T (Names N) Γ head} {c : Name} {ls ms : List VLevel}

open PublicDirectory (Book)
open HeadLevels (spine)
open HeadDirectory (order Site Target)
open FieldIndices.Scope (position)

variable {D : Book N} {a : N} {j : Nat} {us vs : List VLevel} {u : VLevel}

open GuardedPremises (Facts)
open Articles (Judged)
open Ordinary (From)
open Files (Issued)
open HeadComparison (Related)
open UnseenValues (sameHead)

variable {R : CoreReadback.Book N U} {reader : ReadbackScope.Reader N U R.names}
    {hs : Facts Judged (Names N) Γ} {locals : List LocalDecl} {k : T (Names N) Γ head}
    {s : Site}

theorem short {mode : Target} (missing : mode.split ls = none)
    (size : ls.length = ms.length) : mode.split ms = none := by
  cases mode with
  | fixed => cases missing
  | first => cases ls <;> cases ms <;> first | rfl | cases size | cases missing
  | second =>
    match ls, ms with
    | [],[] | [_],[_] => rfl
    | [],_::_ | _::_,[] | [_],_::_::_ => simp at size
    | _::_::_,_ => cases missing

def Reading (U : Nat) (env : Scope (Names N) Γ) (c : Name) (ls : List VLevel)
    (k : T (Names N) Γ head) :=
  ∃ ms : List VLevel, HeadDirectory.Good U ms ∧ List.Forall₂ (· ≈ ·) ls ms ∧ Form U env c ms k

variable (ctx : R.Context env hs locals reader)
include ctx

theorem plain (notRec : ∀ j, s ≠ .part (.recursor j)) (wf : HeadDirectory.Good U ls)
    (rel : Related R.old hs
      (Site.finish (spine env.universeAt a ls) (env.universeAt .zero) s) k) :
    ∃ ms : List VLevel, HeadDirectory.Good U ms ∧ List.Forall₂ (· ≈ ·) ls ms ∧
      Site.finish (spine env.universeAt a ms) (env.universeAt .zero) s = k := by
  cases s with
  | ordinary => exact ReadbackSpine.agreement ctx.toState wf rel.compare
  | quotientInduction =>
    cases rel with
    | inductionAt base =>
      cases base with
      | former names =>
        obtain ⟨ms,valid,pair,rfl⟩ := ReadbackSpine.agreement ctx.toState wf names.compare
        exact ⟨ms,valid,pair,rfl⟩
  | part role =>
    cases role with
    | recursor _ => exact (notRec _ rfl).elim
    | member j =>
      cases rel with
      | former names =>
        obtain ⟨ms,valid,pair,rfl⟩ := ReadbackSpine.agreement ctx.toState wf names.compare
        exact ⟨ms,valid,pair,rfl⟩
    | ctor j i =>
      cases rel with
      | data base =>
        cases base with
        | former names =>
          obtain ⟨ms,valid,pair,rfl⟩ := ReadbackSpine.agreement ctx.toState wf names.compare
          exact ⟨ms,valid,pair,rfl⟩

variable (layout : Layout D env)
include layout

theorem target (found : D.address c = (a,.part (.recursor j))) (wf : HeadDirectory.Good U ls)
    (splitAt : (D.target a j).split ls = some (us,u))
    (rel : Related R.old hs
      (recursor (member (spine env.universeAt a us) (position j)) (env.universeAt u)) k) :
    Reading U env c ls k := by
  obtain ⟨body,motive⟩ := Target.good wf splitAt
  cases rel with
  | eliminate base levels =>
    cases base with
    | former names =>
      obtain ⟨vs,valid,pair,rfl⟩ := ReadbackSpine.agreement ctx.toState body names.compare
      obtain ⟨v,good,equiv,rfl⟩ := GeneratedHeads.alternate ctx motive levels
      have call (ms : List VLevel) (q : VLevel) (atMode : (D.target a j).split ms = some (vs,q)) :
          env.constantAt c ms = recursor (member (spine env.universeAt a vs) (position j)) (env.universeAt q) := by
        rw [layout,render,found]
        simp only [order,atMode]
        rfl
      cases mode : D.target a j with
      | fixed =>
        rw [mode,Target.split] at splitAt
        cases splitAt
        have atZero := call vs .zero (by rw [mode]; rfl)
        rw [ctx.scale.zero] at atZero
        exact ⟨vs,valid,pair,.omitted atZero (layout.fixed ctx.scale.zero mode vs) good equiv rfl⟩
      | first =>
        rw [mode] at splitAt
        cases ls with
        | nil => cases splitAt
        | cons =>
          cases splitAt
          exact ⟨v::vs,List.forall_mem_cons.mpr ⟨good,valid⟩,.cons equiv pair,
            .exact (call _ _ (by rw [mode]; rfl))⟩
      | second =>
        rw [mode] at splitAt
        match ls with
        | [] | [_] => cases splitAt
        | x::y::xs =>
          cases splitAt
          cases pair with
          | @cons _ z _ zs first rest =>
            obtain ⟨whereZ,others⟩ := List.forall_mem_cons.mp valid
            exact ⟨z::v::zs,List.forall_mem_cons.mpr ⟨whereZ,List.forall_mem_cons.mpr ⟨good,others⟩⟩,
              .cons first (.cons equiv rest),.exact (call _ _ (by rw [mode]; rfl))⟩

theorem Layout.right (wf : HeadDirectory.Good U ls)
    (same : From (Issued R.old) ⟨Γ,hs,sameHead (env.constantAt c ls) k⟩) :
    Reading U env c ls k := by
  rw [layout,render] at same
  generalize found : D.address c = slot at same
  obtain ⟨a,s⟩ := slot
  cases splitAt : (order D.target a s).split ls with
  | none =>
    rw [splitAt] at same
    obtain ⟨ms,valid,pair,rfl⟩ := ReadbackSpine.agreement ctx.toState wf same
    refine ⟨ms,valid,pair,.exact ?_⟩
    rw [layout,render,found,short splitAt pair.length_eq]
  | some p =>
    rw [splitAt] at same
    by_cases recAt : ∃ j, s = .part (.recursor j)
    · obtain ⟨j,rfl⟩ := recAt
      exact target ctx layout found wf splitAt (HeadComparison.related ctx.locals same)
    have plainAt : order D.target a s = .fixed := by
      cases s with
      | part role =>
        cases role with
        | recursor j => exact (recAt ⟨j,rfl⟩).elim
        | member | ctor => rfl
      | ordinary | quotientInduction => rfl
    rw [plainAt,Target.split] at splitAt
    cases splitAt
    obtain ⟨ms,valid,pair,rfl⟩ := plain ctx (s := s) (a := a)
      (fun j h => recAt ⟨j,h⟩) wf (HeadComparison.related ctx.locals same)
    refine ⟨ms,valid,pair,.exact ?_⟩
    rw [layout,render,found,plainAt,Target.split]

end
end FixedTarget
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
