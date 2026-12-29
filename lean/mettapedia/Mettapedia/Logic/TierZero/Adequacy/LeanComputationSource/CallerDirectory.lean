module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.CallerLevels
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IssuedDirectory

/-!
# Specialization of the entire public dictionary

The universe arguments of a quotient lift and a large eliminator
are in different orders. Taking a subvector in either order commutes
with substitution. This includes the raw fallback on short inputs.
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
open Lean4Lean (VLevel)
open MotiveReading (reindex)
open ReadbackSpecialization (Agrees)
open RecursorSubstitution (Map apply under_apply)
open UnseenValues (expr)
open ScopedConstructors (Owners liftOwners)
open Determined (Telescope)
open CodedDerivations (Places)
open Ordinary (params)
open HeadLevels (spine)
open UnseenValues (head level)
open LevelTransport (assignment)
open PublicDirectory (Book)
open HeadDirectory (Site Target order)
open QuotientMembers (member recursor constructorOf)
open FieldIndices.Scope (position)

namespace CallerLevels

noncomputable section

variable {N : Type} {Γ Δ : List (Ty H Empty)} {us : List VLevel} {n : Nat}

theorem finish (σ : Map (Names N) Γ Δ) (h : T (Names N) Γ head)
    (u : T (Names N) Γ level) (s : Site) :
    apply σ (Site.finish h u s) = Site.finish (apply σ h) (apply σ u) s := by
  have move (j : Nat) : apply σ (member h (position j)) = member (apply σ h) (position j) :=
    congrArg (member (apply σ h)) (RecursorSubstitution.position σ j)
  cases s with
  | ordinary | quotientInduction => rfl
  | part role =>
    cases role with
    | member j => exact move j
    | ctor j i => exact congrArg₂ constructorOf (move j) (RecursorSubstitution.position σ i)
    | recursor j => exact congrArg (fun x => recursor x (apply σ u)) (move j)

theorem split (mode : Target) (ls us : List VLevel) :
    mode.split (ls.map (VLevel.inst us)) =
      (mode.split ls).map (fun p => (p.1.map (VLevel.inst us),p.2.inst us)) := by
  cases mode with
  | fixed => rfl
  | first => cases ls <;> rfl
  | second =>
    match ls with
    | [] | [_] | _::_::_ => rfl

variable (M : Places N) (U : Nat) (size : us.length = n)
include size

theorem spine_at (a : N) (ls : List VLevel) :
    apply (assignment (LevelFacts.read M U) us n) (spine (LevelFacts.read M n) a ls) =
      spine (LevelFacts.read M U) a (ls.map (VLevel.inst us)) := by
  rw [spine,spine,ReadbackSpecialization.heads M U size,List.map_reverse]

theorem address (D : Book N) (c : _root_.Lean.Name) (ls : List VLevel) :
    apply (assignment (LevelFacts.read M U) us n) (D.atName M n c ls) =
      D.atName M U c (ls.map (VLevel.inst us)) := by
  rw [Book.atName,Book.atName,HeadDirectory.render,HeadDirectory.render,split]
  cases (order D.target (D.address c).1 (D.address c).2).split ls with
  | none => exact spine_at M U size _ _
  | some p =>
    simp only [Option.map_some,Option.getD_some,HeadDirectory.call,finish,spine_at M U size,
      ReadbackSpecialization.level M U size]

theorem directory (D : Book N) :
    Agrees (assignment (LevelFacts.read M U) us n) us (D.scope M n) (D.scope M U) where
  localAt _ := rfl
  levelAt := ReadbackSpecialization.level M U size
  headAt := address M U size D
  fieldAt := (ReadbackSpecialization.ordinary M D.names U size).fieldAt
  dataAt := (ReadbackSpecialization.ordinary M D.names U size).dataAt

end
end CallerLevels
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
