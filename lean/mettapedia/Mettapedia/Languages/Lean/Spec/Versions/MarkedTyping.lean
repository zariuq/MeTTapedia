module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionFamily

/-!
# Introduction of a body under simultaneous definitions

In the temporary environment a fresh constant has a type and already
has a value. Delta on that constant is consequently insufficient as
evidence for the value's own typing. A body is introduced by its syntax,
including arguments that disappear in a beta step. Only types are
transported by conversion. In particular a type alias defined by a
member of this group can still unfold during type comparison.

The projection rule keeps the field checks of the revision judgment
and requires a recursive introduction of the receiver.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Marked

open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety Name)

def rules (t : Theory) : BodyRules :=
  ⟨t.visible,t.guard,true,t.revision = .v436,(fun n => t.allow Features.projections n = true),
    t.fieldGuard,Derives t⟩

abbrev Body (t : Theory) (U : Nat) (s : DefinitionSafety) :=
  Introduced (rules t) U s

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x A : Expr}

/-- The syntax-directed evidence entails the original typing judgment. -/
theorem Body.typed (h : Body t U s Γ x A) : Derives t U s Γ x x A := by
  induction h with
  | var found => exact .bvar found
  | sort wf => exact .sortDF wf wf rfl
  | const hit ok wf levels size =>
    exact .constDF hit ok wf levels levels size (forall₂_equiv_refl _)
  | app _ _ f a => exact .appDF f a
  | lam _ _ dom body => exact .lamDF dom body
  | pi _ _ dom body => exact .forallEDF dom body
  | letE _ _ _ _ dom value body => exact .letDF dom value body
  | cast _ equality value => exact .defeqDF equality value
  | nat _ hit value =>
    have step := Derives.natLitDF hit value
    exact .trans step (.symm step)
  | string old hit value =>
    have step := Derives.strLitDF old hit value
    exact .trans step (.symm step)
  | projection grant hl hlc hΓT eq hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope
      sort _ hrTys hstepDoms hstepBodies hr0 hsteps hrnext deps hfinal field hallowed obj =>
    exact .projDF grant hl hlc hΓT eq hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope
      sort obj hrTys hstepDoms hstepBodies hr0 hsteps hrnext deps hfinal field hallowed

end Mettapedia.Languages.Lean.Spec.Revision.Marked
