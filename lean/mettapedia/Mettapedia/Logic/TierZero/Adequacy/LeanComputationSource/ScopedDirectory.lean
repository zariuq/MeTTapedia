module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopedLicence
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalShapes

/-!
# Opening a published page beneath a telescope

A public equation is closed with respect to the local term variables
of its caller. The level parameters, owner directory and literal
encodings still live in the caller's context. The restricted scope
below retains these and permits no lookup among the caller's locals.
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
open RecursorSubstitution (apply)
open Files (Names)
open Lean4Lean (VLevel)
open FieldIndices (Scope)
open Spec

open Spec.Revision
open Spec.Revision.Layout (Request)
open ScopedConstructors (Width)
open Elimination (under)
open SelectedSpine (TermAt)
open CodedDerivations (Places)
open PublicPage (Page)

namespace ScopedDirectory

noncomputable section

variable {N : Type} {Γ : List (Ty H Empty)} {n : Nat} {t : Theory} {r : Request} {M : Places N}

open CallerLevels (augment)
open PublicDirectory (Book)
open ReadbackSpecialization (Layers Agrees assigned_push)
open LevelTransport (assignment)
open HeadLevels (spine)
open FamilyIndices (outside)
open Ordinary (params)
open ContextualAssumptions (Locals)
open GuardedPremises (Facts)
open Articles (Judged)
open Revision.CanonicalRecursion (display)
open Revision.MotiveTemplate (template)

variable {hs : Facts Judged (Names N) Γ} {U : Nat} {env : Scope (Names N) Γ} {D : Book N}
    {a : N} {us : List VLevel} {v : Revision} {page : Page M t v r}

def globals (env : Scope (Names N) Γ) := { env with localAt := fun _ => none }

theorem globals_empty (env : Scope (Names N) Γ) (empty : ∀ i, env.localAt i = none) :
    globals env = env := by
  unfold globals
  rw [← funext empty]

theorem globals_push (env : Scope (Names N) Γ) :
    globals env.push = outside (globals env) := rfl

theorem included {root : Scope (Names N) (params U)} (path : Layers root env)
    {e : Expr} {w : TermAt N Γ} (printed : (globals env).write e = some w) :
    env.write e = some w := by
  induction path with
  | start empty => rwa [globals_empty _ empty] at printed
  | @push Ω before _ ih =>
    rw [globals_push,FamilyIndices.outside_write] at printed
    obtain ⟨prior,read,rfl⟩ := Option.map_eq_some_iff.mp printed
    have width : Width (globals before) 0 :=
      fun i => iff_of_false (by nofun) (Nat.not_lt_zero i)
    have closed := (ScopedConstructors.write_iff width e).mp
      (Option.isSome_iff_exists.mpr ⟨prior,read⟩)
    have raised := ScopeShift.push_write before e
    rw [closed.liftN_eq (Nat.zero_le _),ih read] at raised
    exact raised

theorem levels (path : Layers (D.scope M U) env) (size : us.length = n) :
    Agrees (assignment env.universeAt us n) us (D.scope M n) (globals env) := by
  induction path with
  | start => exact CallerLevels.directory M U size D
  | @push Ω before _ ih =>
    constructor
    · exact fun _ => rfl
    · intro l
      rw [assigned_push,ih.levelAt]
      rfl
    · intro c ls
      rw [assigned_push,ih.headAt]
      rfl
    · intro c
      rw [assigned_push,assigned_push]
      exact congrArg (fun t => (under t.1,under t.2)) (ih.fieldAt c)
    · intro l
      rw [assigned_push,ih.dataAt]
      rfl

theorem written (path : Layers (D.scope M U) env) (size : us.length = r.d.uvars)
    (plain : r.d.norig = r.d.ntypes) (source : page.src = D.scope M r.d.uvars) (m : VLevel) :
    NestedDeclaration.text (augment (globals env) us m) r =
      some (apply (assignment env.universeAt us r.d.uvars) page.text) := by
  have agrees := levels path size
  rw [← source] at agrees
  exact CallerLevels.text agrees plain size (fun _ => rfl) m page.written

theorem ready (path : Layers (D.scope M U) env) (size : us.length = r.d.uvars)
    (plain : r.d.norig = r.d.ntypes) (source : page.src = D.scope M r.d.uvars)
    (locals : Locals hs) (a : N) (m : VLevel) :
    MotivePolicy.Ready (augment (globals env) us m) (spine env.universeAt a us) hs
      (template (display r.d)) (apply (assignment env.universeAt us r.d.uvars) page.text) :=
  NestedDeclaration.generic page.input page.external _ _
    (written path size plain source m) (NaturalNames.fresh locals)

end
end ScopedDirectory
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
