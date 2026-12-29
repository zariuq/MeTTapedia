module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopedDirectory

/-!
# Method answers in every introduced telescope

The prepared motive environment commutes with weakening. The
calculation of the method therefore gives the same closed output
as at the start of the telescope, at the caller's levels. Here the
method is read directly from the actual demand in the open context.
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
open UnseenValues (head level)
open RecursorSubstitution (apply)
open Files (Names)
open QuotientMembers (member recursor)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open FieldIndices (Scope)
open Spec

open Spec.Revision
open Spec.Revision.Layout (Request)
open FieldIndices.Scope (position)
open Elimination (under)
open CodedDerivations (Places)
open PublicPage (Page)

namespace ScopedDirectory

noncomputable section

variable {N : Type} {Γ : List (Ty H Empty)} {d : InductDecl} {j : Nat} {t : Theory}
    {r : Request} {M : Places N}

open CallerLevels (augment motive Registered)
open PublicDirectory (Book)
open ReadbackSpecialization (Layers)
open LevelTransport (assignment)
open HeadLevels (spine)
open FamilyIndices (outside)
open Ordinary (From)
open ContextualAssumptions (Locals)
open Files (Issued)
open DeclarationOrder (Library)
open GuardedPremises (Facts)
open Articles (Judged)
open MotiveReading (reindex)
open Revision.CanonicalRecursion (display)

variable {hs : Facts Judged (Names N) Γ} {U : Nat} {old : Library N} {env : Scope (Names N) Γ}
    {D : Book N} {a : N} {us : List VLevel} {v : Revision}

open BlockEnvironment (denote)
open Revision.BlockNames (Role)
open MotiveInstance (choose prepared)
open EquationRendering (Writes)
open IssuedDirectory (arguments)
open SpecializedOutput (ruleQuestion)
open ConstructorOrder (Slot)
open QuotientMembers (member recursor)
open RecursiveScope (shape)

variable {j i : Nat} {s : Slot} {m : VLevel} {h : T (Names N) Γ head}

theorem denote_under (h : T (Names N) Γ head) (l : T (Names N) Γ level) (r : Role) :
    denote (under h) (under l) r = under (denote h l r) := by
  cases r with
  | member j => exact (GeneratedHeads.shifted_member h j).symm
  | ctor j i =>
    have moved := GeneratedHeads.shifted_ctor (member h (position j)) i
    rw [GeneratedHeads.shifted_member] at moved
    exact moved.symm
  | recursor j =>
    exact congrArg (fun x => recursor x (under l)) (GeneratedHeads.shifted_member h j).symm

theorem choose_under (env : Scope (Names N) Γ) (h : T (Names N) Γ head)
    (l : VLevel) (d : InductDecl) (c : Name) (vs : List VLevel) :
    choose (outside env) (under h) l d c vs = under (choose env h l d c vs) := by
  classical
  rw [choose,choose]
  cases BlockNames.find c (PublishedNames.entries d) with
  | none => rfl
  | some role =>
    simp only
    split
    · exact denote_under _ _ _
    · rfl

theorem prepared_under (env : Scope (Names N) Γ) (h : T (Names N) Γ head) (l : VLevel) (d : InductDecl) :
    prepared (outside env) (under h) l d = outside (prepared env h l d) := by
  have eq := funext (fun c => funext (choose_under env h l d c))
  rw [prepared,MotiveInstance.actual,eq]
  rfl

section

variable {page : Page M t v r} (known : Registered D a r.d page.policy) (path : Layers (D.scope M U) env)
    (size : us.length = r.d.uvars) (active : page.policy.computes = true)
include known path size active

theorem printed (m : VLevel) (e : Expr) :
    let B := augment (globals env) us m
    (prepared B (spine env.universeAt a us) (motive r.d.uvars) (shape v r.d)).write e =
      (reindex (globals env) (arguments page.policy us m)).write e := by
  dsimp only
  induction path with
  | start => exact CallerLevels.prepared known size U m active e
  | @push Ω before _ ih =>
    have moved : spine before.push.universeAt a us = under (spine before.universeAt a us) :=
      (ReadbackSpecialization.under_head before a _).symm
    rw [globals_push,moved]
    change (prepared (outside (augment (globals before) us m)) _ _ _).write e =
      (outside (reindex (globals before) (arguments page.policy us m))).write e
    rw [prepared_under,FamilyIndices.outside_write,FamilyIndices.outside_write,ih]

end

variable {page : Page M t .v438 r}
    (known : Registered D a r.d page.policy) (path : Layers (D.scope M U) env)
    (size : us.length = r.d.uvars) (active : page.policy.computes = true)
    (plain : r.d.norig = r.d.ntypes) (source : page.src = D.scope M r.d.uvars)
    (locals : Locals hs)
include known path size active plain source locals

theorem rule_iff (m : VLevel) (atSlot : (ConstructorOrder.table (display r.d))[i]? = some s)
    (out : EquationSteps.Equation (Names N) Γ) :
    From (Issued old) ⟨Γ,hs,
      ruleQuestion (spine env.universeAt a us) (env.universeAt m) r.d
        (apply (assignment env.universeAt us r.d.uvars) page.text) s out⟩ ↔
      Writes (reindex (globals env) (arguments page.policy us m))
        (page.policy.equation (display r.d) i s.family s.ctor) out := by
  have large : page.policy.large = true := active
  have answer := SpecializedOutput.rule_iff _ _ (motive r.d.uvars) page.input.shape
    (ready path size plain source locals a m) (MethodContext.issued old) large atSlot out
  rw [CallerLevels.target _ size] at answer
  change _ ↔ Writes (prepared _ _ _ (shape .v438 r.d)) _ _ at answer
  simp only [Writes,printed known path size active] at answer
  exact answer

end
end ScopedDirectory
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
