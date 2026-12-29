module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorImport
public import Mettapedia.Languages.Lean.Spec.FamilyBasis
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recursors in the receiving theory after admission

First install the checked type. Only then add the equations of the declaration, filtered by the applicable release. Transport to that later theory uses its actual extension and preserves all previous observations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace RecursorDeployment

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open CodedDerivations
open Lean4Lean (VLevel)
open Spec
open Revision
open Revision.Layout (Permissions Request Verified)
open PublicPage (Page)
open RecursorApplication (Installed)
open Block (typeInfos blockEqns)
open MotiveSpecialization (arguments)
open Ordinary (params context)
open Files (Names Issued)
open IndependentWitnesses (Piece)
open MixedAnswers (Spelled)
open RecursorScope (issued)
open RecursorImport (call)
open IssuedRecursor (update)
open SelectedSpine (Host)
open ContextualAnswer (Selected)
open UnseenValues (convert)
open DeclarationOrder (Library)

variable {N : Type} {M : Places N} {t s h : Revision.Theory} {α : AxiomPolicy}
    {r : Request} {q : Recursors.Policy} {pg : ProjGuardPolicy} {index : Permissions}
    {E : Env} {eqs : Spec.Equation → Prop} {v : Revision}

theorem extend (installed : Installed t r q) (growth : Grows t s)
    (closed : EnvClosed s.visible s.equations) :
    Installed s r q :=
  ⟨installed.toData.grow growth closed,fun i m => growth.visible.lookup (installed.read i m)⟩

def previous (pg : ProjGuardPolicy) (E : Env) (eqs : Spec.Equation → Prop) (r : Request) :=
  Revision.Theory.legacy pg (r.after E) fun df => eqs df ∨ df ∈ blockEqns r.d r.isUnsafe

/-- Only families meeting the declaration conditions of the corresponding
release generate a transition. The middle context contains type formers
but no recursors of the new family. -/
inductive Extension (α : AxiomPolicy) (r : Request) :
    Revision → Revision.Theory → Revision.Theory → Prop where
  | earlier {pg : ProjGuardPolicy} {E : Env} {eqs : Spec.Equation → Prop} {index : Permissions} :
      EnvClosed E eqs → Verified .v436 pg α E eqs r index →
      Extension α r .v436
        (.legacy pg ((typeInfos r.d r.isUnsafe).foldl Env.extend E) eqs) (previous pg E eqs r)
  | revised {t : Revision.Theory} :
      t.Valid → FamilyBasis.Basis α t r →
      Extension α r .v438 (t.append (typeInfos r.d r.isUnsafe)) (addFamily t r)

theorem input (release : Extension α r v h s) : NestedOwners.Input h v r := by
  cases release with
  | earlier closed block => exact NestedOwners.previous block closed
  | revised ok basis => exact NestedOwners.revised (basis.family ok) ok

theorem earlier (closed : EnvClosed E eqs) (block : Verified .v436 pg α E eqs r index) :
    Installed (previous pg E eqs r) r (Recursors.inferred r.d) := by
  refine extend (RecursorApplication.earlier closed block) ?_ ?_
  · exact ⟨rfl,rfl,Env.LE.refl _,fun _ _ h => h,fun _ _ h => ⟨h.1,.inl h.2⟩⟩
  · rw [previous,Revision.Theory.legacy_equations]
    exact TypedDeclStep.envClosed closed block.legacy

theorem installed (page : Page M h v r) (release : Extension α r v h s) :
    Installed s r page.policy := by
  cases release with
  | earlier closed block => exact earlier closed block
  | revised ok basis =>
    have family := basis.family ok
    have current := (family.publish ok (RecursorEquations.revised ok family)).2
    exact extend (RecursorApplication.revised ok family (RecursorImport.exact_records page))
      (Revision.Theory.grows_contribute ..) current.hidden

variable (page : Page M h v r) (a : N) (old : Library N)
    (search : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N)))
    {u w : VLevel} {i : Nat} {p : Articles.Policy}

include search in
theorem published (release : Extension α r v h s)
    (args : ContainerParameters.Available r.d) (safe : r.isUnsafe = false)
    (ordered : (old.map Prod.fst).Nodup) (fresh : a ∉ old.map Prod.fst)
    (uses : Execution.Uses search p old page.line)
    (inside : i < r.d.ntypes) (left : u.WF r.d.uvars) (right : w.WF r.d.uvars)
    (same : page.policy.large = true → u ≈ w)
    (ok : DisplayedRecursor.CanUse s r.d page.policy (arguments r.d page.policy u)) :
    Piece M (update page a old) s r.d.uvars .safe (issued page a) (context N r.d.uvars) []
      (call page u i) (call page w i) (PublicAnswers.signature page u i) :=
  RecursorImport.selected page a old search (installed page release) args safe ordered fresh uses
    inside left right same ok

include search in
theorem checked (release : Extension α r v h s)
    (args : ContainerParameters.Available r.d) (safe : r.isUnsafe = false)
    (ordered : (old.map Prod.fst).Nodup) (fresh : a ∉ old.map Prod.fst)
    (uses : Execution.Uses search p old page.line)
    (inside : i < r.d.ntypes) (left : u.WF r.d.uvars) (right : w.WF r.d.uvars)
    (same : page.policy.large = true → u ≈ w)
    (ok : DisplayedRecursor.CanUse s r.d page.policy (arguments r.d page.policy u)) :
    Spelled (issued page a) (call page u i) (call page w i) (PublicAnswers.signature page u i)
      (fun x y T => ∀ F : Host N, Selected F (Issued (update page a old))
        ⟨params r.d.uvars,context N r.d.uvars,convert x y T⟩) ∧
    Spec.TypedDefEq true s.guard s.visible s.equations r.d.uvars .safe []
      (call page u i) (call page w i) (PublicAnswers.signature page u i) :=
  RecursorImport.receive page a old search (installed page release) args safe ordered fresh uses
    inside left right same ok

end RecursorDeployment
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
