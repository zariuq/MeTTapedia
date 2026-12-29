module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PrimitiveEquation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EquationImport
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Computing the inputs of a registered constructor equation

The declaration provides its own authorization at the requested
universe. A copied constructor must additionally resolve its major
family. The equation and both endpoints come from the chosen slot.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level head headSays convert sortAt)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open Mettapedia.Languages.Lean
open GuardedPremises (Query Facts)
open Ordinary (From params context)
open CodedDerivations
open Spec Spec.Revision
open Spec.Revision.Layout (Request)
open Spec.Revision.CanonicalRecursion (display)
open Lean4Lean (VLevel)
open Files (Names Issued)
open DeclarationOrder (Library)
open MixedAnswers (Observation Spelled)
open RecursorScope (issued)
open PrimitiveEquation (Row Input)
open MotiveSpecialization (arguments)
open PublicPage (Page)


namespace PrimitiveRecursor

variable {N : Type} {M : Places N} {t : Theory} {r : Request} {v : Revision}
    {old : Library N} {a : N} {u : VLevel} {i : Nat} {s : ConstructorOrder.Slot}
    (page : Page M t v r)

theorem at_slot (ordered : (old.map Prod.fst).Nodup) (present : (a,page.line) ∈ old)
    (args : ContainerParameters.Available r.d) (wf : u.WF r.d.uvars)
    (here : (ConstructorOrder.table (display r.d))[i]? = some s)
    (active : page.policy.computes = true)
    (access : NestedMajor.Access (r := r) old page.src s.family) :
    Row old (issued page a) (context N r.d.uvars)
      (page.policy.equation (display r.d) i s.family s.ctor) (arguments r.d page.policy u) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  obtain ⟨out,written,_⟩ := IssuedRecursor.output page (a := a) (m := u) here active
  have within := SpecializedOutput.valid here
  rw [Spec.Revision.CanonicalRecursion.ntypes] at within
  obtain ⟨left,right,ty⟩ := RecursiveScope.rendered page a u args here active written
  refine ⟨out.left,out.right,out.type,left,right,ty,Input.recursor
    (h := PublicPage.Page.owner M r a) (l := page.result) (m := PublicAnswers.destination page u)
    (e := page.mode) (r := RecursorAdmission.marking r.d) (b := page.text)
    (k := position s.family) (i := position s.ordinal) ?_ ?_ ?_ ?_ ?_⟩
  · exact MixedAnswers.observe M ordered (fun _ m => m) (page.declared C present)
  · exact MixedAnswers.observe M ordered (fun _ m => m) (page.permitted C old u wf)
  · exact MixedAnswers.observe M ordered (fun _ m => m) ((PublicAnswers.rule_iff page a u old here active out).mpr written)
  · exact MixedAnswers.observe M ordered (fun _ m => m) ((page.equation_iff C old).mpr active)
  · exact MixedAnswers.observe M ordered (fun _ m => m)
      (NestedMajor.permitted page.input old page.written within access)

theorem canonical (ordered : (old.map Prod.fst).Nodup) (present : (a,page.line) ∈ old)
    (args : ContainerParameters.Available r.d) (uniform : DisplayedRecursor.Canonical r.d)
    (wf : u.WF r.d.uvars) (here : (ConstructorOrder.table r.d)[i]? = some s)
    (active : page.policy.computes = true)
    (access : NestedMajor.Access (r := r) old page.src s.family) :
    Row old (issued page a) (context N r.d.uvars)
      (EquationRegistration.row r page.policy i s) (arguments r.d page.policy u) := by
  have atDisplay : (ConstructorOrder.table (display r.d))[i]? = some s := by
    rwa [DisplayedRecursor.fixed uniform]
  have result := at_slot page ordered present args wf atDisplay active access
  rw [DisplayedRecursor.fixed uniform] at result
  exact result

theorem original (ordered : (old.map Prod.fst).Nodup) (present : (a,page.line) ∈ old)
    (args : ContainerParameters.Available r.d) (uniform : DisplayedRecursor.Canonical r.d)
    (wf : u.WF r.d.uvars) (here : (ConstructorOrder.table r.d)[i]? = some s)
    (active : page.policy.computes = true) (ordinary : s.family < r.d.norig) :
    Row old (issued page a) (context N r.d.uvars)
      (EquationRegistration.row r page.policy i s) (arguments r.d page.policy u) :=
  canonical page ordered present args uniform wf here active (NestedMajor.ordinary _ _ ordinary)

end PrimitiveRecursor
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
