module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MixedTransport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursiveScope
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EquationRegistration
public import Mettapedia.Languages.Lean.Spec.Versions.MajorControls
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Importing the equation of a public recursor

The table position, universe action and safety bit come from the declaration. Original members use their own permissions. Auxiliary members may need an additional lookup of a container.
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

namespace EquationImport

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
open Ordinary (params context From)
open Files (Names Issued)
open IndependentWitnesses (Piece)
open MixedAnswers (Spelled Compared)
open RecursorScope (issued)
open IssuedRecursor (update)
open SelectedSpine (Host)
open ContextualAnswer (Selected)
open UnseenValues (convert)
open DeclarationOrder (Library)
open RecursorDeployment (Extension previous)
open Recursors (Policy majorName)
open ConstructorOrder (Slot)
open CanonicalRecursion (display)

variable {N : Type} {M : Places N} {t s h : Revision.Theory} {α : AxiomPolicy}
    {r : Request} {q : Recursors.Policy} {v : Revision} {idx : Nat} {slot : Slot}
    (page : Page M h v r)

open EquationRegistration (row)
open GuardedPremises (Facts)
open MixedAnswers (Observation)

variable (a : N) (old : Library N) (u : VLevel)

noncomputable section

/-- Only the equation position and the input declaration are
given here. The derivation and the specialized terms come from
the selected source. -/
theorem reading (used : PublicExtension.Consequences page a old)
    (args : ContainerParameters.Available r.d)
    (wf : u.WF r.d.uvars) (here : (ConstructorOrder.table (display r.d))[idx]? = some slot)
    (active : page.policy.computes = true)
    (major : NestedMajor.Access (r := r) (update page a old) page.src slot.family) :
    let eq := page.policy.equation (display r.d) idx slot.family slot.ctor
    let vector := arguments r.d page.policy u
    Spelled (issued page a) (eq.lhs.instL vector) (eq.rhs.instL vector) (eq.type.instL vector)
      fun l b A => Observation (update page a old) (context N r.d.uvars) (convert l b A) := by
  obtain ⟨out,⟨read,source⟩,_⟩ := used.computes u wf idx slot here active major
  obtain ⟨left,right,ty⟩ := RecursiveScope.rendered page a u args here active read
  exact ⟨_,_,_,left,right,ty,MixedAnswers.observe M used.distinct (fun _ x => x) source⟩

theorem canonical (used : PublicExtension.Consequences page a old)
    (args : ContainerParameters.Available r.d) (uniform : DisplayedRecursor.Canonical r.d)
    (wf : u.WF r.d.uvars) (here : (ConstructorOrder.table r.d)[idx]? = some slot)
    (active : page.policy.computes = true)
    (major : NestedMajor.Access (r := r) (update page a old) page.src slot.family) :
    let eq := row r page.policy idx slot
    let vector := arguments r.d page.policy u
    Spelled (issued page a) (eq.lhs.instL vector) (eq.rhs.instL vector) (eq.type.instL vector)
      fun l b A => Observation (update page a old) (context N r.d.uvars) (convert l b A) := by
  have matchTable : (ConstructorOrder.table (display r.d))[idx]? = some slot := by
    rwa [DisplayedRecursor.fixed uniform]
  have source := reading page a old u used args wf matchTable active major
  rw [DisplayedRecursor.fixed uniform] at source
  exact source

/-- The selected source, the visible reference equations, the
safety bit and the actual level arity have one common slot. -/
theorem enabled (release : Extension α r v h s) (used : PublicExtension.Consequences page a old)
    (args : ContainerParameters.Available r.d) (uniform : DisplayedRecursor.Canonical r.d)
    (safe : r.isUnsafe = false) (wf : u.WF r.d.uvars) (here : (ConstructorOrder.table r.d)[idx]? = some slot)
    (active : page.policy.computes = true)
    (major : NestedMajor.Access (r := r) (update page a old) page.src slot.family)
    (licensed : s.allow Features.large (majorName r.d slot.family) = true) :
    MixedTransport.Enabled (update page a old) s r.d.uvars .safe (issued page a) (context N r.d.uvars)
      (row r page.policy idx slot) (arguments r.d page.policy u) := by
  obtain ⟨selected,formed⟩ := EquationRegistration.checked page release here active licensed
  refine ⟨selected,?_,formed.levels,DisplayedRecursor.well_formed _ _ wf,
    MotiveSpecialization.count _ _ _,canonical page a old u used args uniform wf here active major⟩
  change r.isUnsafe = true → _
  rw [safe]
  nofun

variable (search : Host N) {p : Articles.Policy}
include search in
theorem original (release : Extension α r v h s)
    (args : ContainerParameters.Available r.d) (uniform : DisplayedRecursor.Canonical r.d)
    (safe : r.isUnsafe = false) (ordered : (old.map Prod.fst).Nodup) (fresh : a ∉ old.map Prod.fst)
    (uses : Execution.Uses search p old page.line)
    (wf : u.WF r.d.uvars) (here : (ConstructorOrder.table r.d)[idx]? = some slot)
    (active : page.policy.computes = true) (ordinary : slot.family < r.d.norig) :
    MixedTransport.Enabled (update page a old) s r.d.uvars .safe (issued page a) (context N r.d.uvars)
      (row r page.policy idx slot) (arguments r.d page.policy u) := by
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have used := PublicExtension.selected page a old C search safe ordered fresh uses
  exact enabled page a old u release used args uniform safe wf here active
    (NestedMajor.ordinary _ _ ordinary) (EquationRegistration.original page release active ordinary)

/-- The extension is checked at the actual point of publication.
An equation admitted for a copied constructor can disappear when
only the earlier container's permission is changed. -/
theorem hidden_auxiliary (env : Scope (Names N) []) (hs : Facts Judged (Names N) [])
    (us : List VLevel) :
    ¬ MixedTransport.Enabled old (Core.result Revision.Theory.empty MajorControls.mixed)
      0 .safe env hs MajorControls.auxRule us :=
  MixedTransport.Enabled.disabled MajorControls.activated.2

end

end EquationImport
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
