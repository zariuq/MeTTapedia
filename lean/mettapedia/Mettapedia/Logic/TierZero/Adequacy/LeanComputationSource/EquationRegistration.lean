module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorDeployment
public import Mettapedia.Languages.Lean.Spec.Versions.FamilyPositions
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The equation enabled by an actual constructor

The earlier releases use the block equations. The feature-based release tests the actual major family before registration. A copied auxiliary recursor can therefore be inactive in a block with other active recursors.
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

namespace EquationRegistration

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

/-- Safety comes from the declaration, not from the generator's
default for a bare equation. -/
def row (r : Request) (q : Policy) (i : Nat) (c : Slot) : Spec.Equation :=
  {q.equation r.d i c.family c.ctor with isUnsafe := r.isUnsafe}

theorem tagged (here : (ConstructorOrder.table r.d)[idx]? = some slot)
    (active : q.computes = true) :
    (majorName r.d slot.family,row r q idx slot) ∈ q.tagged r.d r.isUnsafe := by
  rw [Policy.tagged,ite_eq_left active]
  exact List.mem_map.mpr ⟨(slot.entry,idx),
    List.mk_mem_zipIdx_iff_getElem?.mpr (ConstructorOrder.located here),rfl⟩

theorem declared (p : Page M h .v438 r) :
    r.tagged = p.policy.tagged r.d r.isUnsafe := by
  obtain ⟨a,as',explicit,_,_⟩ := p.input.shape.2
  have found := p.read
  simp [RowPermissions.choices,explicit] at found
  rw [Request.tagged,explicit,PublicPage.Page.policy,PublicLicence.select,← found]

theorem exact_row (release : Extension α r v h s)
    (here : (ConstructorOrder.table r.d)[idx]? = some slot)
    (active : page.policy.computes = true)
    (major : s.allow Features.large (majorName r.d slot.family) = true) :
    s.equations (row r page.policy idx slot) := by
  have member := tagged here active
  cases release with
  | earlier closed block =>
    rw [previous,Revision.Theory.legacy_equations]
    have used := List.mem_map_of_mem (f := Prod.snd) member
    rw [Recursors.erase_tags] at used
    change row r (Recursors.inferred r.d) idx slot ∈
      (Recursors.inferred r.d).equations r.d r.isUnsafe at used
    rw [Recursors.legacy_equations] at used
    rw [Block.blockEqns,List.map_append]
    exact .inr (List.mem_append_left _ used)
  | @revised t ok basis =>
    have current : (addFamily t r).revision = .v438 := ok.revision
    have allowed : (majorName r.d slot.family,row r page.policy idx slot) ∈
        r.active (r.extend t.index) := by
      apply List.mem_filter.mpr
      refine ⟨?_,?_⟩
      · rw [declared (p := page)]
        exact member
      · rw [Theory.allow,current] at major
        exact major
    exact ⟨.recursor _,.inr ⟨_,rfl,allowed⟩,Family.activated ok allowed⟩

/-- An original member of a mutual family obtains its own flag
at the corresponding position. A copied auxiliary member can
instead be governed by an earlier container. -/
theorem original (release : Extension α r v h s) (active : page.policy.computes = true)
    {i : Nat} (original : i < r.d.norig) :
    s.allow Features.large (majorName r.d i) = true := by
  rw [majorName,r.d.containerOf_of_lt_norig original]
  cases release with
  | earlier => rfl
  | @revised t ok basis =>
    have shape := page.input.shape
    have inside : i < r.d.types.length := lt_of_lt_of_le original r.d.norig_le_ntypes
    have atType := List.getElem?_eq_getElem inside
    obtain ⟨a,as',explicit,_,_⟩ := shape.2
    obtain ⟨first,f,found,here,uniform,_⟩ := RowPermissions.declared shape atType
    have same := Option.some.inj (found.symm.trans page.read)
    subst first
    simp only [RowPermissions.choices,explicit] at here
    simp only [Features.uniform,Bool.and_eq_true,beq_iff_eq] at uniform
    have flag := FamilyPositions.allows (basis.family ok) ok explicit atType original here Features.large
    rw [InductDecl.typeName,atType,Option.map_some,Option.getD_some,flag,← uniform.1.2]
    exact active

theorem checked (release : Extension α r v h s)
    (here : (ConstructorOrder.table r.d)[idx]? = some slot)
    (active : page.policy.computes = true)
    (major : s.allow Features.large (majorName r.d slot.family) = true) :
    s.equations (row r page.policy idx slot) ∧ s.RuleTyped (row r page.policy idx slot) :=
  ⟨exact_row page release here active major,
    RecursorEquations.row (RecursorDeployment.installed page release) (ConstructorOrder.located here)⟩

end EquationRegistration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
