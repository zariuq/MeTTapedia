module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardInstallation
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Constructing the method tests for the three library groups

The construction uses positions, scoped terms, distinct names and the original declaration text. The reference type check of the recursors is unnecessary for these tests.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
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

namespace StandardMethods

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open ThreeFamilies (Symbol M Base Host env)
open FirstPublication (mode)
open Files (Names Issued)
open Ordinary (From params)
open UnseenValues (zeroAt head)
open DeclaredFeatures (simpleAt)
open Spec (Revision InductDecl eqDecl)
open Spec.StdAxioms (iffDecl)
open Spec.CheckDeclControls (nonemptyDecl)
open QuotientAdmission (eqHeader eqFamily)
open ChoiceAdmission (nonemptyHeader nonemptyFamily)
open PropextAdmission (iffHeader iffFamily)
open InductiveAdmission (Method)
open FormationSpine (Header)
open InductiveFiles (Family body)
open BlockEnvironment (opened source)

noncomputable section

variable {N : Type} {n : Nat} {d : InductDecl} {Δ : List (Ty H Empty)}
    {src : Scope (Names N) (params n)}
    {h : Header (Names N) (params n) Δ} {fs : List (Family (Names N) Δ)}
    {mark : Nat → Option Bool}

/-- Recursion is determined by the fields of the supplied block. -/
theorem method (level : src.universeAt .zero = zeroAt noSorts)
    (distinct : (Spec.Revision.BlockNames.names d).Nodup)
    (valid : d.Scoped) (nonempty : 0 < d.ntypes)
    (data : PublicOpening.Data (Spec.Revision.BlockNames.names d) mark d)
    (inputs : PublicHeader.render (source d src) d = some ⟨_,h⟩)
    (rows : MemberRendering.rows (HeaderScope.push h (source d src)) (HeaderScope.owners h)
      mark d = some fs) :
    Method (From (Issued [])) (Ordinary.context N n) (RecursorAdmission.marking d) (body h fs) := by
  have shape := BlockEnvironment.initial level distinct
  have sig : RecursorOpening.Signature (opened d src .zero) d (.var .zero) (zeroAt noSorts) :=
    ⟨valid,shape.closed,shape.atZero,shape.recursor⟩
  have aligned := PublicOpening.aligned data sig shape.names shape.transfer
    (RecursorAdmission.fresh N n) inputs rows
  have recovered : RecursorAdmission.Inputs d (RecursorAdmission.marking d)
      (opened d src .zero) (body h fs) := ⟨sig,nonempty,aligned⟩
  have yes := (RecursorAdmission.permissions _ d).mp
    (RecursorAdmission.marked (B := Names N) (Γ := params n) d)
  exact (RecursorAdmission.method (old := []) recovered).mpr yes

theorem eq_scope : eqDecl.Scoped := by
  constructor
  · exact ⟨trivial,by decide,trivial⟩
  · intro t h; obtain rfl := List.mem_singleton.mp h
    exact ⟨by decide,trivial⟩
  · intro t h; obtain rfl := List.mem_singleton.mp h
    exact ⟨trivial,by decide,by decide,trivial⟩
  · intro t h; obtain rfl := List.mem_singleton.mp h
    nofun
  · intro c h _; obtain rfl := List.mem_singleton.mp h
    decide +kernel
  · intro c h; obtain rfl := List.mem_singleton.mp h
    trivial
  · intro c h; obtain rfl := List.mem_singleton.mp h
    intro x h; obtain rfl := List.mem_singleton.mp h
    decide +kernel

theorem eq_data : PublicOpening.Data (Spec.Revision.BlockNames.names eqDecl) (fun _ => none) eqDecl := by
  refine ⟨rfl,?_,?_,⟨?_,?_,?_⟩,?_⟩
  · intro a h; rcases List.mem_cons.mp h with rfl | m
    · rfl
    · obtain rfl := List.mem_singleton.mp m; rfl
  · intro t h; obtain rfl := List.mem_singleton.mp h; rfl
  · intro c h; obtain rfl := List.mem_singleton.mp h; rfl
  · intro c h; obtain rfl := List.mem_singleton.mp h; nofun
  · intro c h; obtain rfl := List.mem_singleton.mp h
    intro x h; obtain rfl := List.mem_singleton.mp h; rfl
  · intro _ _ _ _; nofun

theorem eq_method :
    Method (From (Issued [])) (Ordinary.context Symbol 1) (simpleAt noSorts)
      (body eqHeader [eqFamily]) := by
  have param : (source eqDecl (env 1)).universeAt (.param 0) = QuotientAdmission.u0 :=
    (BlockEnvironment.level_agrees eqDecl (env 1) Spec.param0_wf).trans
      (InstalledSignatures.faithful_universe_param0 ThreeFamilies.source.faithful)
  obtain ⟨hdr,rows,_⟩ := InstalledSignatures.eqDecl_exports_eqScheme (source eqDecl (env 1))
    rfl param (EquationPermission.large) (simpleAt noSorts)
  exact method (d := eqDecl) (src := env 1) rfl Spec.eq_names_nodup eq_scope (by decide +kernel)
    eq_data hdr rows


theorem iff_scope : iffDecl.Scoped := by
  constructor
  · exact ⟨trivial,trivial,trivial⟩
  · intro t h; obtain rfl := List.mem_singleton.mp h; trivial
  · intro t h; obtain rfl := List.mem_singleton.mp h; decide +kernel
  · intro t h; obtain rfl := List.mem_singleton.mp h; nofun
  · intro c h _; obtain rfl := List.mem_singleton.mp h; decide +kernel
  · intro c h; obtain rfl := List.mem_singleton.mp h
    exact ⟨⟨by decide +kernel,by nofun⟩,⟨by decide +kernel,by nofun⟩,trivial⟩
  · intro c h; obtain rfl := List.mem_singleton.mp h; nofun

theorem iff_data : PublicOpening.Data (Spec.Revision.BlockNames.names iffDecl)
    (fun _ => some true) iffDecl := by
  refine ⟨rfl,?_,?_,⟨?_,?_,?_⟩,?_⟩
  · intro a h; rcases List.mem_cons.mp h with rfl | m
    · rfl
    · obtain rfl := List.mem_singleton.mp m; rfl
  · intro t h; obtain rfl := List.mem_singleton.mp h; rfl
  · intro c h; obtain rfl := List.mem_singleton.mp h; rfl
  · intro c h; obtain rfl := List.mem_singleton.mp h
    intro f m; rcases List.mem_cons.mp m with rfl | last
    · rfl
    · obtain rfl := List.mem_singleton.mp last; rfl
  · intro c h; obtain rfl := List.mem_singleton.mp h; nofun
  · intro j ty hit b _
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hit)
    exact ⟨rfl,rfl,fun _ => by decide +kernel⟩

theorem iff_method :
    Method (From (Issued [])) (Ordinary.context Symbol 0) (simpleAt noSorts)
      (body iffHeader [iffFamily true]) := by
  obtain ⟨hdr,rows,_⟩ := InstalledSignatures.iffDecl_exports_iffScheme (source iffDecl (env 0))
    rfl true EquationPermission.large (simpleAt noSorts)
  exact method (d := iffDecl) (src := env 0) rfl Spec.StdAxioms.iff_nodup iff_scope
    (by decide +kernel) iff_data hdr rows

theorem ne_scope : nonemptyDecl.Scoped := by
  constructor
  · exact ⟨trivial,trivial⟩
  · intro t h; obtain rfl := List.mem_singleton.mp h; trivial
  · intro t h; obtain rfl := List.mem_singleton.mp h; decide +kernel
  · intro t h; obtain rfl := List.mem_singleton.mp h; nofun
  · intro c h _; obtain rfl := List.mem_singleton.mp h; decide +kernel
  · intro c h; obtain rfl := List.mem_singleton.mp h
    exact ⟨⟨by decide +kernel,by nofun⟩,trivial⟩
  · intro c h; obtain rfl := List.mem_singleton.mp h; nofun

theorem ne_data : PublicOpening.Data (Spec.Revision.BlockNames.names nonemptyDecl)
    (fun _ => none) nonemptyDecl := by
  refine ⟨rfl,?_,?_,⟨?_,?_,?_⟩,?_⟩
  · intro a h; obtain rfl := List.mem_singleton.mp h; rfl
  · intro t h; obtain rfl := List.mem_singleton.mp h; rfl
  · intro c h; obtain rfl := List.mem_singleton.mp h; rfl
  · intro c h; obtain rfl := List.mem_singleton.mp h
    intro f m; obtain rfl := List.mem_singleton.mp m; rfl
  · intro c h; obtain rfl := List.mem_singleton.mp h; nofun
  · intro _ _ _ _; nofun

theorem ne_method :
    Method (From (Issued [])) (Ordinary.context Symbol 1) (simpleAt noSorts)
      (body nonemptyHeader [nonemptyFamily]) := by
  have param : (source nonemptyDecl (env 1)).universeAt (.param 0) = QuotientAdmission.u0 :=
    (BlockEnvironment.level_agrees nonemptyDecl (env 1) Spec.param0_wf).trans
      (InstalledSignatures.faithful_universe_param0 ThreeFamilies.source.faithful)
  obtain ⟨hdr,rows,_⟩ := InstalledSignatures.nonemptyDecl_exports_nonemptyScheme
    (source nonemptyDecl (env 1)) rfl param EquationPermission.unbounded (simpleAt noSorts)
  exact method (d := nonemptyDecl) (src := env 1) rfl CanonicalGroupReplay.nonemptyNew_nodup
    ne_scope (by decide +kernel) ne_data hdr rows

end

end StandardMethods
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
