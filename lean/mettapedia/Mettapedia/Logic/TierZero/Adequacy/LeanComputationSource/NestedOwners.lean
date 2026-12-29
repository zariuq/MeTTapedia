module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MotivePolicy
public import Mettapedia.Languages.Lean.Spec.Versions.ContainerAuthority
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Owners of a nested inductive declaration

In the same scope the new recursor and the original container must
coexist. Their universe vectors refer to different declarations and
the container can take the new type as an argument.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace NestedOwners

open UnseenValues (head)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.Layout (Request Verified)
open Spec.Revision.CanonicalRecursion (display)
open Spec.Revision.MotiveTemplate (template)
open FieldIndices (Scope)
open MotiveInstance (prepared actual choose)
open BlockNames (Role target pull)
open ConstructorOrder (Slot)
open MotiveTable (member)
open InductiveAdmission (recursorAt)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ : List (Ty H Empty)} {d : InductDecl}
    {v : Revision} {r : Request} {t : Revision.Theory} {l : VLevel}
    {p : AxiomPolicy} {pg : ProjGuardPolicy} {E : Env} {eqs : Spec.Equation → Prop}
    {index : Layout.Permissions} {C : Container} {j i : Nat} {n : Lean.Name}
    {c : Spec.Constructor} {us : List VLevel}

/-- These are consequences of admission, independent of the textual
encoding of the fields and independent of the recursor question. -/
structure Input (t : Revision.Theory) (v : Revision) (r : Request) : Prop where
  header : HeaderStage t r
  shape : Request.Matches v r
  distinct : (r.records.map ConstInfo.name).Nodup
  earlier : ContainerAuthority.External r.d

theorem previous (checked : Verified .v436 pg p E eqs r index) (prior : EnvClosed E eqs) :
    Input (.legacy pg ((Block.typeInfos r.d r.isUnsafe).foldl Env.extend E) eqs) .v436 r :=
  ⟨HeaderStage.ofEarlier checked prior,checked.matchesProfile,checked.distinct,
    ContainerAuthority.previous checked⟩

theorem revised (checked : Revision.Family p t r) (prior : t.Valid) :
    Input (t.append (Block.typeInfos r.d r.isUnsafe)) .v438 r :=
  ⟨HeaderStage.ofCurrent checked prior,checked.shape,checked.distinct,ContainerAuthority.revised checked⟩

abbrev body (r : Request) := template (display r.d)

variable (src : Scope B Γ) (h : T B Γ head) (m : VLevel)

theorem unrelated (free : n ∉ PublishedNames.names d) (us : List VLevel) :
    (actual src h m d).constantAt n us = src.constantAt n us := by
  change choose src h m d n us = _
  rw [choose,BlockNames.outside free]

theorem external (free : n ∉ PublishedNames.names d) (wf : ∀ u ∈ us, u.WF d.uvars) :
    (prepared src h m d).constantAt n (us.map (VLevel.inst d.blockLevels)) =
      src.constantAt n us := by
  change (actual src h m d).constantAt n ((_ : List VLevel).map (VLevel.inst (pull d m))) = _
  rw [unrelated _ _ _ free,BlockNames.external_levels]
  exact BlockEnvironment.constant_agrees d src n wf

variable (input : Input t v r)
include input

theorem distinct : (PublishedNames.names (body r)).Nodup := by
  rw [body,PublishedNames.names,PublishedNames.template]
  change (PublishedNames.names r.d).Nodup
  rw [PublishedNames.records input.shape]
  exact input.distinct

theorem named : PublicRecursors.Named (prepared src h m (body r)) (body r) h :=
  MotiveInstance.names _ _ _ (PublishedNames.prepared (PublishedNames.partition input.header))
    (distinct input)

theorem signature : RecursorOpening.Signature (prepared src h m (body r)) (body r) h
    (src.universeAt m) := by
  have valid : (body r).Scoped := MotiveTemplate.scope _ _
    (CanonicalRecursion.scope input.header.scope)
  have ok := MotiveInstance.signature src h m valid (distinct input)
  rw [show target (body r) m = m from MotivePolicy.target input.shape m] at ok
  exact ok

theorem levels (origin : r.d.containerOf j = some C) :
    ∀ u ∈ C.levels, u.WF (body r).uvars := by
  obtain ⟨ty,atType,kind⟩ := Option.bind_eq_some_iff.mp origin
  obtain ⟨_,wf⟩ := input.header.formed
  have typed := (wf.2.2.2.1 ty (List.mem_of_getElem? atType)).2.2.2
  rw [kind] at typed
  exact typed.1

theorem copied (origin : r.d.containerOf j = some C) :
    let d := body r
    let env := prepared src h m d
    env.constantAt C.name (C.levels.map (VLevel.inst d.blockLevels)) = src.constantAt C.name C.levels ∧
    (∀ i c, (⟨j,i,c⟩ : Slot) ∈ ConstructorOrder.table r.d →
      env.constantAt c.name (C.levels.map (VLevel.inst d.blockLevels)) = src.constantAt c.name C.levels) ∧
    env.constantAt (r.d.recNameOf j) (VLevel.params d.recUvars) =
      recursorAt noSorts (member h j) (src.universeAt m) := by
  have same : PublishedNames.names (body r) = PublishedNames.names r.d := by
    rw [body,PublishedNames.names,PublishedNames.template]; rfl
  have wf := levels input origin
  refine ⟨external src h m (same.symm ▸ ContainerAuthority.copied_type input.earlier origin) wf, ?_, ?_⟩
  · intro i c here
    exact external src h m (same.symm ▸ ContainerAuthority.copied_ctor input.earlier origin here) wf
  · obtain ⟨ty,found,_⟩ := Option.bind_eq_some_iff.mp origin
    have bound : j < (body r).ntypes := by
      rw [body,MotivePolicy.size]
      exact (List.getElem?_eq_some_iff.mp found).1
    have issued := (signature src h m input).constants _ bound
    rw [show (body r).recNameOf = r.d.recNameOf by
      rw [body,template,MotiveTemplate.recursor,CanonicalRecursion.recursor]] at issued
    exact issued

end NestedOwners
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
