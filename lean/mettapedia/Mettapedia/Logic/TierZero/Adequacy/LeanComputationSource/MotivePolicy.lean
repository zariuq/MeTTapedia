module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MotiveInstance
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A public recursor with an independent motive universe

Use the sort and constructors read from the actual declaration.
The recursor template changes only the binding of the motive universe.
The permission to instantiate it is checked by the separate target test.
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

namespace MotivePolicy

open Elimination (block)
open ContainerInstance (shift)
open UnseenValues (head)
open FieldIndices (Scope)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.MotiveTemplate (template)
open Spec.Revision.CanonicalRecursion (display)
open BlockEnvironment (source)
open PublishedEnvironment (state ask publicView)
open PublicOpening (body)
open MotiveInstance (prepared)
open EquationRendering (Writes)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ : List (Ty H Empty)} {d : InductDecl}
    {v : Revision} {r : Revision.Layout.Request} {t : Revision.Theory}
    {hs : Facts Judged B Γ} {w : RowPermissions.Written B Γ}

theorem size (d : InductDecl) : (template (display d)).ntypes = d.ntypes := by
  rw [template,MotiveTemplate.ntypes,CanonicalRecursion.ntypes]

theorem nonempty (shape : Revision.Layout.Request.Matches v r) :
    (display r.d).types ≠ [] := by
  have someType : r.d.types ≠ [] := by
    cases v with
    | v436 => exact shape.2.2.1
    | v438 =>
      obtain ⟨a,more,_,ok,_⟩ := shape.2
      intro contradiction
      have count := ok.length
      rw [contradiction] at count
      cases count
  exact fun empty => someType (List.map_eq_nil_iff.mp empty)

theorem target (shape : Revision.Layout.Request.Matches v r) (m : VLevel) :
    BlockNames.target (template (display r.d)) m = m := by
  rw [BlockNames.target,MotiveTemplate.abstracted _ (nonempty shape),ite_eq_left rfl]

theorem marked (d : InductDecl) :
    RecursorAdmission.marking (B := B) (Γ := Γ) (template (display d)) = RecursorAdmission.marking d := by
  rw [template,MotiveReading.flag,RecursorAdmission.marking,CanonicalRecursion.recursion,
    RecursorAdmission.marking]

section Direct

variable (input : PublicRecursion.Public t v r) (src : Scope B Γ)
    (written : RowPermissions.ordinary (source r.d src) r = some w)
    (h : T B Γ head) (m : VLevel)
include input written

omit written in
theorem unique_names : (PublishedNames.names (template (display r.d))).Nodup := by
  rw [PublishedNames.names,PublishedNames.template]
  change (PublishedNames.names r.d).Nodup
  rw [PublishedNames.records input.shape]
  exact input.distinct

omit written in
theorem scope : (template (display r.d)).Scoped :=
  MotiveTemplate.scope _ _ (CanonicalRecursion.scope input.header.scope)

theorem aligned (fresh : RecursorOpening.Fresh hs) :
    let b := body w.header w.members
    let d := template (display r.d)
    RecursorParameters.Aligned d hs (state src h m d)
      (prepared src h m d) [] 0 (shift head b) b := by
  let d := template (display r.d)
  have known := unique_names input
  have ok := DisplayBlock.data input.header input.shape (PublicRecursion.width r src) input.external written
  rw [← PublicRecursion.same_names] at ok
  have shaped : PublicOpening.Data (BlockNames.names d) (RowPermissions.marker r) d := by
    unfold d template
    rw [MotiveReading.names]
    exact MotiveReading.data ok _
  obtain ⟨header,rows⟩ := DisplayBlock.read input.header (PublicRecursion.width r src) written
  unfold PublicHeader.render at header
  rw [ok.plain,InductDecl.ntypes,List.take_length] at header
  have splitAt : PublishedNames.Partition d := PublishedNames.prepared
    (PublishedNames.partition input.header)
  have visible := MotiveInstance.visible src h m d
  have length : d.norig = d.ntypes := by
    unfold d template
    rw [MotiveTemplate.norig,MotiveTemplate.ntypes]
    exact ok.plain
  rw [PublishedNames.names,PublishedNames.ordinary length] at visible
  have pre : PublicOpening.Prefix hs (state src h m d) publicView
      (source d src) (prepared src h m d) [] d (BlockNames.names d) 0
      (src.universeAt (BlockNames.target d m)) :=
    ⟨RecursorOpening.initial (MotiveInstance.signature src h m (scope input) known) fresh,
      visible,MotiveInstance.names _ _ _ splitAt known,rfl,MotiveTable.Positions.start,rfl⟩
  have ready := PublicOpening.telescope shaped (j := 0)
    (MotiveReading.ordered (display r.d) _)
    (by unfold d template; rw [MotiveReading.names]; exact ok.signatures) rfl (Nat.zero_le _) pre header
      (ms := w.members) (by unfold d template; rw [MotiveReading.members]; exact rows)
  rw [PublishedEnvironment.symbolic,PublishedEnvironment.ordinary] at ready
  exact ready

/-- The opening uses only the input text, the family facts and the
ordered input scopes. The same opening serves every well-positioned
question and every choice of motive universe. -/
structure Ready (src : Scope B Γ) (h : T B Γ head) (hs : Facts Judged B Γ)
    (d : InductDecl) (b : T B Γ block) : Prop where
  scope : d.Scoped
  distinct : (PublishedNames.names d).Nodup
  fresh : RecursorOpening.Fresh hs
  opened : ∀ l, RecursorParameters.Aligned d hs (state src h l d)
    (prepared src h l d) [] 0 (shift head b) b

theorem direct (fresh : RecursorOpening.Fresh hs) :
    Ready src h hs (template (display r.d)) (body w.header w.members) :=
  ⟨scope input,unique_names input,fresh,fun l => aligned input src written h l fresh⟩

end Direct

variable {src : Scope B Γ} {h : T B Γ head} {b : T B Γ block}
    (m : VLevel) (ready : Ready src h hs d b)
include ready

theorem agrees {A : ClosedJudgment Judged B → Prop} (lib : MethodContext.Library A)
    {goal : RecursorQuestions.Request} (valid : goal.valid d)
    (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,ask src h m d b goal out⟩ ↔
      Writes (prepared src h m d) (RecursorQuestions.answered d goal) out := by
  have ok := MotiveInstance.signature src h m ready.scope ready.distinct
  exact (RecursorOpening.agrees lib ok ready.fresh (ready.opened m) valid out).trans
    (and_iff_right (PublishedEnvironment.authorized src h m _))

theorem unique {A : ClosedJudgment Judged B → Prop} (lib : MethodContext.Library A)
    {goal : RecursorQuestions.Request} (valid : goal.valid d) :
    ∃! out, From A ⟨Γ,hs,ask src h m d b goal out⟩ := by
  simp only [agrees m ready lib valid]
  exact MethodPass.writable (RecursorQuestions.closed ready.scope valid)
    (fun i => iff_of_false (by nofun) (Nat.not_lt_zero i))

end MotivePolicy
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
