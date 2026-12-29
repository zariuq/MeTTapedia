module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NestedReading
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NestedOwners
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpecializedOutput
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The two openings of one nested declaration

An earlier recursor whose motive is constrained to Prop can still
compute. The uniform motive template handles all type questions and
large elimination. The direct opening retains the earlier small
computation equations. Both openings read exactly the same text.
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

namespace NestedDeclaration

open Elimination (block)
open ContainerInstance (shift)
open UnseenValues (head)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.MotiveTemplate (template)
open Spec.Revision.CanonicalRecursion (display)
open FieldIndices (Scope)
open PublishedEnvironment (state publicView)
open MotiveInstance (prepared)
open BlockEnvironment (source)
open MotivePolicy (Ready)
open NestedOpening (Data)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ : List (Ty H Empty)} {d : InductDecl}
    {v : Revision} {r : Revision.Layout.Request} {t : Revision.Theory}
    {hs : Facts Judged B Γ} {mark : Nat → Option Bool} {b : T B Γ block}

theorem opening (src : Scope B Γ) (h : T B Γ head) (fresh : RecursorOpening.Fresh hs)
    (ok : Data d mark) (valid : d.Scoped) (distinct : (PublishedNames.names d).Nodup)
    (members : PublishedNames.Partition d) {types : List InductiveType}
    (ordered : d.types.map InductiveType.indices = types.map InductiveType.indices)
    (clean : ∀ t ∈ types, (ProductFormation.signature t).mentions (PublishedNames.names d) = false)
    (written : NestedOpening.write d mark types (source d src) d.params = some b) :
    Ready src h hs d b := by
  refine ⟨valid,distinct,fresh,?_⟩
  intro l
  have pre : PublicOpening.Prefix hs (state src h l d) publicView
      (source d src) (prepared src h l d) [] d (PublishedNames.names d) 0
      (src.universeAt (BlockNames.target d l)) :=
    ⟨RecursorOpening.initial (MotiveInstance.signature src h l valid distinct) fresh,
      MotiveInstance.visible _ _ _ _,MotiveInstance.names _ _ _ members distinct,rfl,
      MotiveTable.Positions.start,rfl⟩
  have ready := NestedOpening.telescope ok ordered clean (j := 0) rfl (Nat.zero_le _)
    pre written
  rw [PublishedEnvironment.symbolic,PublishedEnvironment.ordinary] at ready
  exact ready

/-- All terminal sorts are read from the actual declaration.
The displayed version changes only the presentation of recursive fields. -/
noncomputable def text (src : Scope B Γ) (r : Revision.Layout.Request) :=
  NestedOpening.write (display r.d) (RowPermissions.marker r)
    r.d.types (source r.d src) r.d.params

variable (input : NestedOwners.Input t v r)
    (free : DisplayBlock.External (PublishedNames.names r.d) r.d)
include input free

theorem data : Data (display r.d) (RowPermissions.marker r) where
  earlier := ContainerAuthority.displayed input.earlier
  parameters := by
    rw [PublishedNames.names,PublishedNames.displayed_entries]
    exact free.parameters
  fields := by
    rw [PublishedNames.names,PublishedNames.displayed_entries]
    exact DisplayBlock.typed free
  permissions := DisplayBlock.permissions input.shape

variable (src : Scope B Γ) (h : T B Γ head)
    (written : text src r = some b) (fresh : RecursorOpening.Fresh hs)
include written fresh

theorem original : Ready src h hs (display r.d) b := by
  refine opening src h fresh (data input free)
    (CanonicalRecursion.scope input.header.scope) ?_ ?_ (types := r.d.types) ?_ ?_ written
  · rw [PublishedNames.displayed_records input.shape]
    exact input.distinct
  · unfold PublishedNames.Partition
    rw [CanonicalRecursion.container,CanonicalRecursion.ntypes,CanonicalRecursion.norig]
    exact PublishedNames.partition input.header
  · simp only [display,List.map_map]; rfl
  · rw [PublishedNames.names,PublishedNames.displayed_entries]
    exact free.indices

theorem generic : Ready src h hs (template (display r.d)) b := by
  refine opening src h fresh (NestedReading.data (data input free) _)
    (NestedOwners.signature src h .zero input).valid (NestedOwners.distinct input)
    (PublishedNames.prepared (PublishedNames.partition input.header))
    (types := r.d.types) ?_ ?_ ?_
  · rw [template,MotiveReading.ordered]
    simp only [display,List.map_map]; rfl
  · rw [PublishedNames.names,PublishedNames.template]
    exact free.indices
  · rw [template,NestedReading.unchanged]
    exact written

end NestedDeclaration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
