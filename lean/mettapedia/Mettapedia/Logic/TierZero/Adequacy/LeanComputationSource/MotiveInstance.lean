module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MotiveReading
public import Mettapedia.Languages.Lean.Spec.Versions.PublishedNames
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Resolving the symbols of a specialized motive

The expected universe vector is computed after specialization. A public
name at another vector cannot supply a local family, constructor or
recursor. External names keep their original interpretation.
In a nested declaration this includes the ordinary names of the
copied container even when new recursors are supplied for it.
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

namespace MotiveInstance

open Elimination (block)
open FieldIndices (Scope)
open UnseenValues (head)
open Mettapedia.Languages.Lean
open Spec.Revision
open Spec.Revision.BlockNames (Role pull target)
open BlockEnvironment (expected denote source)
open PublishedEnvironment (ordinary publicView)
open MotiveReading (reindex)
open RecursorViews (Related)
open EquationRendering (Writes)

variable {B : Frame (Constructor.signature Terms Empty)}
    {Γ : List (Ty H Empty)} {d : InductDecl}

/-- The internal recursor has a coordinate for the target of
its motive. Ordinary family references use just the parameters
of the block. The published arity is checked separately. -/
def vector (d : InductDecl) (l : VLevel) (r : Role) :=
  (expected d r).map (VLevel.inst (pull d l))

theorem member (d : InductDecl) (l : VLevel) (i : Nat) :
    vector d l (.member i) = VLevel.params d.uvars :=
  BlockNames.return_levels _ _

theorem constructor (d : InductDecl) (l : VLevel) (j i : Nat) :
    vector d l (.ctor j i) = VLevel.params d.uvars :=
  BlockNames.return_levels _ _

theorem recursor (d : InductDecl) (l : VLevel) (j : Nat) :
    vector d l (.recursor j) = pull d l :=
  VLevel.inst_map_id (BlockNames.level_count d l)

variable (src : Scope B Γ) (h : T B Γ head) (l : VLevel)

noncomputable section

def choose (d : InductDecl) (c : Lean.Name) (us : List VLevel) : T B Γ head := by
  classical
  exact match BlockNames.find c (PublishedNames.entries d) with
    | none => src.constantAt c us
    | some role =>
      if us = vector d l role then denote h (src.universeAt (target d l)) role
      else src.constantAt c us

def actual (d : InductDecl) : Scope B Γ :=
  { src with localAt := fun _ => none, constantAt := choose src h l d }

def prepared (d : InductDecl) : Scope B Γ :=
  reindex (actual src h l d) (pull d l)

end

theorem at_name {role : Role} {c : Lean.Name}
    (found : BlockNames.find c (PublishedNames.entries d) = some role) :
    (prepared src h l d).constantAt c (expected d role) = denote h (src.universeAt (target d l)) role := by
  change choose src h l d c (vector d l role) = _
  rw [choose,found]
  simp

theorem different {role : Role} {c : Lean.Name} {us : List VLevel}
    (found : BlockNames.find c (PublishedNames.entries d) = some role)
    (changed : us ≠ vector d l role) :
    (actual src h l d).constantAt c us = src.constantAt c us := by
  change choose src h l d c us = _
  rw [choose,found]
  simp [changed]

theorem visible (d : InductDecl) :
    Related d (PublishedNames.names d) publicView (source d src) (prepared src h l d) := by
  have real : RecursorSubstitution.Transfer d (PublishedNames.names d) publicView.right
      (source d src) (prepared src h l d) := by
    constructor
    · intro i; rfl
    · intro u
      change publicView.read _ = src.universeAt _
      rw [ordinary,BlockNames.reindex]
      rfl
    · intro c us legal
      change publicView.read _ = choose src h l d c _
      rw [ordinary,choose,PublishedNames.reserved _ _ legal]
      change _ = src.constantAt _ _
      rw [BlockNames.external_levels]
      rfl
    · intro c
      change (publicView.read (src.recordAt c).1,publicView.read (src.recordAt c).2) = _
      rw [ordinary,ordinary]
      rfl
    · exact fun a => ordinary (src.literalAt a)
  exact ⟨real.rename (fun _ x => .succ x),real⟩

theorem names (splitAt : PublishedNames.Partition d) (known : (PublishedNames.names d).Nodup) :
    PublicRecursors.Named (prepared src h l d) d h where
  type := by
    intro j inRange bare
    rw [PublicRecursors.levels,BlockNames.family_levels]
    exact at_name src h l (PublishedNames.type_at known splitAt inRange bare)
  ctor := by
    intro j i c atSlot bare
    rw [PublicRecursors.levels,BlockNames.family_levels]
    exact at_name src h l (PublishedNames.constructor_at known splitAt atSlot bare)

theorem signature (valid : d.Scoped) (known : (PublishedNames.names d).Nodup) :
    RecursorOpening.Signature (prepared src h l d) d h (src.universeAt (target d l)) := by
  refine ⟨valid,?_,?_,?_⟩
  · intro i; exact iff_of_false (by nofun) (Nat.not_lt_zero _)
  · change src.universeAt ((RecursorProducts.destination d).inst (pull d l)) = _
    unfold RecursorProducts.destination target pull
    split <;> rfl
  · intro i inRange
    exact at_name src h l (PublishedNames.recursor_at known inRange)

theorem read (d : InductDecl) (e : Spec.Expr) :
    (prepared src h l d).write e = (actual src h l d).write (e.instL (pull d l)) :=
  MotiveReading.specialization _ _ _

theorem specializes (d : InductDecl) (used : d.types ≠ []) (p : Recursors.Policy) (j : Nat) :
    let m := MotiveSpecialization.target p l
    (prepared src h m (MotiveTemplate.template d)).write ((MotiveTemplate.template d).recType j) =
      (actual src h m (MotiveTemplate.template d)).write
        ((p.signature d j).instL (MotiveSpecialization.arguments d p l)) := by
  rw [MotiveSpecialization.signature _ used]
  exact read _ _ _ _ _

end MotiveInstance
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
