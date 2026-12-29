module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldReprinting
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchRendering
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchLabelling

/-!
# One spelling and one published theory for all proposed field levels

An explicit simultaneous correction recovers the canonical request.
Its effect on the public data records, recursors, rules and syntax is
proved separately. Thus all choices of raw field levels are compared
against the same reference declaration.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean
open Spec
open Revision (Theory)
open FieldUniverses (put annotate)
open FamilyRecords (annotateRequest)
open CoreReadback (Book)
open FamilyReading (Printed)

namespace MutualBranches

theorem corrected_children (key : Nat) (levels : Levels) (i k : Nat) (js : List Nat) :
    put (children key levels i (k+1) js) (List.replicate js.length height) =
      children key canonical i (k+1) js := by
  induction js generalizing k with
  | nil => rfl
  | cons j js ih =>
    rw [children,children,List.length_cons,List.replicate_succ,put,ih]
    rfl

theorem corrected_family (g : Graph) (levels : Levels) (i : Nat) :
    FieldUniverses.member calculated (family g levels i) = family g canonical i := by
  have edited : annotate calculated (branch g levels i) = branch g canonical i := by
    rw [annotate,calculated,branch,List.length_cons,child_count,Nat.add_sub_cancel,put,corrected_children]
    rfl
  rw [FieldUniverses.member,family,List.map_cons,List.map_cons,List.map_nil,edited]
  rfl

theorem corrected_group (g : Graph) (levels : Levels) :
    FieldUniverses.group calculated (group g levels) = group g canonical := by
  have same : FieldUniverses.member calculated ∘ family g levels = family g canonical :=
    funext (corrected_family g levels)
  rw [FieldUniverses.group,group,List.map_map,same]
  rfl

theorem corrected (g : Graph) (levels : Levels) :
    annotateRequest calculated (request g levels) = request g canonical := by
  have records := FamilyRecords.data calculated (group g levels) false
  have recursors := FamilyRecords.records calculated (group g levels) (Recursors.declared options) false
  rw [corrected_group] at records recursors
  rw [request,annotateRequest,request,corrected_group,records,recursors,count,count]

theorem same_theory (g : Graph) (levels : Levels) (t : Theory) :
    Revision.addFamily t (request g levels) = Revision.addFamily t (request g canonical) := by
  rw [← corrected g levels,FamilyRecords.published]

theorem same_library (g : Graph) (levels : Levels) (t : Theory) (lib : LeanDeclarations.Revised.Library) :
    lib.publish t (.family (request g levels)) = lib.publish t (.family (request g canonical)) := by
  rw [← corrected g levels,FamilyAdmission.same_library]

variable {N : Type} {S T : Files.Says N} {g : Graph} {levels other : Levels}

theorem retyped (R : ∀ U, Book N U) (written : Printed (request g levels) (R 1) options S) :
    Printed (request g canonical) (R 1) options S := by
  let repaired := annotateRequest calculated (request g levels)
  have read : Printed repaired (R repaired.d.uvars) options S :=
    written.relabel calculated rfl
  unfold repaired at read
  rw [corrected] at read
  exact read

theorem same_line (R : ∀ U, Book N U) (left : Printed (request g levels) (R 1) options S)
    (right : Printed (request g other) (R 1) options T) : S = T :=
  (retyped R left).unique (retyped R right)

end MutualBranches
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
