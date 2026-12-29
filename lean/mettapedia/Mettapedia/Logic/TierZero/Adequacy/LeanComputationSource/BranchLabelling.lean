module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchRows
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicLabelling

/-!
# The branch field levels can be calculated from the constructor

The first field is a label at the parameter universe. Each remaining
field is a function into the next universe. This calculation is
independent of the supplied annotations. A proposal with an out-of-
scope label level fails the original reference check.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean
open Spec
open Revision (Theory)
open Lean4Lean (VLevel)
open FamilyReading (Assigned supplied)
open FieldUniverses (Assignment)
open LeanDeclarations.Revised (Admits)

namespace MutualBranches

def calculated : Assignment := fun c => u :: List.replicate (c.fields.length - 1) height

def canonical : Levels := fun _ k => if k = 0 then u else height

theorem assigned (g : Graph) (levels : Levels) (t : Theory) :
    Assigned t (group g levels) options calculated := by
  refine ⟨header g levels t,uniform g levels,?_⟩
  rintro ⟨i,c⟩ mem
  obtain ⟨inside,rfl | rfl⟩ := row_iff.mp mem
  · exact row (js := []) t levels inside (by nofun)
  · have eq : calculated (branch g levels i) = u :: List.replicate (g.edges i).length height := by
      rw [calculated,branch,List.length_cons,child_count,Nat.add_sub_cancel]
    rw [eq]
    exact row t levels inside (g.bounded i inside)

theorem measured (key i k : Nat) (js : List Nat) :
    (children key canonical i (k+1) js).map Spec.Field.level = List.replicate js.length height := by
  induction js generalizing k with
  | nil => rfl
  | cons j js ih =>
    rw [children,List.map_cons,List.length_cons,List.replicate_succ,ih]
    rfl

theorem repeated (g : Graph) {i : Nat} {c : Constructor} (mem : (i,c) ∈ (group g canonical).ctors) :
    supplied c = calculated c := by
  obtain ⟨_,rfl | rfl⟩ := row_iff.mp mem
  · rfl
  · rw [supplied,calculated,branch,List.map_cons,List.length_cons,child_count,Nat.add_sub_cancel,
      measured g.key i 0]
    rfl

theorem recorded (g : Graph) (t : Theory) : Assigned t (group g canonical) options supplied := by
  have found := assigned g canonical t
  refine ⟨found.telescope,found.levels,?_⟩
  rintro ⟨i,c⟩ mem
  change FamilyReading.Row _ _ _ _ _ _ _ _ _ _ (supplied c)
  rw [repeated g mem]
  exact found.constructors _ mem

theorem invalid {t : Theory} {α : AxiomPolicy} {g : Graph} {levels : Levels} {i : Nat}
    (valid : t.Valid) (inside : i < g.size) (outside : ¬ (levels i 0).WF 1) :
    ¬ Admits α t (.family (request g levels)) := by
  intro yes
  have block := (LeanDeclarations.Revised.family_iff.mp yes).1
  have stage := Revision.HeaderStage.ofCurrent block valid
  have mem : (i,leaf g.key levels i) ∈ (group g levels).ctors := row_iff.mpr ⟨inside,.inl rfl⟩
  have wf := stage.constructor mem
  exact outside wf.1.1.1

theorem unbound_level (g : Graph) (α : AxiomPolicy) :
    ¬ Admits α .empty (.family (request g (fun _ _ => .param 1))) :=
  invalid Theory.init g.positive (by decide)

end MutualBranches
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
