module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchRows
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicRendering

/-!
# Every finite branching presentation has a unique spelling

Only the local telescope is needed. The vertices are bound family
references, so no external address is needed for a child or for
its result. The root vocabulary can be that of any earlier library.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean
open Spec
open FamilyReading (Outside Inputs Printed)
open ScopedConstructors (Width)
open CoreReadback (Book)
open _root_.Lean (Name)

namespace MutualBranches

variable {N : Type}

theorem outside (P : Name → Prop) (key : Nat) (levels : Levels) (i k : Nat) (js : List Nat) :
    ∀ f ∈ children key levels i k js, Outside 1 P f := by
  induction js generalizing k with
  | nil => exact fun _ h => nomatch h
  | cons j js ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih _⟩
    constructor <;> intro x m <;> obtain rfl := List.mem_singleton.mp m <;> exact ⟨trivial,trivial⟩

theorem inputs (g : Graph) (levels : Levels) (P : Name → Prop) :
    Inputs 1 P (group g levels) := by
  constructor
  · rintro ⟨i,c⟩ mem
    obtain ⟨_,rfl | rfl⟩ := row_iff.mp mem
    · exact List.forall_mem_singleton.mpr ⟨trivial,trivial⟩
    · exact List.forall_mem_cons.mpr ⟨⟨trivial,trivial⟩,outside P g.key levels i 1 _⟩
  · rintro ⟨i,c⟩ mem
    obtain ⟨_,rfl | rfl⟩ := row_iff.mp mem <;>
      exact List.forall_mem_singleton.mpr ⟨trivial,trivial⟩

theorem unique (R : Book N 1) (empty : Width R.root 0) (g : Graph) (levels : Levels) :
    ∃! S, Printed (request g levels) R options S := by
  have existsLine : ∃ S, Printed (request g levels) R options S := by
    refine (FamilyReading.printable empty (format g levels) (public_only g levels)
      ?_ ?_ (inputs g levels R.names) ?_).mpr (scope g levels)
    · exact List.forall_mem_singleton.mpr ⟨param0_wf,trivial⟩
    · intro ty mem
      obtain ⟨_,_,rfl⟩ := member mem
      exact ⟨⟨trivial,param0_wf⟩,trivial,trivial⟩
    · change (group g levels).resultLevel.WF 1
      rw [result_level]; exact param0_wf
  obtain ⟨S,printed⟩ := existsLine
  exact ⟨S,printed,fun _ other => other.unique printed⟩

end MutualBranches
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
