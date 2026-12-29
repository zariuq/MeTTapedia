module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeFormation
public import Mettapedia.Languages.Lean.Spec.ConstructorStage

/-!
# Types of the public records of a family

Before enabling any new equation, the public type formers,
constructors and recursors have types in a universe. The first
two cases use the header stage, the last case the stage containing
the constructors. No auxiliary type or constructor is published.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives Grows Family signature HeaderStage)
open Revision.Layout (Request data)
open RevisionProducts (Formed)
open Block

namespace TypeFormation

variable {t : Theory} {r : Request} {p : AxiomPolicy} {ci : ConstInfo}

theorem header_type (stage : HeaderStage t r) (member : ci ∈ data r.d r.isUnsafe) :
    Formed t r.safety ci.uvars [] ci.type := by
  rcases List.mem_append.mp member with ty | ctor
  · obtain ⟨obj,atRow,rfl⟩ := List.mem_map.mp ty
    obtain ⟨_,wf⟩ := stage.formed
    have formed := (wf.2.2.2.1 obj (List.mem_of_mem_take atRow)).2.2.2
    rw [InductDecl.container_of_take atRow] at formed
    obtain ⟨l,proof⟩ := formed
    change Derives t _ _ [] _ _ _ at proof
    exact ⟨l,proof.trans proof.symm⟩
  · obtain ⟨⟨j,c⟩,atRow,rfl⟩ := List.mem_map.mp ctor
    obtain ⟨hit,early⟩ := List.mem_filter.mp atRow
    have ordinary := InductDecl.containerOf_of_lt_norig (decl := r.d) (d := j) (of_decide_eq_true early)
    have formed := (stage.constructor hit).2.2.2
    rw [ordinary] at formed
    exact formed.2

theorem public_type (ok : t.Valid) (block : Family p t r) (member : ci ∈ r.records) :
    Formed (signature t r) r.safety ci.uvars [] ci.type := by
  have more {cs : List ConstInfo} (below : cs.Sublist r.records) :
      Grows (t.append cs) (signature t r) :=
    ⟨rfl,rfl,(ConstructorStage.subtheory below block.fresh block.distinct).names,
      (block.grows ok).features,fun _ _ h => h⟩
  rcases List.mem_append.mp member with base | recursor
  · rw [block.shape.1] at base
    exact grow (header_type (.ofCurrent block ok) base) (more (HeaderStage.subset block.shape))
  · exact grow (block.recursors _ recursor).2 (more (List.sublist_append_left _ _))

theorem public_flags (shape : Request.Matches .v438 r) (member : ci ∈ r.records) :
    ci.hideProof = ci ∧ ci.isUnsafe = r.isUnsafe ∧ ci.isPartial = false ∧ ci.deltaValue? = none := by
  rcases List.mem_append.mp member with base | recursor
  · rw [shape.1] at base
    rcases List.mem_append.mp base with ty | ctor
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ty
      exact ⟨rfl,rfl,rfl,rfl⟩
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ctor
      exact ⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨_,_,_,_,eq⟩ := shape.2
    rw [eq] at recursor
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp recursor
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem safe_record (ok : t.Valid) (block : Family p t r) (member : ci ∈ r.records)
    (allowed : constAllowed .safe ci.hideProof) :
    Formed (signature t r) .safe ci.hideProof.uvars [] ci.hideProof.type := by
  obtain ⟨same,risk,_⟩ := public_flags block.shape member
  rw [same] at allowed ⊢
  have safe : r.safety = .safe := by
    rw [Request.safety,← risk]
    split
    · next yes => cases allowed.1 yes
    · rfl
  rw [← safe]
  exact public_type ok block member

end TypeFormation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
