module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SignatureRanks

/-!
# Ranks at the three stages of a mutual publication

Every public type former is typed before the whole block.
All constructors share the next rank. Recursors can refer to
the new constructors and to one another's families. Their own
formation predates every newly issued recursor and equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open ProjectionUniverses (Stable)

namespace IndependentSignatures

open Revision (Family HeaderStage signature addFamily)
open Revision.Layout (Request data)
open Block (typeInfos)

variable {t : Theory} {cs ds es : List ConstInfo} {r : Request} {p : AxiomPolicy}

theorem Ranked.later (before : Ranked (t.append cs)) (edition : t.revision = .v438)
    (more : Grows (t.append cs) (t.append es)) (stable : Stable (t.append cs))
    (shape : es = cs ++ ds)
    (added : ∀ ci ∈ ds, constAllowed .safe ci.hideProof →
      RevisionProducts.Formed (t.append cs) .safe ci.hideProof.uvars [] ci.hideProof.type) :
    Ranked (t.append es) := by
  have joined : t.append es = (t.append cs).append ds := by
    simp only [Theory.append,shape,List.foldl_append]
  rw [joined] at more ⊢
  exact before.batch edition more stable added

theorem Ranked.family_signature (before : Ranked t) (valid : t.Valid)
    (block : Family p t r) (safe : r.isUnsafe = false)
    (stable : Stable (signature t r)) : Ranked (signature t r) := by
  let heads := typeInfos r.d r.isUnsafe
  let constructors := (r.d.ctors.filter (·.1 < r.d.norig)).map fun pair =>
    Block.ctorInfo r.d r.isUnsafe pair.1 pair.2
  have base : r.base = heads ++ constructors := block.shape.1
  have usual : r.safety = .safe := by rw [Request.safety,safe]; rfl
  have records : Grows (t.append r.records) (signature t r) :=
    ⟨rfl,rfl,Env.LE.refl _,(block.grows valid).features,fun _ _ h => h⟩
  have next : Grows (t.append r.base) (t.append r.records) :=
    ConstructorStage.subtheory (List.sublist_append_left _ _) block.fresh block.distinct
  have first : heads.Sublist r.base := by rw [base]; exact List.sublist_append_left _ _
  have mid : Grows (t.append heads) (t.append r.base) :=
    ConstructorStage.subtheory first (fun _ m => block.fresh _ (List.mem_append_left _ m))
      (block.distinct.sublist ((List.sublist_append_left r.base r.recs).map ConstInfo.name))
  have start : Grows t (t.append heads) :=
    Theory.grows_append (fun _ m => block.fresh _ ((HeaderStage.subset block.shape).subset m))
      (block.distinct.sublist ((HeaderStage.subset block.shape).map ConstInfo.name))
  have stableBase := stable.restrict (next.trans records)
  have stableHeads := stableBase.restrict mid
  have firstRank : Ranked (t.append heads) := by
    refine before.batch valid.revision start (stableHeads.restrict start) ?_
    intro ci mem _
    obtain ⟨ty,present,rfl⟩ := List.mem_map.mp mem
    have typed := (Nested.Staged.declared block.formed ty present).2.2.2
    rw [InductDecl.container_of_take present,usual] at typed
    obtain ⟨l,term⟩ := typed
    change Revision.Derives t _ _ [] _ _ _ at term
    exact ⟨l,term.trans term.symm⟩
  have secondRank : Ranked (t.append r.base) := by
    refine firstRank.later valid.revision mid stableHeads base ?_
    intro ci mem _
    have hit : ci ∈ data r.d r.isUnsafe := List.mem_append_right _ mem
    have formed := TypeFormation.header_type (HeaderStage.ofCurrent block valid) hit
    rw [usual] at formed
    rw [ConstructorStage.exposed r.isUnsafe ci hit]
    exact formed
  have thirdRank : Ranked (t.append r.records) := by
    refine secondRank.later valid.revision next stableBase (ds := r.recs) rfl ?_
    intro ci mem _
    have formed := (block.recursors _ mem).2
    rw [usual] at formed
    rw [(TypeFormation.public_flags block.shape (List.mem_append_right _ mem)).1]
    exact formed
  exact thirdRank.transfer valid.revision records rfl

theorem Ranked.family (before : Ranked t) (valid : t.Valid)
    (block : Family p t r) (safe : r.isUnsafe = false)
    (stable : Stable (addFamily t r)) : Ranked (addFamily t r) :=
  (before.family_signature valid block safe stable).transfer valid.revision (Theory.grows_contribute ..) rfl

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
