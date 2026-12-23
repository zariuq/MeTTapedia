module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveCoverage
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveTransport

/-!
# Reusing a checked ordered interpretation

Only the primitive offer lists on the receiving side may change.
The receiving batch follows the selected records through a proposed
reindexing. All other inputs, including the external relation
environment, remain fixed. The new comparison reduces exactly to
equality of the proof objects at those indices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.OSLF.MeTTaIL
open AuthoredStages.Derived.Ordered
open Mettapedia.TypeTheory.JudgmentDerivation (interpret Signature Algebra Derivation)

variable (s : Steps) (a b : s.mode.Offers) (p : Addresses)

theorem visits_again :
    (s.supplied b).visits = (s.supplied a).visits := by
  unfold Family.visits
  congr 1
  funext q r xs
  cases r <;> rfl

private theorem observation {S : Signature} {A B : Algebra S} (same : A = B)
    {q : S.Judgment} (d : Derivation S q) : HEq (interpret A d) (interpret B d) := by
  cases same
  rfl

theorem inspect_again {r : Receipt}
    (seen : ((s.supplied a).check r).isSome)
    (present : ∀ x ∈ sites [] r, Supported (s.supplied b) x) :
    Related .identity (s.supplied a) (s.supplied b) r := by
  obtain ⟨out,h⟩ := Option.isSome_iff_exists.mp seen
  obtain ⟨j,d,concl,done,eq⟩ := ((s.supplied a).check_iff ..).mp h
  let view : Reading := ⟨out,interpret (s.supplied a).visits d⟩
  refine ⟨view,((s.supplied a).inspect_iff ..).mpr ⟨j,d,concl,done,eq,rfl⟩,?_⟩
  rw [Change.send_id,Change.reading_id]
  exact ((s.supplied b).inspect_iff ..).mpr
    ⟨j,d,concl,replay_again s a b [] r done present,eq,eq_of_heq (observation (visits_again s a b) d)⟩

theorem relink {r : Record s.mode}
    (old : ((offered s a).issue r).isSome) :
    Linked (offered s a) (offered s b) (relocate p) r ↔ retained b p r := by
  obtain ⟨out,yes⟩ := Option.isSome_iff_exists.mp old
  obtain ⟨valid,checked⟩ := ((offered s a).issue_iff ..).mp yes
  have move := audit_iff s a b p (r := r) valid
  refine ⟨fun h => move.mp h.2.2,fun survives => ?_⟩
  have ok := move.mpr survives
  have present := Catalog.dependencies ok
  rw [raw] at present
  exact ⟨inspect_again s a b (Option.isSome_of_eq_some checked) present,valid,ok⟩

variable {v : Native.View} {c : Call} {ps : List (Record s.mode)}

theorem rows_unchanged
    (same : Carries (offered s a) (offered s b) (relocate p) ps) :
    (offered s b).provider (ps.map (relocate p).send) = (offered s a).provider ps := by
  obtain ⟨source,receiver⟩ := same.active
  have old : Inference.Carries .identity (s.supplied a) (s.supplied b)
      (ps.map Record.receipt) := same.erase
  have keys : (ps.map (relocate p).send).map Record.receipt = ps.map Record.receipt := by
    rw [List.map_map]
    exact List.map_congr_left fun r _ => raw p r
  rw [Catalog.erase_provider _ receiver,Catalog.erase_provider _ source,keys]
  change (s.supplied b).provider _ = (s.supplied a).provider _
  simp only [Family.provider,Family.table,old.preserves]

theorem resume (active : (offered s a).Active ps)
    (fired : ReferenceStep.checkStep ((offered s a).provider ps) s.language
      c.start c.proof = some c.finish) :
    Acts v (offered s a) (offered s b) (relocate p) ps c ↔ ps.all (retained b p) := by
  rw [List.all_eq_true]
  constructor
  · intro h r mem
    exact (relink s a b p (active r mem)).mp (h.1 r mem)
  · intro all
    have same : Carries (offered s a) (offered s b) (relocate p) ps :=
      fun r mem => (relink s a b p (active r mem)).mpr (all r mem)
    refine ⟨same,?_⟩
    rw [rows_unchanged s a b p same]
    exact Native.Linked.identity ((ReferenceStep.checkStep_eq_some_iff _ _ _).mp fired)

variable {A : Catalog} {f : Image A.mode s.mode} {xs : List (Record A.mode)}

theorem through (checked : Acts v A (offered s a) f xs c) :
    transport v A (offered s b) (f.comp (relocate p)) xs c =
      (xs.map f.send).all (retained b p) := by
  apply Bool.eq_iff_iff.mpr
  rw [transport_iff,checked.factor]
  exact resume s a b p checked.1.active.2
    ((ReferenceStep.checkStep_eq_some_iff _ _ _).mpr checked.2.sound.2)

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
