module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HistoryPermissions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.JoinedGeneration
public import Mettapedia.Languages.Lean.Spec.PropStructInversion

/-!
# Eliminating the equivalence recursor from an independent union

The other component can have active equations of its own.
A checked total history places all their names in that component.
This is enough to preserve them while replacing the equivalence
recursor by the term built from projections and the constructor.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)

namespace IndependentSignatures

open PropStructInversion (iffTheory iffTheory_hasIffRecElim HasIffRecElim elimIffRec_eq_of_not_mentions)
open Lean4Lean (recName)
open NameCoverage (Active)

variable {a t : Theory}

theorem Join.eliminates_iff (parts : Join iffTheory a t)
    (other : Revision.History .standard a) (valid : t.Valid)
    (types : TypeFormation.Signature t .safe)
    (fixed : ∀ ⦃n c⦄, a.visible.lookup n = some c → c.deltaValue? = none) :
    HasIffRecElim t (keeping a t) := by
  have base : HasIffRecElim iffTheory (IndependentSignatures.headers iffTheory) := iffTheory_hasIffRecElim
  have absent : ∀ n ∈ [recName iffName], ¬ Active a n := by
    rintro n used ⟨_,hit,_⟩
    obtain rfl := List.mem_singleton.mp used
    exact parts.exclusive base.iff_rec hit
  have prior := included parts.right
  have retained := (parts.keeping_right other.valid).left
  refine ⟨prior,valid.revision,valid.revision,rfl,fun _ _ => rfl,valid.hidden,
    IndependentSignatures.closed parts.right valid,?_,?_,?_,retained.keep base.iff_proj,retained.keep base.iff_eta,
    retained.visible.lookup base.iff_ind,retained.visible.lookup base.iff_intro,
    retained.visible.lookup base.iff_rec,?_,?_,?_,?_,parts.left.laws base.has_iff_eqn⟩
  · intro c ci hit
    exact (parts.cover hit).elim (fun h => base.no_delta h) (fun h => fixed h)
  · intro c ci hit
    rcases parts.cover hit with first | second
    · exact base.const_types_no_iffRec first
    exact elimIffRec_eq_of_not_mentions (NameCoverage.type_outside rfl other absent rfl second)
  · intro c ci U ls hit safe wf size
    exact types.constant hit safe wf size
  · intro df law
    rcases parts.equations law with first | second
    · exact .inr ((base.eqns_split _ first).resolve_left (no_laws _ _))
    exact .inl ((includes parts.right).laws second)
  · intro df law
    have old := (laws parts.right other.valid).mp law
    obtain ⟨l,r,ty⟩ := NameCoverage.equation_outside rfl other absent old
    exact ⟨elimIffRec_eq_of_not_mentions l,elimIffRec_eq_of_not_mentions r,elimIffRec_eq_of_not_mentions ty⟩
  · intro df law safe U ls wf size
    exact types.products.equation (prior.laws law) safe wf size
  · intro df U ls law safe wf size
    exact types.rule (prior.laws law) safe wf size

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
