module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadDeclarationTransport

/-!
# Conservativity of an opaque declaration under a head action

The target signature registers the translated public type without
a body. In the reverse direction, use the actual source constant
and convert its type by the earlier retraction. The source keeps
its declaration kind, checked proof or opaque body and policy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)

namespace HeadAction

open LeanDeclarations.Revised (Admits constant_iff)
open ProjectionUniverses (Stable)
open TypeGeneration (Generation)
open NameCoverage (Active)

variable {t u : Theory} {φ : Expr → Expr} {p : AxiomPolicy} {ci : ConstInfo}

theorem Reduction.opaque_entry (h : Reduction t u φ)
    (valid : t.Valid) (other : u.Valid) (ok : Generation t .safe) (stable : Stable t)
    (step : Admits p t (.constant ci)) (legal : constAllowed .safe ci.hideProof)
    (fixed : ci.hideProof.deltaValue? = none) :
    Reduction (t.append [ci]) (declare u ci.name ci.hideProof.uvars (φ ci.hideProof.type)) φ := by
  obtain ⟨free,_,single⟩ := constant_iff.mp step
  obtain ⟨vacant,name⟩ := h.fresh free
  obtain ⟨_,type⟩ := TypeFormation.ordinary single legal
  have op := h.forward.action
  have closed := op.closed (valid.stored type).1
  have new := declaration_valid other vacant ci.hideProof.uvars closed
  obtain ⟨more,next⟩ := step.step.preserves valid
  have plain : ¬ RecordSymbol ci.hideProof := by
    intro kind
    cases single <;> cases kind
  refine ⟨h.forward.extend h.fresh valid other free (valid.stored type).1 plain fixed,
    ⟨⟨new.revision,next.revision,?_,fun _ p => h.backward.projections p,fun _ p => h.backward.eta p,
      fun _ _ => rfl⟩,.identity,next.hidden,?_,?_,?_⟩,?_,Reserves.extend h.fresh ci⟩
  · intro n item hit kind
    have prior := (h.backward.record (declaration_record other hit kind) kind).1
    exact ⟨more.visible.lookup prior,rfl,fun _ => rfl⟩
  · intro U n item ls ms hit safe dom wf wf' size eq
    rcases PrintedNames.original other hit with ⟨rfl,rfl⟩ | prior
    · have formed := stable.specialize valid.revision wf type
      have cast := h.reduces.term op ok (P := Active t) .initial formed
      rw [op.levels] at cast
      exact .defeqDF (cast.weakenTheory more)
        (.constDF (posted valid ci) legal (known_type single) wf wf' size eq)
    exact (h.backward.constant prior safe dom wf wf' size eq).weakenTheory more
  · intro U n item v ls hit safe body dom val wf size
    rcases PrintedNames.original other hit with ⟨_,rfl⟩ | prior
    · cases body
    exact (h.backward.delta prior safe body dom val wf size).weakenTheory more
  · intro U df ls law safe left right ty wf size
    exact (h.backward.equation (previous other law) safe left right ty wf size).weakenTheory more
  · intro U n item ls hit safe dom wf size
    rcases PrintedNames.original valid hit with ⟨rfl,rfl⟩ | prior
    · rw [name]
      exact .constDF hit safe dom wf wf size (ReferenceConversion.reflexive _)
    exact (h.reduces prior safe dom wf size).weakenTheory more

theorem Reduction.opaque_type (h : Reduction t u φ)
    (valid : t.Valid) (stable : Stable t) (step : Admits p t (.constant ci))
    (legal : constAllowed .safe ci.hideProof) :
    Declaration u ci.name ci.hideProof.uvars (φ ci.hideProof.type) :=
  (Declaration.ordinary valid stable step legal).map h.forward h.fresh

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
