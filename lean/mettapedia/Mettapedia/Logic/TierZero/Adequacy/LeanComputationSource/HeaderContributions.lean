module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HistoryRanks
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SignatureHeaders

/-!
# Ranking new signatures before activating their equations

Deleting registrations preserves validity. A family that could
already be checked at the empty library can therefore be published
in an earlier header signature. A quotient installation only needs
the earlier equality records. An ordinary publication uses its
type formation in the earlier signature.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Layout (Request)
open LeanDeclarations.Revised (Admits)

namespace IndependentSignatures

open LeanDeclarations.Revised (family_iff quotient_iff)
open ProjectionUniverses (Stable)
open TypeFormation (Protected)

variable {t : Theory} {r : Request} {p : AxiomPolicy} {ci : ConstInfo}

theorem header_subset (t : Theory) : Grows (headers t) t where
  revision := rfl
  projection := rfl
  names := Env.LE.refl _
  features _ _ h := h
  equations := by nofun

theorem headers_valid (ok : t.Valid) : (headers t).Valid where
  revision := ok.revision
  index := ok.index
  closed := ⟨ok.closed.type_closed,ok.closed.value_closed,fun h => (no_laws t _ h).elim⟩
  bodies := ok.bodies
  laws _ h := (no_laws t _ h).elim
  active := by nofun

variable (beforeRank : Ranked (headers t)) (valid : t.Valid)
include beforeRank valid

theorem Ranked.header_family (pinned : p.allowUnsafe = false)
    (step : Admits p (headers t) (.family r))
    (stable : Stable (Revision.addFamily t r)) :
    Ranked (headers (Revision.addFamily t r)) := by
  have before := headers_valid valid
  have family := (family_iff.mp step).1
  have safe := Bool.eq_false_iff.mpr (fun bad => Bool.false_ne_true
    (pinned.symm.trans (family.permitted bad)))
  exact beforeRank.family_signature before family safe stable

theorem Ranked.header_quotient (step : Admits p t .quotient)
    (protection : Protected (Revision.addQuotient t)) (stable : Stable (Revision.addQuotient t)) :
    Ranked (headers (Revision.addQuotient t)) :=
  beforeRank.quotient_signature (headers_valid valid) (quotient_iff.mp step).1 protection stable

theorem Ranked.header_constant (step : Admits p t (.constant ci)) (stable : Stable t)
    (typed : RevisionProducts.Formed (headers t) .safe ci.hideProof.uvars [] ci.hideProof.type) :
    Ranked (headers (t.append [ci])) := by
  have more := header_growth (step.step.preserves valid).1
  refine beforeRank.batch (headers_valid valid).revision (cs := [ci]) more stable ?_
  intro c member _
  obtain rfl := List.mem_singleton.mp member
  exact typed

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
