module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadReductionComposition
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HistoryNames
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OccurrenceDeclarations

/-!
# An ordinary entry changes no other source of computation

Visibility of the new entry is computed through the revision's
proof-hiding operation. Its addition cannot enable a previously
disabled computation, since the stored registrations were already
enabled. No inductive header or constructor can come from this entry.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)

namespace HeadAction

variable {t : Theory} {p : AxiomPolicy} {ci item : ConstInfo} {c n : Name} {df : Equation}

theorem posted (valid : t.Valid) (ci : ConstInfo) :
    (t.append [ci]).visible.lookup ci.name = some ci.hideProof := by
  rw [Theory.visible,show (t.append [ci]).revision = .v438 from valid.revision]
  exact Env.lookup_hideProofs (Env.lookup_extend_self t.env ci)

theorem used (valid : t.Valid) (free : t.env.lookup c = none)
    (seen : t.visible.lookup n = some ci) : n ≠ c := by
  intro eq
  subst n
  rw [Theory.visible,valid.revision] at seen
  change (t.env.lookup c).map ConstInfo.hideProof = some ci at seen
  rw [free] at seen
  cases seen

theorem absent (later : (t.append [ci]).env.lookup n = none) :
    t.env.lookup n = none ∧ n ≠ ci.name := by
  change (t.env.extend ci).lookup n = none at later
  have ne : n ≠ ci.name := by
    intro eq
    subst n
    rw [Env.lookup_extend_self] at later
    cases later
  exact ⟨(Env.lookup_extend_ne _ _ ne).symm.trans later,ne⟩

theorem previous (valid : t.Valid) (law : (t.append [ci]).equations df) : t.equations df := by
  obtain ⟨_,stored,_⟩ := law
  exact ⟨_,stored,valid.active stored⟩

theorem record_before (valid : t.Valid) (single : Revision.Single p t ci)
    (hit : (t.append [ci]).visible.lookup n = some item) (kind : RecordSymbol item) :
    t.visible.lookup n = some item := by
  rcases PrintedNames.original valid hit with ⟨_,rfl⟩ | prior
  · cases single <;> cases kind
  exact prior

theorem safe_record (history : Revision.History p t) (pinned : p.allowUnsafe = false)
    (hit : t.visible.lookup n = some ci) (kind : RecordSymbol ci) : constAllowed .safe ci :=
  TypeFormation.protected_lookup pinned history hit (by cases kind <;> trivial)

theorem known_type (step : Revision.Single p t ci) : ci.hideProof.type.LevelWF ci.hideProof.uvars := by
  cases step with
  | assumption _ _ dom _ | definition _ _ dom _ _ _ | opaqueValue _ dom _ _ _ | proof dom _ _ _ _ =>
    exact dom

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
