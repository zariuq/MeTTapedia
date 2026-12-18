module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionMaintenance
public import Mettapedia.GSLT.Core.PersistentActivation

/-!
# Refutational completeness with destructive simplification

Age protection applies to visits, not to the storage lifetime of a
particular conclusion. A ground instance which is irredundant even
against the entire history forces its parent to stay active. When
these parents first met the prover generated a covering inference.
This suffices without assuming simultaneous storage of every batch.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Maintenance

open Mettapedia.Logic.LP
open Mettapedia.GSLT.Core.GivenClauseLoop Generation
open Mettapedia.GSLT.Core.GivenClauseLoop.Maintenance

variable {sig : LPSignature} [LinearOrder (GroundTerm sig)] [GroundSimplification sig]
  [WellFoundedLT (GroundTerm sig)] [DecidableEq sig.vars] [DecidableEq sig.constants]
  [DecidableEq sig.functionSymbols] (ord : GroundedOrder sig)
  [DecidableRel ord.gt] [DecidableRel ord.litGt] (r : Agenda.Renamings sig)
  {history : ℕ → Board (NClause sig)} {actions : ℕ → Option (Entry (NClause sig))}

local notation "pool" => archive history
local notation "groundPool" => groundInstances pool
local notation "turn" => Move (Agenda.rules ord.toStableOrder r)
  (NSimplification ord.toStableOrder)

theorem essential (path : ∀ i, turn (history i) (actions i) (history (i+1))) (duty : VisitsOld history actions)
    {G : Clause (GroundTerm sig)} (hg : G ∈ irredundant groundPool) :
    ∃ C ∈ pool, ∃ θ, NClause.ground θ C = G ∧ stable history C := by
  obtain ⟨⟨C,m,g,rfl⟩,irr⟩ := hg
  refine ⟨C,m,g,rfl,persistent (decreases ord g) path duty m ?_⟩
  intro ps rs law present
  exact irr (NSimplification.redundant ord law present g)

theorem saturated (path : ∀ i, turn (history i) (actions i) (history (i+1))) (empty : (history 0).active = [])
    (duty : VisitsOld history actions) : Saturated (irredundant groundPool) := by
  intro side main conclusion step sides inMain
  obtain ⟨C,inC,θ,rfl,hc⟩ := essential ord r path duty inMain
  apply redundantInference_diff
  cases side with
  | none => exact Agenda.unary_covers ord (unary_covered path empty hc) θ step
  | some other =>
    obtain ⟨D,inD,ν,rfl,hd⟩ := essential ord r path duty (sides other rfl)
    exact Agenda.binary_covers r ord inD inC (binary_covered path empty hd hc) ν θ step

/-- No empty clause entails a single common model, including clauses
removed at earlier stages. The archive is a mathematical union, not
an extra data structure kept by the prover. -/
theorem model_of_no_empty (path : ∀ i, turn (history i) (actions i) (history (i+1)))
    (empty : (history 0).active = []) (duty : VisitsOld history actions)
    (never : [] ∉ pool) :
    ∃ I : Congruence sig, ∀ C ∈ pool, ∀ θ : Grounding sig, Models I.rel (NClause.ground θ C) := by
  have zero : (0 : Clause (GroundTerm sig)) ∉ irredundant groundPool := by
    rintro ⟨⟨C,m,θ,h⟩,_⟩
    exact never ((NClause.ground_eq_zero_iff θ C).mp h ▸ m)
  obtain ⟨I,holds⟩ := Superposition.satisfiable (saturated ord r path empty duty) zero
  refine ⟨I,?_⟩
  intro C m θ
  by_cases red : Redundant groundPool (NClause.ground θ C)
  · exact redundant_diff red I (fun D h => holds D h.1)
  exact holds _ ⟨ground_mem_groundInstances m θ,red⟩

theorem complete (path : ∀ i, turn (history i) (actions i) (history (i+1)))
    (empty : (history 0).active = []) (duty : VisitsOld history actions)
    (inconsistent : ¬ ∃ I : Congruence sig, ∀ C ∈ (history 0).total,
      ∀ θ : Grounding sig, Models I.rel (NClause.ground θ C)) :
    ∃ i, [] ∈ (history i).total := by
  by_contra never
  obtain ⟨I,h⟩ := model_of_no_empty ord r path empty duty never
  exact inconsistent ⟨I,fun c m => h c ⟨0,m⟩⟩

omit [WellFoundedLT (GroundTerm sig)] in
theorem sound (path : ∀ i, turn (history i) (actions i) (history (i+1)))
    (witness : Grounding sig) (found : ∃ i, [] ∈ (history i).total) :
    ¬ ∃ I : Congruence sig, ∀ C ∈ (history 0).total,
      ∀ θ : Grounding sig, Models I.rel (NClause.ground θ C) := by
  rintro ⟨I,initial⟩
  obtain ⟨i,m⟩ := found
  exact not_models_zero _ ((derivation ord r path).models I initial i [] m witness)

theorem refutation_iff (path : ∀ i, turn (history i) (actions i) (history (i+1)))
    (witness : Grounding sig) (empty : (history 0).active = []) (duty : VisitsOld history actions) :
    (∃ i, [] ∈ (history i).total) ↔ ¬ ∃ I : Congruence sig, ∀ C ∈ (history 0).total,
      ∀ θ : Grounding sig, Models I.rel (NClause.ground θ C) :=
  ⟨sound ord r path witness, complete ord r path empty duty⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.Maintenance
