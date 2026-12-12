module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles

/-! # Transport of a typed universe head along semantic equality -/

@[expose] public section

open Mettapedia.TypeTheory.UniverseLevel

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower

variable {L : Type}

/-- Equal heads have typed successors at equal universe levels. The new
universe is also cumulative into the original one. -/
theorem HeadTyping.transport [LevelOrder L] {left right oldType : Head L}
    (typing : HeadTyping left oldType) (same : HeadEq left right) :
    ∃ newType, HeadTyping right newType ∧ HeadEq newType oldType ∧
      Cumulative newType oldType := by
  cases typing with
  | legacyGround =>
      cases right with
      | legacyGround => exact ⟨_, .legacyGround, fun _ => rfl, fun _ => le_rfl⟩
      | sort _ => exact same.elim
  | sort l =>
      cases right with
      | legacyGround => exact same.elim
      | sort r =>
          have congruent : HeadEq (.sort (.succ r)) (.sort (.succ l)) :=
            fun valuation => congrArg LevelOrder.succ (same valuation).symm
          exact ⟨_, .sort r, congruent, fun valuation => le_of_eq (congruent valuation)⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.LevelTower
