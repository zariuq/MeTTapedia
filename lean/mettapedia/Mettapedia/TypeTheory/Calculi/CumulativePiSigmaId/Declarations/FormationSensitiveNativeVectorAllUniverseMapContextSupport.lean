module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeVectorAllUniverseMaps
import all Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeVectorAllUniverseMaps
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveContextReplay
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveContextReplay
public import Mettapedia.Tools.KernelReflexivity
import all Mettapedia.Tools.KernelReflexivity
/-! # Exact context dependence of the two native Vector universe maps

Both supplied certificates read every slot in the four-entry telescope.
Consequently their original full replay accepts exactly the reference
telescope, although they establish different types for different programs.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAll.Universes.CumulativeElimination.EvidenceMaps
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.UniverseLevel
open Presentation Declaration RussellTarski
open NativeNaturalVectorFamilies

local instance : DecidableRel rules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred rules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (rules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel rules.cumulative :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.cumulative h u))
local instance : DecidableRel rules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

open StructuralTypingReplay
open PremiseSide (left right)

/-- The last two variable witnesses first visit the same application and
conversion premises. These paths supply evidence to the path checker. -/
private def sharedPrefix : List PremiseSide := [left, left, left, left, left, right, right, left, right, right, right]
private def slotPath : Fin 4 → List PremiseSide
  | 0 => [left, right]
  | 1 => [left, left, left, right]
  | 2 => sharedPrefix ++ [right, right, right, right, right, right, left, right, left, left, left]
  | 3 => sharedPrefix ++ [left]

private theorem forward_paths (i : Fin 4) :
    observeContext rules (FormationSensitiveElaboration.replayConversion rules decoder) pathAlgebra
      forward forwardType Certificate.forwardSubmission.term i (slotPath i) = true := by
  fin_cases i <;> kernel_reflexivity

theorem forward_reads_slot (i : Fin 4) :
    i ∈ Certificate.forwardSubmission.requiredSlots rules decoder forward forwardType :=
  mem_requiredSlots_of_path rules (FormationSensitiveElaboration.replayConversion rules decoder)
    _ _ _ i (slotPath i) (forward_paths i)

theorem forward_replay_in_context (target : Tower.Ctx 4) :
    FormationSensitiveElaboration.replay rules decoder target forward forwardType Certificate.forwardSubmission =
      decide (target = Universes.context) :=
  FormationSensitiveElaboration.replay_eq_reference_of_all_slots rules decoder _ _ _
    forward_replayed forward_reads_slot target

private theorem backward_paths (i : Fin 4) :
    observeContext rules (FormationSensitiveElaboration.replayConversion rules decoder) pathAlgebra
      backward backwardType Certificate.backwardSubmission.term i (slotPath i) = true := by
  fin_cases i <;> kernel_reflexivity

theorem backward_reads_slot (i : Fin 4) :
    i ∈ Certificate.backwardSubmission.requiredSlots rules decoder backward backwardType :=
  mem_requiredSlots_of_path rules (FormationSensitiveElaboration.replayConversion rules decoder)
    _ _ _ i (slotPath i) (backward_paths i)

theorem backward_replay_in_context (target : Tower.Ctx 4) :
    FormationSensitiveElaboration.replay rules decoder target backward backwardType Certificate.backwardSubmission =
      decide (target = Universes.context) :=
  FormationSensitiveElaboration.replay_eq_reference_of_all_slots rules decoder _ _ _
    backward_replayed backward_reads_slot target

/-- Choosing the static result comparison at the outer application visits no variable. -/
example : observeContext rules (FormationSensitiveElaboration.replayConversion rules decoder) pathAlgebra
    forward forwardType Certificate.forwardSubmission.term 0 [right] = false := by kernel_reflexivity

theorem map_replays_agree_on_context (target : Tower.Ctx 4) :
    FormationSensitiveElaboration.replay rules decoder target forward forwardType Certificate.forwardSubmission =
      FormationSensitiveElaboration.replay rules decoder target backward backwardType Certificate.backwardSubmission :=
  (forward_replay_in_context target).trans (backward_replay_in_context target).symm

#print axioms forward_reads_slot
#print axioms backward_reads_slot
#print axioms map_replays_agree_on_context
end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAll.Universes.CumulativeElimination.EvidenceMaps
