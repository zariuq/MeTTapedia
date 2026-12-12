module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeVectorAllCanonicalProduction
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveAlignmentReplay

import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles

import all Init.Prelude

import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveAlignmentReplay

/-!
# Final alignment of the original closed two-position Vector All control

The guard retains actual formation and replay of the original result type,
its universe and cumulative policies, and validation of the original complete
conversion recipe. The source is the actual final synthesized type.
-/

@[expose] public section

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
set_option autoImplicit false
namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAll.CanonicalChecking.FinalAlignment
open Presentation RussellTarski
open NativeNaturalVectorFamilies
open ReplayComponents

local instance : DecidableRel NativeVectorAll.rules.headTyping :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headTyping h u))
local instance : DecidablePred NativeVectorAll.rules.isUniverse :=
  fun h => inferInstanceAs (Decidable (Tower.rules.isUniverse h))
local instance : ∀ u v w, Decidable (NativeVectorAll.rules.join u v w) :=
  fun u v w => inferInstanceAs (Decidable (Tower.rules.join u v w))
local instance : DecidableRel NativeVectorAll.rules.cumulative :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.cumulative h u))
local instance : DecidableRel NativeVectorAll.rules.headEq :=
  fun h u => inferInstanceAs (Decidable (Tower.rules.headEq h u))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem final_alignmentGuard :
    FormationSensitiveElaboration.alignReplayGuard NativeVectorAll.rules NativeVectorAll.decoder
      NativeVectorAll.choices 127 .nil (prefixType 6) CanonicalChecking.type = true := by
  unfold FormationSensitiveElaboration.alignReplayGuard
  dsimp only
  erw [conversion_observation]
  rw [filteredChoices_exact]
  decide +kernel

#print axioms final_alignmentGuard
end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAll.CanonicalChecking.FinalAlignment
