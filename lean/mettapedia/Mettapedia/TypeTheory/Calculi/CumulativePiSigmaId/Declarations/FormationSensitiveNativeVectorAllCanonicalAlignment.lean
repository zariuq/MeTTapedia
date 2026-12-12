module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Declarations.FormationSensitiveNativeVectorAllCanonicalProduction
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveAlignmentReplay

import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles

import all Init.Prelude

import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveAlignmentReplay

/-!
# Native Vector All normalization and alignment gates

The target below is checked against the original bounded normalization hint.
Its alignment guard retains actual target formation and replay, universe and
cumulative policies, and the conversion checker. This component does not yet
establish acceptance of the complete All evidence program.
-/

@[expose] public section

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
set_option autoImplicit false
namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAll.CanonicalChecking.Alignment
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

def functionView : Tower.Tm 0 :=
  (.pi (.id (.const `CumulativeTower.Nat) (.const `CumulativeTower.Nat.zero) (.const `CumulativeTower.Nat.zero)) (.pi (.pi (.const `CumulativeTower.Nat) (.pi (.const `CumulativeTower.Nat) (.pi (.app (.app (.const `CumulativeTower.Vec) (.const `CumulativeTower.Nat)) (.var 1)) (.pi (.app (.app (.app (.app (.app (.app (.const `CumulativeTower.Vec.eliminate) (.const `CumulativeTower.Nat)) (.lam (.lam (.head (.sort (.param 0)))))) (.id (.const `CumulativeTower.Nat) (.const `CumulativeTower.Nat.zero) (.const `CumulativeTower.Nat.zero))) (.lam (.lam (.lam (.lam (.sigma (.id (.const `CumulativeTower.Nat) (.var 2) (.var 2)) (.var 1))))))) (.var 2)) (.var 0)) (.sigma (.id (.const `CumulativeTower.Nat) (.var 2) (.var 2)) (.app (.app (.app (.app (.app (.app (.const `CumulativeTower.Vec.eliminate) (.const `CumulativeTower.Nat)) (.lam (.lam (.head (.sort (.param 0)))))) (.id (.const `CumulativeTower.Nat) (.const `CumulativeTower.Nat.zero) (.const `CumulativeTower.Nat.zero))) (.lam (.lam (.lam (.lam (.sigma (.id (.const `CumulativeTower.Nat) (.var 2) (.var 2)) (.var 1))))))) (.var 4)) (.var 2))))))) (.pi (.const `CumulativeTower.Nat) (.pi (.app (.app (.const `CumulativeTower.Vec) (.const `CumulativeTower.Nat)) (.var 0)) (.app (.app (.app (.app (.app (.app (.const `CumulativeTower.Vec.eliminate) (.const `CumulativeTower.Nat)) (.lam (.lam (.head (.sort (.param 0)))))) (.id (.const `CumulativeTower.Nat) (.const `CumulativeTower.Nat.zero) (.const `CumulativeTower.Nat.zero))) (.lam (.lam (.lam (.lam (.sigma (.id (.const `CumulativeTower.Nat) (.var 2) (.var 2)) (.var 1))))))) (.var 1)) (.var 0))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem canonical_alignmentGuard :
    FormationSensitiveElaboration.alignReplayGuard NativeVectorAll.rules NativeVectorAll.decoder
      NativeVectorAll.choices 123 .nil (prefixType 2) functionView = true := by
  unfold FormationSensitiveElaboration.alignReplayGuard
  dsimp only
  erw [conversion_observation]
  rw [filteredChoices_exact]
  decide +kernel


set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem canonical_viewed : NativeVectorAll.choices.normalize 123 (prefixType 2) = functionView := by
  rw [filteredChoices_exact]
  decide +kernel
#print axioms canonical_alignmentGuard
#print axioms canonical_viewed
end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeVectorAll.CanonicalChecking.Alignment
