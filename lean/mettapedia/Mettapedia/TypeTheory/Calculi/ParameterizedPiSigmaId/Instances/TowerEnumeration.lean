module

public import Mettapedia.Computability.DependentEnumeration
public import Mettapedia.TypeTheory.UniverseLevel.Enumeration
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerRawSyntax

/-! The distinguished ground head and every formal universe expression. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

open Mettapedia.Computability.PrefixEnumeration

def LevelTower.enumeration {L : Type} (levels : Enumeration L) :
    Enumeration (LevelTower.Head L) :=
  (UniverseLevel.enumeration levels).options.image
    (fun h => match h with
      | none => .legacyGround
      | some e => .sort e) (by
        intro h
        cases h with
        | legacyGround => exact ⟨none,rfl⟩
        | sort u => exact ⟨some u,rfl⟩)

def Tower.enumeration : Enumeration Tower.Head :=
  LevelTower.enumeration (.encodable Nat)

#print axioms Tower.enumeration

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
