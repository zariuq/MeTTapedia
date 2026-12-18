module

public import Mettapedia.Computability.PrefixEnumeration
public import Mettapedia.TypeTheory.UniverseLevel.Syntax

/-!
# Listing universe expressions

Parameters retain their names. Distinct presentations of a maximum
are available separately, independently of any level equality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.UniverseLevel

open Mettapedia.Computability.PrefixEnumeration

variable {L : Type} (levels : Enumeration L)

def expressions (height : Nat) : Reader (LevelExpr L) :=
  match height with
  | 0 => empty
  | n+1 => branch [
      value LevelExpr.const ⋆ levels.read n,
      value LevelExpr.param ⋆ number,
      value LevelExpr.succ ⋆ expressions n,
      value LevelExpr.max ⋆ expressions n ⋆ expressions n]

def enumeration : Enumeration (LevelExpr L) where
  read := expressions levels
  complete x := by
    have split (n) : expressions levels (n+1) = branch [
        value LevelExpr.const ⋆ levels.read n,
        value LevelExpr.param ⋆ number,
        value LevelExpr.succ ⋆ expressions levels n,
        value LevelExpr.max ⋆ expressions levels n ⋆ expressions levels n] := rfl
    induction x with
    | const l => exact offers.select split 0 ((offers.single _).app (levels.complete l))
    | param i => exact offers.select split 1 ((offers.single _).app (offers.numbered i))
    | succ _ h => exact offers.select split 2 ((offers.single _).app h)
    | max _ _ h g => exact offers.select split 3 (((offers.single _).app h).app g)

#print axioms enumeration

end Mettapedia.TypeTheory.UniverseLevel
