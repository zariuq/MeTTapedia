import Mettapedia.Logic.TierZero.Adequacy.LeanPres
import Mettapedia.Logic.TierZero.LogicalFramework.Render

/-! Calibration fixture. Install the independently specified receiving theory. -/

open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.LeanCore
open Lean4Lean

def main : IO Unit := do
  for (head, arity) in leanJudgments do
    IO.println s!"!(t0:send-admission (admit-judgment {head} {arity}))"
  let noLevels := VLevel.zero
  let assumptions := [
    ("lean:const.Nat", constRule `Nat ⟨0, .sort (.succ .zero)⟩),
    ("lean:const.Nat.zero", constRule `Nat.zero ⟨0, .const `Nat []⟩),
    ("lean:level.zero", levelRule noLevels noLevels),
    ("lean:level.one", levelRule (.succ noLevels) (.succ noLevels))]
  for (name, rule) in leanRules ++ assumptions do
    IO.println s!"!(t0:send-admission {rule.render name})"
