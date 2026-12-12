module

public import Lean.Util.CollectAxioms
public import Mettapedia.Coalgebra.StreamFinality
public import Mettapedia.Coalgebra.StreamGSLT
public import Mettapedia.Coalgebra.FiniteViewObserver
public import Mettapedia.Coalgebra.CoherentPrefixTower
public import Mettapedia.Coalgebra.GrowingPrefixTower
public import Mettapedia.Coalgebra.CoherentFiniteViewSystem
public import Mettapedia.Coalgebra.ComputationalTrinity
public import Mettapedia.Coalgebra.FiniteViewComputationalTrinity
public import Mettapedia.Coalgebra.GuardedFinality
public import Mettapedia.Coalgebra.GuardedFiniteViewSystem
public import Mettapedia.Coalgebra.InitialFinal.WellFounded
public import Mettapedia.Coalgebra.InitialFinal.Recursive
public import Mettapedia.Coalgebra.InitialFinal.QPFMeet
public import Mettapedia.Coalgebra.InitialFinal.Instances
public import Mettapedia.Coalgebra.InitialFinal.Controls

/-!
# Coalgebra

Universal properties, behavioral semantics, and operational GSLT bridges for
coalgebraic structures.
-/

-- Check the imported finite-observation core, including private proof dependencies.

@[expose] public section

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for index in [:env.header.moduleNames.size] do
    unless env.header.moduleNames[index]!.getPrefix == `Mettapedia.Coalgebra do continue
    let data := env.header.moduleData[index]!
    for name in (data.constNames ++ data.extraConstNames).toList.eraseDups do
      if (env.checked.get.find? name).isNone then continue
      for dependency in (← collectAxioms name) do
        unless allowed.contains dependency do
          throwError "Nonstandard axiom dependency in {name}: {dependency}"
      count := count + 1
  logInfo m!"Coalgebra finite-observation core: {count} declarations audited"
