module

public import TCalcSpec.Theory
public import Mettapedia.GSLT.Compilation.Hosting.Premises.ClauseCalls

/-!
# The engine's step and the hosting theory

The transform engine's Lean specification (TCalcSpec: its terms, its step and the laws proved
about them) and the hosting theory of clause calls, built together. Proofs relating the engine's
step to the hosting theory live beside this module, in `EngineStep/`. The library is built only
with `-Ktcalc` (see the lakefile).
-/

@[expose] public section
