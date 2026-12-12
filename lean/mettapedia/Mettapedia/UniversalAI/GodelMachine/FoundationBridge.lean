module

public import Foundation.FirstOrder.Bootstrapping.FixedPoint
public import Foundation.FirstOrder.Incompleteness.First
public import Foundation.FirstOrder.Incompleteness.Second
public import Foundation.ProvabilityLogic.Arithmetic

public import Mettapedia.UniversalAI.GodelMachine.Basic

/-!
# Foundation ↔ Gödel Machine Bridge (minimal)

This file is intentionally lightweight: it just checks that the external `Foundation`
package is available from Mettapedia and that the key fixed-point / incompleteness /
provability-logic modules import cleanly under Lean `v4.27.0` + Mathlib `v4.27.0`.

No translation layer or proof integration is implemented here yet.
-/

@[expose] public section

namespace Mettapedia.UniversalAI.GodelMachine.FoundationBridge

end Mettapedia.UniversalAI.GodelMachine.FoundationBridge

