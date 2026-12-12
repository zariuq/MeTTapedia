module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.MaudeACUEquationCompilation
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.MaudeACUEquationCompilation
public import Mettapedia.Languages.Maude.BagCardinality
public meta import Mettapedia.Languages.Maude.BagCardinality
public import Mettapedia.Languages.Maude.BagIdempotence
public meta import Mettapedia.Languages.Maude.BagIdempotence
public import Mettapedia.Languages.Maude.Examples
public meta import Mettapedia.Languages.Maude.Examples
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.MaudeACUBagPresentation
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.MaudeACUBagPresentation
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.MaudeACUBagCompilation
public meta import Mettapedia.GSLT.LanguageDef.ModuleFormat.MaudeACUBagCompilation

/-! Equation-stage controls distinguish scalar equations, ground ACU
extension and the explicitly justified pointwise idempotence strategy.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.MaudeCompilation.ACUEquationCompilation.Controls

open Mettapedia.Languages
open Mettapedia.OSLF.MeTTaIL Syntax

def groundCarrierRow : Maude.Row := ⟨"replace-a", [], [],
  Maude.BagCardinality.token "a", Maude.BagCardinality.token "b"⟩
def variableCarrierRow : Maude.Row := ⟨"erase-bag", [("B", "Bag")], [],
  .var "B", Maude.BagCardinality.operation.unit⟩

#guard groundCarrierRow.check Maude.Examples.cardinality.signature
#guard variableCarrierRow.check Maude.Examples.cardinality.signature
#guard (equationRule? Maude.BagCardinality.operation groundCarrierRow 0).map (·.left) == some
  (ACUBagPresentation.pack (ACUBagCompilation.wrapperName Maude.BagCardinality.operation.declaration)
    [Maude.BagCardinality.token "a"] (some ACUBagCompilation.restName))
#guard (equationRule? Maude.BagCardinality.operation groundCarrierRow 0).map (·.right) == some
  (ACUBagPresentation.pack (ACUBagCompilation.wrapperName Maude.BagCardinality.operation.declaration)
    [Maude.BagCardinality.token "b"] (some ACUBagCompilation.restName))
#guard (equationRule? Maude.BagCardinality.operation variableCarrierRow 0).isNone
#guard !(prepare Maude.BagIdempotence.operation).isOk
#guard (prepareIdempotence Maude.BagIdempotence.operation).isOk
#guard !(prepareIdempotence Maude.BagCardinality.operation).isOk

end Mettapedia.GSLT.LanguageDef.ModuleFormat.MaudeCompilation.ACUEquationCompilation.Controls
