module

public import Mettapedia.OSLF.Syntax.RhoScopedSearchControls
meta import Mettapedia.OSLF.Syntax.RhoScopedSearchControls
meta import Mettapedia.OSLF.Syntax.RhoScopedComputedSteps
meta import Mettapedia.OSLF.Syntax.RhoScopedComputedReadings
meta import Mettapedia.OSLF.Syntax.RhoScopedJointQuestions
meta import Mettapedia.OSLF.Syntax.RhoScopedJointSearch
meta import Mettapedia.OSLF.Syntax.RhoScopedStepWords
meta import Mettapedia.OSLF.Syntax.RhoScopedClassCodec
meta import Mettapedia.OSLF.Syntax.RhoScopedComputedHeads
meta import Mettapedia.OSLF.Syntax.RhoScopedReactionReceiptControls
meta import Mettapedia.OSLF.Syntax.RhoScopedPayloadControls
meta import Mettapedia.OSLF.Syntax.RhoQuotationClassFibres
meta import Mettapedia.OSLF.Syntax.RhoIntrinsicCanonicalEquivalence
meta import Mettapedia.OSLF.Syntax.RhoIntrinsicReadbackConstructors
meta import Mettapedia.OSLF.Syntax.RhoEquationConstructorControls
meta import Mettapedia.OSLF.Syntax.RhoScopedParallelEvents
meta import Mettapedia.OSLF.Syntax.RhoFiniteQuotationOrigins
meta import Mettapedia.OSLF.Syntax.BindingWireBinary
meta import Mettapedia.GSLT.Logic.HigherOrderModalEvaluation
meta import Mettapedia.GSLT.Logic.HigherOrderModalTests

/-!
# Executing scoped source questions

Exercise the mathematical enumerator and reader over both open and closed
terms. The metatheory and the quantified controls are independent of these
small computations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RhoScopedSearch

open RhoSchema RhoQuotationClassFibres RhoEquationConstructorControls
open RhoSchema.IntrinsicEncoding RhoIntrinsicReadback RhoCanonicalNamePairs
open RhoIntrinsicCanonicalBag RhoScopedConstructorInventory
open RhoScopedReactionReadout RhoScopedParallelEvents RhoScopedParallelInventory
open MeTTaIL.Syntax

variable {Γ Δ : Ctx sig}

open RhoScopedPayloadObservations.Messages (packet)
open RhoScopedReactionReceiptControls
open RhoFiniteQuotationOrigins (openName)
open Joint

#guard (successors allRules suspended (zero [])).length == 2
#guard (successors communicationOnly suspended (zero [])).isEmpty
#guard (successors allRules (drop openName) (zero [Srt.nm])).length == 1
#guard (successors allRules (zero []) (zero [])).isEmpty
#guard (successors communicationOnly quotedBoundRoot.source (zero [])).any
  (equationClassTest quotedBoundTarget)
#guard (splits (join visible visible)).length == 3
#guard (splits (join visible suspended)).length == 4
#guard (Words.run allRules (Words.ask suspended (zero []))).map List.length == some 2
#guard (Words.run allRules (Words.ask suspended (zero []) ++ [0])).isNone

def actualMessage := communication (zero []) (quote (zero []))
  (exactly (representative visible)) .top .top

#guard (machine allRules).eval actualMessage
  (packet (quote (zero [])) visible (zero [Srt.nm]))
#guard !(machine allRules).eval actualMessage
  (packet (quote (zero [])) suspended (zero [Srt.nm]))
#guard (machine communicationOnly).eval
  (communication (zero []) (quote (zero [])) (exactly null)
    (exactly quotedBoundContinuation) (exactly (representative quotedBoundTarget)))
  quotedBoundRoot.source

end Mettapedia.OSLF.Binding.RhoScopedSearch

