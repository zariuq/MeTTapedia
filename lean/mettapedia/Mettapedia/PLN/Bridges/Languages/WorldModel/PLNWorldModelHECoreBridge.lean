module

public import Mettapedia.Languages.MeTTa.HE.CoreFragment
public import Mettapedia.PLN.Bridges.Languages.WorldModel.PLNWorldModelHERuntimeBridge

public meta import Mettapedia.Languages.MeTTa.HE.CoreFragment
import all Mettapedia.Languages.MeTTa.HE.CoreFragment
public meta import Mettapedia.PLN.Bridges.Languages.WorldModel.PLNWorldModelHERuntimeBridge
import all Mettapedia.PLN.Bridges.Languages.WorldModel.PLNWorldModelHERuntimeBridge
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# HE Core Fragment -> WM Bridge

Composes the first explicit `HECore` runtime fragment through the existing
runtime-to-WM consequence interface.

This is deliberately a composition result:
- `HECoreStep` is a smaller runtime fragment
- `HEJudgmentWMInterface` is unchanged
- the fragment lands on the existing WM-facing `C*` side by forgetting
  `HECoreStep` to the authored `HELanguageStep`

Positive example:
- a core-fragment HE rule yields a `WMConsequenceRuleOn`.

Negative example:
- this is not a claim that HE runtime reduces to TwoSortPiSigmaId `A` or `B`.
-/

namespace Mettapedia.PLN.Bridges.Languages.WorldModel.PLNWorldModelHECoreBridge

open Mettapedia.PLN.Evidence.EvidenceClass
open Mettapedia.PLN.WorldModel
open Mettapedia.PLN.Bridges.Languages.WorldModel.PLNWorldModelRuntimeBridge
open Mettapedia.PLN.Bridges.Languages.WorldModel.PLNWorldModelHERuntimeBridge
open Mettapedia.Languages.MeTTa.HE.CoreFragment
open Mettapedia.OSLF.MeTTaIL.Syntax

/-- Any HE core step transports to a WM strength obligation once an HE
runtime interpretation interface is fixed. -/
theorem heCoreStep_to_wmStrengthObligation
    {State Query : Type*} [EvidenceType State] [BinaryWorldModel State Query]
    (I : HEJudgmentWMInterface State Query)
    {W : State} {p q : Pattern}
    (hW : I.side W)
    (hstep : HECoreStep p q) :
    WMStrengthObligation State Query W (I.encode p) (I.encode q) :=
  HEJudgmentWMInterface.languageStep_to_wmStrengthObligation
    I hW (toLanguageStep hstep)

/-- Any star closure in the HE core fragment transports to a WM strength
obligation once an HE runtime interpretation interface is fixed. -/
theorem heCoreStepStar_to_wmStrengthObligation
    {State Query : Type*} [EvidenceType State] [BinaryWorldModel State Query]
    (I : HEJudgmentWMInterface State Query)
    {W : State} {p q : Pattern}
    (hW : I.side W)
    (hstar : HECoreStepStar p q) :
    WMStrengthObligation State Query W (I.encode p) (I.encode q) :=
  HEJudgmentWMInterface.languageStepStar_to_wmStrengthObligation
    I hW (toLanguageStepStar hstar)

/-- Package one HE core step as a WM consequence rule via the existing
runtime-to-WM bridge. -/
def wmConsequenceRuleOn_of_heCoreStep
    {State Query : Type*} [EvidenceType State] [BinaryWorldModel State Query]
    (I : HEJudgmentWMInterface State Query)
    {p q : Pattern}
    (hstep : HECoreStep p q) :
    WMConsequenceRuleOn State Query :=
  I.wmConsequenceRuleOn_of_languageStep (toLanguageStep hstep)

/-- Package HE core star closure as a WM consequence rule via the existing
runtime-to-WM bridge. -/
def wmConsequenceRuleOn_of_heCoreStepStar
    {State Query : Type*} [EvidenceType State] [BinaryWorldModel State Query]
    (I : HEJudgmentWMInterface State Query)
    {p q : Pattern}
    (hstar : HECoreStepStar p q) :
    WMConsequenceRuleOn State Query :=
  I.wmConsequenceRuleOn_of_languageStepStar (toLanguageStepStar hstar)

end Mettapedia.PLN.Bridges.Languages.WorldModel.PLNWorldModelHECoreBridge

end
