module

public import Mettapedia.OSLF.Framework.RhoPublicEndpointControls
meta import Mettapedia.OSLF.Framework.RhoPublicEndpointWords
meta import Mettapedia.OSLF.Framework.RhoPublicEndpointControls
meta import Mettapedia.OSLF.Syntax.RhoScopedClassCodec
meta import Mettapedia.OSLF.Syntax.RhoIntrinsicCanonicalControls
meta import Mettapedia.OSLF.Syntax.RhoIntrinsicEncoding
meta import Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefSemanticAgreement

/-!
# Computations on public rho class words

A closed communication is observable. A free drop is admitted and inert.
A crossing that the equations can repair is admitted, while a persistent
crossing and trailing symbols are rejected.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.RhoPublicEndpointWords

open Mettapedia.GSLT Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.Binding Mettapedia.OSLF.Binding.WireCodec
open RhoSchema RhoSchema.IntrinsicEncoding RhoIntrinsicReadback RhoQuotationClassFibres
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open LanguageDefGSLT LanguageDefRewriteSystem LanguageDefSemanticAgreement HennessyMilnerRho

open QuotientEndpointWords

#guard ((transitions (encode presentedClosedCommSource)).getD []).contains
  (encode presentedClosedCommTarget)
#guard transitions (encode presentedClosedFreeDrop) == some []
#guard (transitions (RhoScopedSearch.word crossingQuote)).isSome
#guard (transitions (RhoScopedSearch.word persistentQuotedBinder)).isNone
#guard (transitions (encode presentedClosedFreeDrop ++ [0])).isNone

end Mettapedia.OSLF.Framework.RhoPublicEndpointWords

