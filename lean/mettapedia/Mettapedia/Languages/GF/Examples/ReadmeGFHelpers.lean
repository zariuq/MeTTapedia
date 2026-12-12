/-
Compatibility shim.
Canonical location: `Mettapedia/DocText/ReadmeGFHelpers.lean`.
-/

module

public import Mettapedia.DocText.ReadmeGFHelpers


@[expose] public section

namespace Mettapedia.Languages.GF.Examples.ReadmeGFHelpers

export Mettapedia.DocText.ReadmeGFHelpers
  ( properNameNP conjNPStr linConjNP ppAdv This_Det ensurePeriod
    mkPresPos mkPresNeg withParenRef copulaNP copulaAdj
    linMassPluralNP mkPresNegCopulaNP mkPresNegCopulaStr
    capitalizeFirst stripTerminalPeriod )

end Mettapedia.Languages.GF.Examples.ReadmeGFHelpers
