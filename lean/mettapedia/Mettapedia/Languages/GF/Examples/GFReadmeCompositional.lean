/-
Compatibility shim.
Canonical location: `Mettapedia/DocText/GFReadmeCompositional.lean`.
-/

module

public import Mettapedia.DocText.GFReadmeCompositional


@[expose] public section

namespace Mettapedia.Languages.GF.Examples.GFReadmeCompositional

export Mettapedia.DocText.GFReadmeCompositional
  ( GFClaim renderGFClaim allGFClaims parseGFClaimLine?
    gfReadmeBlocks gfReadmeMarkdown
    ParsedGFStructuredLine parseSelectedStructuredGFLine?
    selectedStructuredGFLines gfHardAuditPasses gf_hard_audit
    claimRenderedBuckets ambiguousClaimRenderings
    anchor_formalization anchor_no_sorries )

end Mettapedia.Languages.GF.Examples.GFReadmeCompositional
