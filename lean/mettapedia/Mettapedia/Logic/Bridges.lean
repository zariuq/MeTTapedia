module

public import Mettapedia.Logic.Bridges.FoundationCertificateGSLT
public import Mettapedia.Logic.Bridges.FoundationProofAuthority
public import Mettapedia.Logic.Bridges.FoundationSecondIncompletenessAuthority
public import Mettapedia.Logic.Bridges.FoundationBootstrapIndexSeparation

/-!
# Bridges between external logical foundations and Mettapedia authorities

This umbrella contains proof-relevant translations and exact authority
connections.  The external systems retain their own syntax, proof terms, and
metatheorems; the bridge modules state precisely which of those structures are
transported into GSLT or SemanticService interfaces.
-/

@[expose] public section
