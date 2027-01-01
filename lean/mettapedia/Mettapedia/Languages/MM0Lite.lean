module

public import Mettapedia.Languages.MM0Lite.LanguageDef
public import Mettapedia.Languages.MM0Lite.OSLFInstance
public import Mettapedia.Languages.MM0Lite.Conformance
public import Mettapedia.Languages.MM0Lite.LookupPlan
public import Mettapedia.Languages.MM0Lite.RewriteIR
public import Mettapedia.Languages.MM0Lite.TransitionSpec
public import Mettapedia.Languages.MM0Lite.SpecProfile

/-!
# MM0-Lite

Minimal MM0-inspired proof-checking language:
- executable `LanguageDef.Source`
- OSLF/GSLT synthesis instance
- kernel-checked positive and negative conformance examples
-/

@[expose] public section
