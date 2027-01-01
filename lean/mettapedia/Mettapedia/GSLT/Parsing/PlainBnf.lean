module

public import Mettapedia.GSLT.LanguageDef.CanonicalSourceGSLT
public import Mettapedia.GSLT.Parsing.CanonicalSourceHornElaboration
public import Mettapedia.GSLT.Parsing.HornCertificateGSLT
public import Mettapedia.GSLT.Parsing.CanonicalSourceOperationalGSLT
public import Mettapedia.GSLT.Parsing.HornEquationInstantiation
public import Mettapedia.GSLT.Parsing.PlainBnfSourceTextAppend
public import Mettapedia.GSLT.Parsing.PlainBnfStructuredDenotation
public import Mettapedia.GSLT.Parsing.PlainBnfSemanticAdmission
public import Mettapedia.GSLT.Parsing.PlainBnfGraphSemantics
public import Mettapedia.GSLT.Parsing.PlainBnfDenotationCompilation
public import Mettapedia.GSLT.Parsing.PlainBnfStructuredValueCodec
public import Mettapedia.GSLT.Parsing.PlainBnfDenotationValueCodec

/-!
# Plain-BNF semantic and compilation boundary

This umbrella collects the typed structured grammar, its total denotation to a
syntax `LanguageDef.Source` and parser profile, the ParserPack semantic compilation,
and the exact physical CeTTa value codecs.  Operational correspondence for the
authored GSLT programs and native parser implementations remains a separate
layer.
-/

@[expose] public section
