module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.Algorithms.Compression.RepeatedBlock
public import Mettapedia.Algorithms.Compression.SyntaxFactor
public import Mettapedia.Algorithms.Compression.Framing
public import Mettapedia.Algorithms.Compression.TemplateMatching
public import Mettapedia.Algorithms.Compression.FramedTree
public import Mettapedia.Algorithms.Compression.UnsignedBytes
public import Mettapedia.Algorithms.Compression.WholeArtifact
public import Mettapedia.Algorithms.Compression.Search
public import Mettapedia.Algorithms.Compression.FairSearch
public import Mettapedia.Algorithms.Compression.ScopedGuidance
public import Mettapedia.Algorithms.Compression.TemplateGrammar
public import Mettapedia.Algorithms.Compression.CompactDag
public import Mettapedia.Algorithms.Compression.SourceFrame
public import Mettapedia.Algorithms.Compression.TreeArchive
public import Mettapedia.Algorithms.Compression.ScopedFactor
public import Mettapedia.Examples.Compression.ScopedTemplateControls
public import Mettapedia.Examples.Compression.ScopedGuidanceControls
public import Mettapedia.Computability.KolmogorovComplexity.FeatureTheory
public import Mettapedia.Computability.KolmogorovComplexity.FeatureIncompressibility
public import Mettapedia.Computability.KolmogorovComplexity.BoundedFeature
public import Mettapedia.Languages.FeatureScene.Basic

/-! Integration audit. Generic algorithms do not import this example client. -/

@[expose] public section

#audit_standard_axioms [
  Mettapedia.Algorithms.Compression.Checked,
  Mettapedia.Algorithms.Compression.CompactDag,
  Mettapedia.Algorithms.Compression.CostedArtifact,
  Mettapedia.Algorithms.Compression.FairQueue,
  Mettapedia.Algorithms.Compression.FairSearch,
  Mettapedia.Algorithms.Compression.FramedTree,
  Mettapedia.Algorithms.Compression.Framing,
  Mettapedia.Algorithms.Compression.RepeatedBlock,
  Mettapedia.Algorithms.Compression.ScopedChoices,
  Mettapedia.Algorithms.Compression.ScopedFactor,
  Mettapedia.Algorithms.Compression.ScopedGuidance,
  Mettapedia.Algorithms.Compression.ScopedTemplateWire,
  Mettapedia.Algorithms.Compression.ScopedTemplates,
  Mettapedia.Algorithms.Compression.Search,
  Mettapedia.Algorithms.Compression.SourceFrame,
  Mettapedia.Algorithms.Compression.SyntaxFactor,
  Mettapedia.Algorithms.Compression.TemplateGrammar,
  Mettapedia.Algorithms.Compression.TemplateMatching,
  Mettapedia.Algorithms.Compression.TreeArchive,
  Mettapedia.Algorithms.Compression.UnsignedBytes,
  Mettapedia.Algorithms.Compression.WholeArtifact,
  Mettapedia.Computability.KolmogorovComplexity.BoundedFeature,
  Mettapedia.Computability.KolmogorovComplexity.FeatureIncompressibility,
  Mettapedia.Computability.KolmogorovComplexity.FeatureTheory,
  Mettapedia.Examples.Compression.ScopedGuidanceControls,
  Mettapedia.Examples.Compression.ScopedTemplateControls,
  Mettapedia.Languages.FeatureScene.Basic]
