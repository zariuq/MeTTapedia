import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.Algorithms.Compression.RepeatedBlock
import Mettapedia.Algorithms.Compression.SyntaxFactor
import Mettapedia.Algorithms.Compression.Framing
import Mettapedia.Algorithms.Compression.TemplateMatching
import Mettapedia.Algorithms.Compression.FramedTree
import Mettapedia.Algorithms.Compression.UnsignedBytes
import Mettapedia.Algorithms.Compression.WholeArtifact
import Mettapedia.Algorithms.Compression.Search
import Mettapedia.Algorithms.Compression.FairSearch
import Mettapedia.Algorithms.Compression.ScopedGuidance
import Mettapedia.Algorithms.Compression.TemplateGrammar
import Mettapedia.Algorithms.Compression.CompactDag
import Mettapedia.Algorithms.Compression.SourceFrame
import Mettapedia.Algorithms.Compression.TreeArchive
import Mettapedia.Algorithms.Compression.ScopedFactor
import Mettapedia.Examples.Compression.ScopedTemplateControls
import Mettapedia.Examples.Compression.ScopedGuidanceControls
import Mettapedia.Computability.KolmogorovComplexity.FeatureTheory
import Mettapedia.Computability.KolmogorovComplexity.FeatureIncompressibility
import Mettapedia.Computability.KolmogorovComplexity.BoundedFeature
import Mettapedia.Languages.FeatureScene.Basic

/-! Integration audit. Generic algorithms do not import this example client. -/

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
