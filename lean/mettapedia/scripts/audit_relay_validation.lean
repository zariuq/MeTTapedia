import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.Tools.Formats.MeTTa.Material
import Mettapedia.Tools.Formats.MeTTa.TheoryQuestion
import Mettapedia.Tools.Formats.MeTTa.FamilyQuestion
import Mettapedia.Validation.MeTTa.Relay.ConstructorReview
import Mettapedia.Validation.MeTTa.Relay.LayerReview
import Mettapedia.Validation.MeTTa.Relay.BasedPaths
import Mettapedia.Validation.MeTTa.Relay.OccurrenceReview
import Mettapedia.Validation.MeTTa.Relay.Compact
import Mettapedia.Validation.MeTTa.Relay.CompactComparison
import Mettapedia.Validation.MeTTa.Relay.StockReview
import Mettapedia.Validation.Lean.StatementSupport
import Mettapedia.Tools.Formats.MeTTa.IntegerRegion
import Mettapedia.Validation.MeTTa.Relay.BoundedEntry
import Mettapedia.Validation.MeTTa.Relay.IndexLowering
import Mettapedia.Validation.MeTTa.Relay.InfiniteOrbit
import Mettapedia.Computability.DiscreteRay
import Mettapedia.Logic.LP.SuccessorModels
import Mettapedia.Tools.Formats.MeTTa.EquationMethod
import Mettapedia.Tools.Formats.MeTTa.LinkedPlan
import Mettapedia.Tools.Formats.MeTTa.EquationContract
import Mettapedia.Tools.Formats.MeTTa.StagedApplication
import Mettapedia.Tools.Formats.MeTTa.SignatureFormation
import Mettapedia.Tools.Formats.MeTTa.InductionPrinciple
import Mettapedia.Tools.Formats.MeTTa.MaterialSignature
import Mettapedia.Validation.MeTTa.Relay.MaterialWitness
import Mettapedia.Validation.MeTTa.Relay.GroundReplay
import Mettapedia.Tools.Formats.MeTTa.KernelArticle

#audit_standard_axioms [
  Mettapedia.Validation.MeTTa.Relay.IntegerRegion,
  Mettapedia.Validation.MeTTa.Relay.BoundedEntry,
  Mettapedia.Validation.MeTTa.Relay.IndexLowering,
  Mettapedia.Validation.MeTTa.Relay.InfiniteOrbit,
  Mettapedia.Computability.DiscreteRay,
  Mettapedia.Logic.LP.SuccessorModels,
  Mettapedia.Tools.Formats.MeTTa.IntegerRegion,
  Mettapedia.Tools.Formats.MeTTa.TheoryQuestion,
  Mettapedia.Tools.Formats.MeTTa.FamilyQuestion,
  Mettapedia.Validation.MeTTa.Relay.ConstructorReview,
  Mettapedia.Tools.Formats.MeTTa.LayerQuestion,
  Mettapedia.Validation.MeTTa.Relay.LayerReplay,
  Mettapedia.Validation.MeTTa.Relay.LayerReview,
  Mettapedia.Tools.Formats.MeTTa.CatalogueQuestion,
  Mettapedia.Validation.MeTTa.Relay.CatalogueReview,
  Mettapedia.Validation.MeTTa.Relay.OccurrenceReview,
  Mettapedia.Tools.Formats.GSLT.NamedArticles,
  Mettapedia.Tools.Formats.GSLT.SharedArticles,
  Mettapedia.Validation.GSLT.KeyedHypotheses,
  Mettapedia.Tools.Formats.GSLT.Comprehension,
  Mettapedia.Validation.MeTTa.Relay.Compact,
  Mettapedia.Validation.MeTTa.Relay.CompactComparison,
  Mettapedia.Validation.MeTTa.Relay.StockReview,
  Mettapedia.Tools.Formats.MeTTa.Material,
  Mettapedia.Validation.MeTTa.Relay.Material,
  Mettapedia.Validation.MeTTa.Relay.FiniteObservation,
  Mettapedia.Validation.Lean.StatementSupport,
  Mettapedia.Tools.Formats.MeTTa.KernelArticle,
  Mettapedia.Tools.Formats.MeTTa.EquationContract,
  Mettapedia.Validation.MeTTa.Relay.EquationContract,
  Mettapedia.Validation.MeTTa.Relay.KernelReplay,
  Mettapedia.Validation.MeTTa.Relay.PairedFields,
  Mettapedia.Tools.Formats.MeTTa.InductionPrinciple,
  Mettapedia.Validation.MeTTa.Relay.InductionPrinciple,
  Mettapedia.Validation.MeTTa.Relay.BasedPaths,
  Mettapedia.Tools.Formats.MeTTa.Induction,
  Mettapedia.Tools.Formats.MeTTa.SignatureFormation,
  Mettapedia.Tools.Formats.MeTTa.MaterialSignature,
  Mettapedia.Validation.MeTTa.Relay.MaterialSignature,
  Mettapedia.Validation.MeTTa.Relay.MaterialWitness,
  Mettapedia.Validation.MeTTa.Relay.GroundReplay,
  Mettapedia.Validation.MeTTa.Relay.SignatureFormation,
  Mettapedia.Validation.MeTTa.Relay.TransparentComparison,
  Mettapedia.Tools.Formats.MeTTa.NaturalTerms,
  Mettapedia.Tools.Formats.MeTTa.StagedApplication,
  Mettapedia.Validation.MeTTa.Relay.StagedApplication,
  Mettapedia.Validation.MeTTa.Relay.LinkedPlan,
  Mettapedia.Tools.Formats.MeTTa.LinkedPlan,
  Mettapedia.Validation.MeTTa.Relay.EquationMethod,
  Mettapedia.Tools.Formats.MeTTa.EquationMethod]
