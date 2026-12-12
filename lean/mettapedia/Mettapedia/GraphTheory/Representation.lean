module

public import Mettapedia.GraphTheory.Representation.Basic
public import Mettapedia.GraphTheory.Representation.SliceSemantics
public import Mettapedia.GraphTheory.Representation.EdgeList
public import Mettapedia.GraphTheory.Representation.AdjacencyMatrix
public import Mettapedia.GraphTheory.Representation.AdjacencyRows
public import Mettapedia.GraphTheory.Representation.NeighborFinsets
public import Mettapedia.GraphTheory.Representation.IncidenceMatrix
public import Mettapedia.GraphTheory.Representation.CSR
public import Mettapedia.GraphTheory.Representation.RotationSystem
public import Mettapedia.GraphTheory.Representation.Transformations
public import Mettapedia.GraphTheory.Representation.RepresentationGSLT
public import Mettapedia.GraphTheory.Representation.EdgeListToMatrixGSLT
public import Mettapedia.GraphTheory.Representation.EdgeListToMatrixLanguageDef
public import Mettapedia.GraphTheory.Representation.EdgeListToMatrixModule
public import Mettapedia.GraphTheory.Representation.EdgeListToMatrixCost
public import Mettapedia.GraphTheory.Representation.SemanticTransport
public import Mettapedia.GraphTheory.Representation.ColoringTransport
public import Mettapedia.GraphTheory.Representation.CostModel
public import Mettapedia.GraphTheory.Representation.CostedRepresentationGSLT
public import Mettapedia.GraphTheory.Representation.RevisionQuery
public import Mettapedia.GraphTheory.Representation.RevisionPortfolio
public import Mettapedia.GraphTheory.Representation.MatrixBridge
public import Mettapedia.GraphTheory.Representation.MatrixSemantics
public import Mettapedia.GraphTheory.Representation.MatrixOperationalTranslation
public import Mettapedia.GraphTheory.Representation.FrontierAffine
public import Mettapedia.GraphTheory.Representation.NeighborTraversal
public import Mettapedia.GraphTheory.Representation.SparseFrontier
public import Mettapedia.GraphTheory.Representation.MaterializedSparseFrontier
public import Mettapedia.GraphTheory.Representation.SparseFrontierControls
public import Mettapedia.GraphTheory.Representation.WeightedSparseFrontier
public import Mettapedia.GraphTheory.Representation.SparseTraversalModule
public import Mettapedia.GraphTheory.Representation.ArraySparseFrontier
public import Mettapedia.GraphTheory.Representation.SparseBackendChoice
public import Mettapedia.GraphTheory.Representation.Hypergraph
public import Mettapedia.GraphTheory.Representation.Metagraph
public import Mettapedia.GraphTheory.Representation.DistinctionBridge
public import Mettapedia.GraphTheory.Representation.WorldModelGSLT
public import Mettapedia.GraphTheory.Representation.SemanticInvariant
public import Mettapedia.GraphTheory.Representation.SemanticRevisionGSLT
public import Mettapedia.GraphTheory.Representation.HigherGraphSemanticGSLT
public import Mettapedia.GraphTheory.Representation.MultiView
public import Mettapedia.GraphTheory.Representation.MigrationExamples

/-!
# Graph representation and behavioral portfolio

Umbrella import for ordinary graph layouts, slice-category and standard-matrix semantics,
hypergraphs, labeled metagraphs, OSLF distinction graphs, revision/query world
models, exact resource accounts, sound refinement rules, their transformation
specifications, and detailed operational GSLTs where small-step machines have
been proved. The matrix materialization language also has an independently
authored module quotation and a checked canonical text/UTF-8 transport.
Conversions carry actual vertex colorings, including prescribed boundary
colors and their counts, and the lookup machines are related by explicit
operational translation contracts.
Ordered neighbor enumeration connects sparse row and CSR folds to the same
matrix frontiers and walk counts. Shared fold paths retain exact entry visits
and finalization, and the module's constructed matrix feeds those sparse queries.
Weighted sparse operators retain repeated coefficients through composition;
an authored traversal module, indexed array lowering and amortized backend
choice connect their operational and matrix meanings.
-/

@[expose] public section
