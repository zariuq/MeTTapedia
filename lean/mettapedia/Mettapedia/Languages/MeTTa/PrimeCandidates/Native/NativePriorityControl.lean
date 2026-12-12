module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeControlChanges
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Strategies.NativeGradeControls
public import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeAccumulatorBounds
public import Mettapedia.GSLT.Core.KeyOrder
public import Mettapedia.GSLT.Core.PortfolioController
public import Mettapedia.GSLT.Core.SourceExecutionCosts
public import Mettapedia.GSLT.Core.BoundedSelection
public import Mettapedia.GSLT.Core.WeightOrderedSelection
public import Mettapedia.GSLT.Core.PriorityKeyOrder
public import Mettapedia.Algorithms.PositivePathSearch
public import Mettapedia.GSLT.Parsing.ClassAwarePackedForestKBestControls
public import Mettapedia.Languages.ProcessCalculi.MORK.MM2MatchingBatch
public import Mettapedia.Languages.ProcessCalculi.MORK.MM2GivenClause
public import Mettapedia.Languages.ProcessCalculi.MORK.MM2OccurrenceSupport
public import Mettapedia.Languages.ProcessCalculi.MORK.MM2QueueFairness

public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeControlChanges
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeControlChanges
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Strategies.NativeGradeControls
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Strategies.NativeGradeControls
public meta import Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeAccumulatorBounds
import all Mettapedia.Languages.MeTTa.PrimeCandidates.Native.NativeAccumulatorBounds
public meta import Mettapedia.GSLT.Core.KeyOrder
import all Mettapedia.GSLT.Core.KeyOrder
public meta import Mettapedia.GSLT.Core.PortfolioController
import all Mettapedia.GSLT.Core.PortfolioController
public meta import Mettapedia.GSLT.Core.SourceExecutionCosts
import all Mettapedia.GSLT.Core.SourceExecutionCosts
public meta import Mettapedia.GSLT.Core.BoundedSelection
import all Mettapedia.GSLT.Core.BoundedSelection
public meta import Mettapedia.GSLT.Core.WeightOrderedSelection
import all Mettapedia.GSLT.Core.WeightOrderedSelection
public meta import Mettapedia.GSLT.Core.PriorityKeyOrder
import all Mettapedia.GSLT.Core.PriorityKeyOrder
public meta import Mettapedia.Algorithms.PositivePathSearch
import all Mettapedia.Algorithms.PositivePathSearch
public meta import Mettapedia.GSLT.Parsing.ClassAwarePackedForestKBestControls
import all Mettapedia.GSLT.Parsing.ClassAwarePackedForestKBestControls
public meta import Mettapedia.Languages.ProcessCalculi.MORK.MM2MatchingBatch
import all Mettapedia.Languages.ProcessCalculi.MORK.MM2MatchingBatch
public meta import Mettapedia.Languages.ProcessCalculi.MORK.MM2GivenClause
import all Mettapedia.Languages.ProcessCalculi.MORK.MM2GivenClause
public meta import Mettapedia.Languages.ProcessCalculi.MORK.MM2OccurrenceSupport
import all Mettapedia.Languages.ProcessCalculi.MORK.MM2OccurrenceSupport
public meta import Mettapedia.Languages.ProcessCalculi.MORK.MM2QueueFairness
import all Mettapedia.Languages.ProcessCalculi.MORK.MM2QueueFairness
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Priority and demand policies for native Need execution

This entry point assembles authored Need computation, captured advisory
grades, demand and joint selection, owned revision, exact k-best extraction,
protected scheduling and the independently specified MM2 execution bridge.
Privately prepared MM2 quanta use the common cursor scheduler and private-write
kernel: installation keeps the whole owned residual and pull account, and
completed row observations agree with the independent input matcher. Physical
C node matching, thread-state transport and transactional publication retain
their separate correspondence obligations.
The same private-write kernel retains differently indexed protocol packets;
their complete states and charges compose across installed waves, while each
simultaneous preparation requires distinct writable owners.
Each theorem keeps its fragment, finiteness, cost and observation assumptions.

The executable reference and the native runtime are distinct realizations.
Runtime differential qualification does not establish a C refinement theorem.
Surface weight syntax and physical parallel execution are not fixed here.
-/

end
