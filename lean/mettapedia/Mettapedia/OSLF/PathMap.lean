module

public import Mettapedia.OSLF.PathMap.Core
public import Mettapedia.OSLF.PathMap.RelationBridge
public import Mettapedia.OSLF.PathMap.Zipper
public import Mettapedia.OSLF.PathMap.ZipperExecution
public import Mettapedia.OSLF.PathMap.FlatZipperInstance
public import Mettapedia.OSLF.PathMap.OSLFInstance
public import Mettapedia.OSLF.PathMap.PLNBridge
public import Mettapedia.OSLF.PathMap.SolomonoffBridge
public import Mettapedia.OSLF.PathMap.Measure
public import Mettapedia.OSLF.PathMap.WorldModelBridge
public import Mettapedia.OSLF.PathMap.VarIdBridge
public import Mettapedia.OSLF.PathMap.CountedBatchRefinement
public import Mettapedia.OSLF.PathMap.PullConsumerRefinement
public import Mettapedia.OSLF.PathMap.Trie.CoinductiveTrie
public import Mettapedia.OSLF.PathMap.Trie.FiniteTrie
public import Mettapedia.OSLF.PathMap.Trie.TrieRefinement
public import Mettapedia.OSLF.PathMap.Trie.TriePathMapInstance
public import Mettapedia.OSLF.PathMap.Trie.TrieZipper
public import Mettapedia.OSLF.PathMap.Trie.ZamContracts
public import Mettapedia.OSLF.PathMap.PathAlgebra.FreeMonoidBoundary
public import Mettapedia.OSLF.PathMap.PathAlgebra.FinLanguage
public import Mettapedia.OSLF.PathMap.PathAlgebra.ZippyLaws
public import Mettapedia.OSLF.PathMap.PathAlgebra.PathSpaceOps

/-!
# PathMap Formalization

Lean 4 formalization of PathMap's algebraic interface, providing:

1. `PathMap.Core` — `AlgebraicResult`, `PathMapLattice`, `PathMapDistributiveLattice`,
   `PathMapQuantale` typeclasses with algebraic laws (`JoinComm`, `MeetComm`,
   `JoinIdem`, `MeetIdem`, `Absorption`).  Concrete instances for `Bool` (all 5
   laws) and `Finset α` (all 5 laws).

2. `PathMap.Zipper` — `ZipperMoving`, `ZipperValues`, `ZipperWriting`,
   `ZipperIteration`, `ZipperForking`, `ZipperAbsolutePath` typeclass hierarchy
   with the fundamental invariant ("focus cannot move above root") and
   `SubtractLeftBiased` (`psubtract` never returns `COUNTER_IDENT`).

3. `PathMap.ZipperExecution` — `ZipperIterationSound` contract: zipper-based
   traversal collects exactly the stored values.  ZAM soundness theorems
   connecting zipper execution to OSLF reduction and modal operators.

4. `PathMap.FlatZipperInstance` — Reference `ZipperIterationSound` instance
   (flat list, no trie structure).  Validates the contract is satisfiable.

5. `PathMap.RelationBridge` — `RelationalSpace` typeclass abstracting the current
   `RelationEnv` (list-of-tuples) interface.

6. `PathMap.Trie.*` — Byte-indexed trie formalization (970 lines, 0 sorries):
   - `CoinductiveTrie` — `CTrie V`: coalgebraic trie, bisimulation, algebraic laws
   - `FiniteTrie` — `FTrie V`: inductive trie, join/meet/subtract/restrict
   - `TrieRefinement` — `FTrie → CTrie` embedding, `join_lookup` homomorphism
   - `TriePathMapInstance` — `PathMapQuantale (FTrie V)` + `JoinIdem` / `MeetIdem`
   - `TrieZipper` — `SimpleTrieZipper V`, `ZipperIterationSound` proof

## Relationship to OSLF

The OSLF's `RelationEnv` (`MeTTaIL/Engine.lean`) is the current concrete backend
for the `relationQuery` premise type.  PathMap is the planned replacement from
the MORK project.  The `RelationalSpace` typeclass in `RelationBridge` ensures
the OSLF formalization is not coupled to any specific storage backend.

The trie stack provides the first concrete `PathMapQuantale` instance backed by
an actual trie data structure (as opposed to flat `Finset` or `Bool` instances).

## References
- PathMap `ring.rs`: `PathMap/src/ring.rs`
- PathMap book:      `1.01.00_algebraic_ops.md`, `1.01.01_algebraic_traits.md`
- MORK kernel:       `MORK/`
- Abel, "Formal Languages, Coinductively Formalized in Agda" (Ljubljana 2017)
- Traytel et al., "Formal Languages, Formally and Coinductively" (FSCD 2016)
-/

@[expose] public section
