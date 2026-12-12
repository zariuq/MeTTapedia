module

public import Mettapedia.Machines.CMemory.Block
public import Mettapedia.Machines.CMemory.Primitives
public import Mettapedia.Machines.CMemory.Assertions
public import Mettapedia.Machines.CMemory.Values
public import Mettapedia.Machines.CMemory.Array
public import Mettapedia.Machines.CMemory.Examples
public import Mettapedia.Machines.CMemory.Fractional
public import Mettapedia.Machines.CMemory.Lift
public import Mettapedia.Machines.CMemory.Concurrency
public import Mettapedia.Machines.CMemory.ExecutableStorage
public import Mettapedia.Machines.CMemory.ExecutableStorageControls
public import Mettapedia.Machines.CMemory.ProductiveBlocks
public import Mettapedia.Machines.CMemory.ProductiveBlocksControls

import all Mettapedia.Machines.CMemory.Block
import all Mettapedia.Machines.CMemory.Primitives
import all Mettapedia.Machines.CMemory.Assertions
import all Mettapedia.Machines.CMemory.Values
import all Mettapedia.Machines.CMemory.Array
import all Mettapedia.Machines.CMemory.Examples
import all Mettapedia.Machines.CMemory.Fractional
import all Mettapedia.Machines.CMemory.Lift
import all Mettapedia.Machines.CMemory.Concurrency
import all Mettapedia.Machines.CMemory.ExecutableStorage
import all Mettapedia.Machines.CMemory.ExecutableStorageControls
import all Mettapedia.Machines.CMemory.ProductiveBlocks
import all Mettapedia.Machines.CMemory.ProductiveBlocksControls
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
# A C memory model on Mettapedia's separation logic

Three layers connect proofs about C programs over idealized split heaps to
physical C memory.

**Layer 1: block memory as a separation algebra.**

* `CMemory.Block`: blocks with a size, a liveness bit and cells; pointers with
  provenance; the heap as a separation algebra built from `instPi`, `Excl`
  and the product instance; cell permissions as an interface with exclusive
  cells as one instance.
* `CMemory.Primitives`: load, store, malloc, free, realloc, pointer
  comparison and undefined behaviour as local actions; the frame rule for every
  C program, from `AbstractSeparationLogic`; memory stays well formed.
* `CMemory.Assertions`: points-to, cell ranges, live and dead blocks, and the
  small axiom of every primitive.
* `CMemory.Values`, `CMemory.Array`: scalar values and typed loads; dynamic
  arrays and the specification of their `reserve` growth step.
* `CMemory.Examples`, `CMemory.Fractional`: positive and negative controls;
  fractional permissions for shared reading.

**Layer 2: lifting to split heaps** (`CMemory.Lift`): the representation of
Co5's counted arrays and spaces, and refinement of `PostIndex.store`,
`writeLink` and `writeBatch` by the publisher's stores on block memory.

**Layer 3: concurrency** (`CMemory.Concurrency`, with the generic
`DisjointConcurrency` and `LockInvariant`): disjoint parallel composition, one
lock with a resource invariant, and data-race freedom of every reachable
interleaving.
-/

end
