module

public import Mettapedia.Machines.Cursor.Protocol
public import Mettapedia.Machines.Cursor.Relational
public import Mettapedia.Machines.Cursor.ClientMap
public import Mettapedia.Machines.Cursor.Composition
public import Mettapedia.Machines.Cursor.Transfer
public import Mettapedia.Machines.Cursor.Amortized
public import Mettapedia.Machines.Cursor.Sequence
public import Mettapedia.Machines.Cursor.Fold
public import Mettapedia.Machines.Cursor.SequenceCost
public import Mettapedia.Machines.Cursor.SuffixSummary
public import Mettapedia.Machines.Cursor.Scheduling
public import Mettapedia.Machines.Cursor.Controls
public import Mettapedia.Machines.Cursor.RelationalTransfer
public import Mettapedia.Machines.Cursor.RelationalAmortized
public import Mettapedia.Machines.Cursor.QueueCost
public import Mettapedia.Machines.Cursor.AdaptiveBudget
public import Mettapedia.Machines.Cursor.QueryLowerBound
public import Mettapedia.Machines.Cursor.OwnedLifecycle
public import Mettapedia.Machines.Cursor.TailSummary
public import Mettapedia.Machines.Cursor.GenerationalSharing
public import Mettapedia.Machines.Cursor.ListCells
public import Mettapedia.Machines.Cursor.PrefixBuffer
public import Mettapedia.Machines.Cursor.ProductiveBlocks
public import Mettapedia.Machines.Cursor.ProductiveBlocksControls
public import Mettapedia.Machines.Cursor.GapObservation

/-!
# Cursor protocol algebra

Indexed request/reply protocols reuse polynomial coalgebras for client
control. Local provider and client refinements preserve bounded execution,
live residuals, and declared observations. Guarded transfer, independent
composition, and amortized resource laws support multiple realizations.

The sequence instances cover remaining lists, shared array windows, and
bounded prefetch. Concrete MeTTa and trie adapters live with those subjects;
the generic algebra imports neither. Executable positive and negative
controls are in `Mettapedia.Machines.Cursor.Controls`.

`Fold` is a resumable consumer whose accumulator need not collect a bag.
`SequenceCost` compares copying tails with retained views under the same client,
and `SuffixSummary` prepares the summaries of all tails in one pass.
`Scheduling` proves exact residual and receipt preservation for independently
owned work under per-item allocation equality; shared mutations are excluded.

`RelationalTransfer` moves a residual between representations without a
canonical decoder, and `RelationalAmortized` bounds the resources of such
moves; `QueueCost` is the two-list queue under that account.  `AdaptiveBudget`
lets a policy choose each round's budget without authority over the
computation, `QueryLowerBound` proves that observing an arbitrary prefix must
read it, and `OwnedLifecycle` publishes and cancels owned answer cursors.
`TailSummary` and `GenerationalSharing` are the summaries and storage
generations that retained tails rely on; `ListCells` and `PrefixBuffer` are
the PeTTa lane's list cells and constant-time `cons` onto flat lists.

`GapObservation` gives trie seeks their negative footprints: a seek certifies
the gap it skipped, and an adaptive cursor program replays in every space that
validates its gaps and children, while positive reads alone miss phantoms.

`ProductiveBlocks` connects the independently recursive cursor driver to the
common prefix/residual machine interface, retaining ordered request receipts,
the exact reply-indexed continuation and its provider charge account.
-/

@[expose] public section
