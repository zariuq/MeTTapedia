module

public import Mettapedia.Machines.VersionedValidation.Clock
public import Mettapedia.Machines.VersionedValidation.Versions
public import Mettapedia.Machines.VersionedValidation.Granularity
public import Mettapedia.Machines.VersionedValidation.PushPull
public import Mettapedia.Machines.VersionedValidation.ConcurrentStamps
public import Mettapedia.Machines.VersionedValidation.CombinedEpoch
public import Mettapedia.Machines.VersionedValidation.WholeRuns
public import Mettapedia.Machines.VersionedValidation.WholeRunControls

/-!
# Version-guarded reuse of retained decisions

One theory over the finite histories of `ReadWindowCuts`.

* `Clock`: the base: steps of a history, the one ordering law
  `sound_of_delayed_bumps` with the sample-first law as its synchronous instance
  and its necessity, and the one cost model `queryWork` with refreshing and epoch
  references.
* `Versions`: class versionings as the single-region discipline, stamps,
  soundness of reuse, the validating strategy and its exactness, the counting
  versioning, and the bridge to revision environments.
* `Granularity`: refinement of class maps never adds an alarm; the global and
  per-key extremes; the exact fast path; footprints of several regions; partial
  class maps are unsound.
* `PushPull`: push decides as pull; pull, push, the hybrid check and the
  validating strategy as instances of `queryWork`; neither push nor pull
  dominates.
* `ConcurrentStamps`: the double collect as a joint cut; the single write as the
  delayed single-region instance of the ordering law, and the necessity of
  publishing first.
* `CombinedEpoch` returns the sum of the counters in a bounded word.
  It gives the least number of codes for a given bound on total drift,
  a replay law and the first collision at wraparound.
* `WholeRuns`: a machine that remembers at each place what it has decided there goes
  step by step like the one that decides everything anew, although its own run
  changes what was read, and although a use still goes through a decision that a use
  inside it renews. `WholeRunControls`: calls that read at two moments, and what goes
  wrong without each condition.
-/
