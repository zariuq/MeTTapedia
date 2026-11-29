import Mettapedia.GSLT.Amplitude.TransferOperator
import Mettapedia.GSLT.Amplitude.Contention
import Mettapedia.GSLT.Amplitude.Completion
import Mettapedia.GSLT.Amplitude.Interleavings
import Mettapedia.GSLT.Amplitude.HaltTagging
import Mettapedia.GSLT.Amplitude.GradedDenotation
import Mettapedia.GSLT.Amplitude.Configurations
import Mettapedia.GSLT.Amplitude.DualRail
import Mettapedia.GSLT.Amplitude.NormAlongRuns
import Mettapedia.GSLT.Amplitude.Conventions
import Mettapedia.GSLT.Amplitude.WhichPath
import Mettapedia.GSLT.Amplitude.QuantumVertex
import Mettapedia.GSLT.Amplitude.QuantumSafeFragment

/-!
# Amplitude semantics of graded where-clauses

The complex instance of the graded where-clause (Meredith, *Finding Mind*, Chapters 14 and 39):
the one-step operator on configurations and when it is an isometry.

* `TransferOperator`: columns, overlaps, isometries, contractions, collisions, tensor products.
* `Contention`: conflict, contention components, maximal matchings; components factor
  (Proposition 14.4); determinacy is the absence of contention.
* `Completion`: what is normalized (Proposition 39.2); scattering and permanents.
* `Interleavings`: causal histories, not interleavings (Remark 39.5).
* `HaltTagging`: absorption (Proposition 39.3) and its repair.
* `GradedDenotation`: the transfer operator, the graded modality, the budgeted denotation,
  support adequacy and conservativity (Section 14.7).
* `Configurations`: configurations with their candidates; columns as graded matches.
* `DualRail`: the dual-rail gadget; Conjecture 39.2 refuted and corrected.
* `QuantumSafeFragment`: the fragment's conditions as predicates on configurations; the
  counterexample to Conjecture 39.2 lies in the fragment, and the corrected statement holds there.
* `NormAlongRuns`: Conjecture 39.1 refuted and corrected.
* `Conventions`: the four normalization conventions on five configurations.
* `WhichPath`: which-path records under isometric continuations.
* `QuantumVertex`: MO2 from a graded program; Mermin's family at the quantum vertex.
-/
