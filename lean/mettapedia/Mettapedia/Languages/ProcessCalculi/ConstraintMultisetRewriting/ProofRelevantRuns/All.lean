module

public import Mettapedia.Tools.AuditStandardAxioms
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Initial
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.InitialControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Rearrangements
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Interchange
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.InterchangeControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Traces
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Grades
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.GradeControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Waves
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.WavesOnTheStep
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Telescopes
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Fibred
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.FibredControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.BirthControls

/-!
# Proof-relevant runs

The runs of the two-zone calculus as the 1-cells of a free structure, and their interchanges as
2-cells that keep their events.

* **Witnessed runs and initiality** (`Initial`): a witnessed run records each firing's declaration,
  frame and admission. A proof-relevant model has the five operations of the calculus and exactly the
  structural equations of proof terms as laws. The witnessed runs are the initial such model: every
  model receives exactly one map (`paths_initial`). The relational initiality of
  `KnowledgeTensorInitial` is its truncation (`run_initial_of_relevant`); weights in a monoid are a
  model whose unique map is the product of the weights (`weights_unique`).
* **Over frames** (`Fibred`): in the frame-indexed calculus a witnessed run lies over a frame map, and
  framing or strengthening a cut acts on its second part through the atoms carried, or the knowledge
  transported, along the first part (`Path.frame_cut`, `Path.strengthen_cut`). The witnessed runs over
  frames are the initial model of the fibred structural equations (`Fibred.paths_initial`).
* **Interchange cells** (`Rearrangements`, `Interchange`): a cell is a derivation by swaps of
  adjacent firings, each justified at its state; it carries an event map that keeps every label, and
  the event maps are functorial for vertical composition and whiskering and satisfy the interchange
  law of cells (`events_interchange`). Where events are distinct, parallel cells move events alike
  (`events_eq_of_nodup`); with repeated events, symmetry cells survive (`symmetry_events`). Every cell
  of a two-zone system is natural in placements (`Cell.place`, `events_place`). The interchange cell of
  two runs side by side is built as data and moves events by the block exchange (`interchange`,
  `interchange_events`). The swap relation of traces is the truncation of the cells
  (`nonempty_cell_iff_swaps`). A model that respects the generating swaps is constant along every cell
  (`interp_cell`).
* **Grades** (`Grades`, `InterchangeControls`, `GradeControls`): takes and makes interchange at every
  frame; checks blind to the frame do too (`SemanticCell.beside`). Knowledge blocks an interchange
  exactly through a tell some guard waits for: a teller and its asker have a cell exactly where the
  teller is quiet (`teller_asker_cell_iff`, `quiet_iff_never_waited_on`). Counting and absence
  interchange only within their grade (`counting_cell_not_placed`, `absence_no_cell`), and the grade
  is a property of a run, not of its trace (`grade_not_trace_invariant`).
* **Waves** (`Waves`, `WavesOnTheStep`): pairwise compatibility gives a joint wave where the tells are
  median-convex (`helly`), and gluing works along consistent join trees (`ConsistentTree.glue`). The
  hollow cube is pairwise solvable, has acyclic scopes, and is neither convex nor consistent
  (`hollow_not_flag`, `hollow_not_consistent`); the step's cells are not flag
  (`firstOrder_cells_not_flag`); on the native step, convex shadows that meet two by two give every
  order (`every_order_admitted_of_convex`), and the three native tellers that admit no order have
  shadows that meet two by two and that no ternary operation makes convex (`tellers_not_convex`).
* **Helper swaps** (`Telescopes`): the block exchange is the unique comparison of composite frames
  that keeps event identity (`keepsProvenance_iff`), all such comparisons agree
  (`keepsProvenance_unique`), and at equal frames it is not the identity (`point_exchange_ne_id`), so
  strict commutation of helper firings is not available (`identity_not_keepsProvenance`). Frames
  ordered by inclusion have no automorphisms, and there two births of different kinds do not
  interchange even up to the frames (`BirthControls.births_not_interchanged`): the interchange of
  births needs the exchange as a vertical side.
-/


@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns















end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns

#audit_standard_axioms [
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.BirthControls,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Fibred,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.FibredControls,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.GradeControls,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Grades,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Initial,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.InitialControls,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Interchange,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.InterchangeControls,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Rearrangements,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Telescopes,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Traces,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.Waves,
  Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProofRelevantRuns.WavesOnTheStep]
