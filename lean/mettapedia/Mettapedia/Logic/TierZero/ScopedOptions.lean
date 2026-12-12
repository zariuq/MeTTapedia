module

public import Mettapedia.Logic.TierZero.ScopedBinders
public import Mettapedia.Logic.TierZero.ScopedChaining
public import Mettapedia.Logic.TierZero.ScopedConnection
public import Mettapedia.Logic.TierZero.ScopedConnectionFO
public import Mettapedia.Logic.TierZero.ScopedLeanEquality
public import Mettapedia.Logic.TierZero.ScopedMetagraph
public import Mettapedia.Logic.TierZero.ScopedOccurrences
public import Mettapedia.Logic.TierZero.ScopedPresentations
public import Mettapedia.Logic.TierZero.ScopedSharing
public import Mettapedia.Logic.TierZero.LocalAssumptionAdequacy

/-! # Presentations of persistent scoped inference on Transform

A rule witness in a theory determines its conclusion and an ordered list of
premises, each with its own extension to the caller's context. A certificate
may propose a substitution; its computed value must agree at all occurrences.
For genuinely shared first-order unknowns the connection guest includes the
pending agenda in the judgment and applies the unifier to siblings and paths.

| Presentation | What one application records | Consequence for computation |
| --- | --- | --- |
| Scoped proof DAG | Rule, scope, ordered parent addresses | Equal premises can share a vertex; a forged edge can be detected and origins transported. |
| Uncached frames | Active goal, ordered child frame, suspended siblings | Checking can begin at a requested goal; completion explicitly returns to its caller. |
| Fixed schematic flat program | Rule tag, arguments, parents | A small permanent instruction family can handle unbounded data. `schematic_iff_specializations` covers arbitrary open inputs. |
| Installed ground image | Row address, ordered reads, one output | Rule instantiation is performed at installation. The inner executor needs only lookup, comparison and publication. |
| Dataflow | A node enabled by already established parent judgments | Independent nodes can be scheduled in either order. The existing final-state theorem identifies the result at quiescence. |

**Comparison.** `acceptance` concerns finite witnesses and open sequents for a
fixed guest theory. `Flat.linked_run` preserves an entire input graph's result
or refusal under a finite link manifest. `Physical.named_trace_iff` also
tracks the exact ordered parent addresses in the ordinary Transform occurrence
semantics. `Metagraph.faithful_layout` preserves witness, conclusion and
provenance on a finite proof subgraph. These results have different observables.

**Limits and discriminators.** `Sharing.comparison` exhibits linear graph size
and exponential uncached rule entries for the same judgments.
`Sharing.no_complete_fixed_image` separates every fixed finite ground table
from a finite schematic description on an infinite guest. `Binders.erasing_scope_impossible`
separates erasure from scope-preserving lowering. The finite image reuses
rows across certificates through `Flat.Linked`; a real compiler may choose
a static menu, generate an instance on demand, or retain a schematic fallback.
Table indices and cache lists in this specification carry no constant-time cost guarantee.

**Applications.** The library covers stored-clause FC, finite-Horn demand search,
branch-local propositional and fresh-copy first-order connection proofs, locally
nameless lambda typing, Micromath, MM0, HOL Light inference, and Lean4Lean typed
equality relative to a fixed environment. `LocalAssumptionAdequacy.compiled_run_iff_kernel`
checks an authored control module against the scoped graph for every sequent of
its introduction-and-hypothesis fragment. The physical rules proved here use
persistent reads. Stateful clients with destructive effects require an additional
relation on occurrence lifetimes and commits.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped.Options
open Mettapedia.Logic.TierZero
universe u

/-- Agreement on every open library and sequent. The existential over installations
is essential for general guest theories with infinitely many concrete instances. -/
theorem acceptance (T : Theory.{u}) [DecidableEq T.Decl] [DecidableEq T.J]
    (lib : List (Sequent T)) (s : Sequent T) :
    ((∃ g root, checkGraph lib g root s = true) ↔ Derives T lib s) ∧
    ((∃ tape, Frames.exec lib [[s]] tape = some []) ↔ Derives T lib s) ∧
    ((∃ keys : List (Flat.Key T), ∃ tape root,
      check (P := Flat.machine (Flat.install T keys)) lib (Flat.code _ tape) root s = true) ↔ Derives T lib s) ∧
    ((∃ (g : Graph T) (root : Kid), DAccepts (P := presentation T) lib g root s) ↔ Derives T lib s) ∧
    ((∃ keys, Physical.Observes (Flat.install T keys) lib s) ↔ Derives T lib s) :=
  ⟨graph_iff lib s,Frames.frames_iff lib s,Flat.flat_iff lib s,dataflow_iff lib s,Physical.scoped_iff lib s⟩

end Mettapedia.Logic.TierZero.Scoped.Options
