module

public import Mettapedia.OSLF.MeTTaIL.Complete.Deep
public import Mettapedia.OSLF.MeTTaIL.Complete.Exhaustion
public import Mettapedia.OSLF.MeTTaIL.Complete.Rounds
public import Mettapedia.OSLF.MeTTaIL.Complete.DeepRoot
public import Mettapedia.OSLF.MeTTaIL.Complete.Step
public import Mettapedia.OSLF.MeTTaIL.Complete.Run
public import Mettapedia.OSLF.MeTTaIL.Complete.EquationJob
public import Mettapedia.OSLF.MeTTaIL.Complete.Inversion
public import Mettapedia.OSLF.MeTTaIL.Complete.Predecessors
public import Mettapedia.OSLF.MeTTaIL.Complete.Classes
public import Mettapedia.OSLF.MeTTaIL.Complete.ClassesChecked
public import Mettapedia.OSLF.MeTTaIL.Complete.Explore
public import Mettapedia.OSLF.MeTTaIL.Complete.Settled
public import Mettapedia.OSLF.MeTTaIL.Complete.Graph
public import Mettapedia.OSLF.MeTTaIL.Complete.Presented
public import Mettapedia.OSLF.MeTTaIL.Complete.Coherence
public import Mettapedia.OSLF.MeTTaIL.Complete.CanonicalCoherence
public import Mettapedia.OSLF.MeTTaIL.Complete.LawCoherence
public import Mettapedia.OSLF.MeTTaIL.Complete.DescentCoherence
public import Mettapedia.OSLF.MeTTaIL.Complete.RhoPresented
public import Mettapedia.OSLF.MeTTaIL.Complete.QuoteDropCoherence
public import Mettapedia.OSLF.MeTTaIL.Complete.RhoQuoteDrop
public import Mettapedia.OSLF.MeTTaIL.Complete.RhoReference
public import Mettapedia.OSLF.MeTTaIL.Complete.WrapperCoherence
public import Mettapedia.OSLF.MeTTaIL.Complete.RhoWrappers
public import Mettapedia.OSLF.MeTTaIL.Complete.RhoCompleteness
public import Mettapedia.OSLF.MeTTaIL.Complete.ChainCoherence
public import Mettapedia.OSLF.MeTTaIL.Complete.Termination
public import Mettapedia.OSLF.MeTTaIL.Complete.Controls
public import Mettapedia.OSLF.MeTTaIL.Complete.ClassesControls

/-!
# The complete GSLT machine

For an admitted GSLT plan, its steps modulo equations are searched by one resumable search that is
sound, complete in the limit, and exact once certified (`Complete.Classes`). Rule premises may
recurse through any rule; recursion is searched by iterative deepening over the scheduled
structural-descent machine, certified when no branch was cut (`Complete.Deep`,
`Complete.Exhaustion`). Equality classes are explored forwards by equation jobs and backwards by
matching equation sides against the term (`Complete.Predecessors`), never by enumerating terms.
Whole runs follow one path (`Classes.run_chain`, `Classes.done_no_step`) or every path fairly
(`Complete.Explore`), visiting each state once and stopping once settled (`Complete.Settled`);
the transitions found form the explored graph (`Complete.Graph`). Steps modulo equality in the
model, including the declared collection and scope-extrusion laws, are the presented GSLT
(`Complete.Presented`); normalized runs are chains of its steps. The explorer that commits the
sorted normal form of the declared collection laws is complete for the presented GSLT when
firings are coherent with the laws (`Complete.Coherence`), in particular for admissible plans
without and with declared collection laws (`Complete.CanonicalCoherence`, `Complete.LawCoherence`),
also with reduction inside collections of a flattening kind (`Complete.DescentCoherence`). The rho
calculus is explored completely modulo its declared parallel laws
(`Complete.RhoPresented.rho_explores`). A reflective presentation's name equation `@(*n) = n`
expands without bound, so the explorer commits its normal form before the sorted normal form; it
is then complete modulo the model with the name equation (`Complete.QuoteDropCoherence`), and so
is rho's (`Complete.RhoQuoteDrop.rho_explores_quoteDrop`). Every step of that model is a reduction
of the reference rho calculus (`Complete.RhoReference.step_reduces`). With the two wrapper laws of
the declared collection algebra, a singleton collection is its element and the empty one its unit;
the explorer that commits the model's canonical form is complete modulo the whole algebra and the
name equation (`Complete.WrapperCoherence`), and so is rho's
(`Complete.RhoWrappers.rho_explores_wrappers`), whose equality is then the reference structural
congruence on object terms (`Complete.RhoReference.sc_iff_modelCanon`). Every step of the established
rho calculus is a step of that model, so every process it reaches is explored up to structural
congruence (`Complete.RhoCompleteness.established_explored`). When a canonical form holds a redex
several times, as a sum of products does, a firing is matched by a chain of committed firings and the
explorer stays complete (`Complete.ChainCoherence.explores_of_chain`).
Runs commit targets in standard, canonical, reflective or model form (`Complete.Normalized.Commit`);
every published target passes the well-sortedness check (`Complete.ClassesChecked`).
-/

@[expose] public section
