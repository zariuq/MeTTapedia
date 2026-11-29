import Mettapedia.Tools.AuditStandardAxioms
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.Families
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.FamilySolver
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.StoppedRuns
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.FamilyControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MeetNarrowing
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MeetControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.PatternRules
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.LevelChoice
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.DomainRaising
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.DomainRaisingControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.RaiseContract
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.FitSolver
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.FitControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.ConditionControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.FitLevelChoice
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.Widening
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.TrueMeet
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MeetGroups
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.TrueMeetControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.SeveralForcing
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.SeveralRules
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.SeveralGroups
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.SeveralControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MeetLevelChoice
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.FlexRigid
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.FlexRigidSolver
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.FlexRigidControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.ArrowRules
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.ArrowSolver
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.ArrowDecision
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.ArrowControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.SeveralUnary
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.LeastUniverse
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.GlbMeet
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.GlbControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerOpening
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerForcing
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerIntersection
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerReading
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerRules
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerSteps
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerRank
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerSolver
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerDecision
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerDecided
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.LowersToControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.TowerGlb
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.GlbGroups
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.GlbGroupControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.FlexRigidGlb
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.FlexRigidGlbControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.StrictInitiality
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.Trimming
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.GlbGroupsInitial
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerDomainsControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.FlexRigidInitial
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerGlb
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerGlbControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.TrimmingControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerGlbRound
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerGlbDecided
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerGlbRoundControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.PatternInitiality
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerRunInitial
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MillerInitialControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.JoinContexts
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.JoinTyping
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.JoinForcing
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.JoinRule
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.JoinControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.JoinSolver
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.JoinSolverControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.JoinMeet
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.JoinMeetControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.JoinMeetSolver
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.JoinMeetSolverControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.GlbJoin
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.GlbJoinSolver
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.GlbJoinControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.GlbJoinNecessity
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.GlbJoinInitial
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.GlbJoinInitialControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.UnionSolver
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.UnionControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.SharedRankSolver
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CrossAtNecessary
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CodomainForcing
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CodomainRule
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CodomainReading
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CodomainSolver
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CodomainControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CodomainDecompose
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CodomainArrows
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CodomainArrowsControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CodomainInitial
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CodomainInitialControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CodomainArrowsInitial
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.UnionInitial
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CommonRank
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MixedStores
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MixedSolver
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MixedControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CommonRankJoin
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.CommonRankGroups
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.OneSolver
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.ThroughLater
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.ThroughLaterControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.DependentCodomains
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.DependentCodomainsControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.DependentNarrowing
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MixedJoin
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MixedJoinControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MixedObstructionControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.ThroughRead
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.ThroughReadControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.ThroughPhases
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.ThroughPhasesControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.DependentDecide
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.DependentDecideControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.MixedGroupsControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.RankRuns
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.InPlaceAudit
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.InPlaceAuditControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.WideMiller
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.WideMix
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.WideMixControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.PermutedJoin
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.PermutedJoinControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.PhasesInitial
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.PhasesInitialControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre.Budgets.All

/-!
# Unification in the tree's own dependent fibre

The re-founded unification, carried from its codes model into the tree's fibre (`ContextualDependentEta.frames`: typed
telescopes, typed terms up to typed βη-equality with cumulative subtyping, typed context morphisms) and its worklist
driver (`ContextualDependentWorklist`).

* `Families`: universe families and η-long unknowns; the rules **delete** and **inversion**, each an update of the
  driver and exact through `exact_iff_update`.
* `FamilySolver`: a solver of the tree's driver with these rules; the fragment of grouped families; **progress by
  shape** (`familyRound_ne_stuck`), the rules keep the fragment (`familyRound_stable`), and the driver decides it
  (`family_decided`): every store of the fragment has a principal answer (`principal_of_inFragment`).
* `StoppedRuns`: the same rules as exact transitions; every stopped run from the fragment is empty
  (`stopped_empty`).
* `FamilyControls`: a store decided by a kernel run; the cross store outside the fragment and postponed; an
  undecided level comparison postponed without a direction chosen; disagreeing annotations.
* `MeetNarrowing`: **meet narrowing** at any declaration, with the tree's semantic hypothesis `forced` proved from the
  shape of the equation, read from the codes, exact.
* `MeetControls`: the rule fires on the tree's `narrowStore` and the tree's solver then commits; narrowing below
  the meet loses a solution; the rule does not fire on the cross store.
* `PatternRules`: the tree's **pruning** and **intersection** updates, exact; their controls.
* `LevelChoice`: the rules read no level valuation; a step is stuck exactly when the comparison is undecided; in
  the tower the comparison is an entailment over all valuations, and the reading is one function at every valuation.
* `DomainRaising`: **domain raising**, the meet of two views when one of them is the meet, `G := λ x. F x`, with
  its forcing proved through the tree's context widening; exact.
* `DomainRaisingControls`: a store of the cross shape decided by it with a principal answer; on the cross store
  neither unknown fits the other.
* `RaiseContract`: domain raising on a whole store, the other equations re-read as `λ y. F y` where they read
  `λ y. G y` (no new redex); exact.
* `FitSolver`: a solver of the tree's driver with delete and domain raising, on the fragment of **fitting groups**
  (unary families; within a group, of two different unknowns one fits the other; declared domains may differ):
  progress by shape, kept by every rule, decided, every store with a principal answer.
* `FitControls`: kernel runs of that solver on a store of the cross shape and on a store where the re-reading is
  used; the cross store read, outside the grouping, and postponed.
* `ConditionControls`: a store just outside the condition that every declaration is a universe family: neither
  solver acts, the store is postponed and solvable.
* `FitLevelChoice`: the step of the solver of fitting groups is stuck exactly when neither unknown fits the other,
  and its reading is one function at every valuation of the tower.
* `MillerGlbRound`: the Miller solver without the chain of codomains. Its one stuck shape (two flex sides of
  different unknowns covering each other, incomparable codomains) becomes one round: both unknowns lowered, in
  place, to a greatest lower bound, then solved; the lowering keeps the reading and the rank, so the Miller rank
  orders the round.
* `MillerGlbDecided`: the Miller step is stuck only on that shape (`stepView_stuck`); the rounds keep the fragment
  without the chain; progress by shape for a total greatest lower bound; decided (`millerGlb_decided`).
* `MillerGlbRoundControls`: kernel runs in the tower: the permutation with incomparable codomains and a store pruned
  and then lowered commit, where the Miller solver is stuck; the Miller fragment and its refutations go through.
* `PatternInitiality`: **pattern-covered answers are epimorphisms** (`pattern_injective`, `epi_of_patternCovered`);
  the trimming theorem for answers whose mentioned unknowns are pattern-covered (`initial_of_patternTrimmed`).
* `MillerRunInitial`: the run invariant of the Miller solver (`MillerInv`), kept by every round, pruning in place
  included (`PatternCovered.pruned`); every solved run, trimmed, is the initial solution
  (`millerGlb_solved_initial`, `millerGlb_initial`).
* `MillerInitialControls`: the store whose two sides are pruned in place, outside the fixed-support trimming theorem,
  has an initial solution; so do the stores with incomparable codomains.
* `JoinContexts`: joins of telescopes (`JoinOf`); weak-head reduction and type equality carried into a wider
  telescope; **subtyping reflected by narrowing** for types of the wide telescope (`below_wide`).
* `JoinTyping`: **the join of typings** (`typed_join`): a normal term of a type over two telescopes has it over their
  join, by induction on the term through the kernel's bidirectional typing (synthesized types are the same or
  universes with a least upper bound, `TJoin`).
* `JoinForcing`: η-long forms are normal (`long_normal_at`); **the join widening for η-long types**
  (`long_type_join`); what the join forces at a flex–flex equation of families of one codomain, domains not
  necessarily comparable (`joinK_forced`).
* `JoinRule`: the rule that declares one unknown again at least upper bounds of the two domains, with a codomain below
  both, and sends both unknowns to its η-expansion; exact whenever every solution is so forced (`joinMK_exact`); with
  one codomain, the join (`joinK_exact`).
* `JoinControls`: twisted domains (`X : U0 → U1 → U1`, `Y : U1 → U0 → U1`) have a principal answer
  (`twist_principal`); a redex is not normal, and a typing over one telescope only does not survive the join
  (`join_needs_common_type`); the cross store shows that a condition on codomains is needed (`join_codomain_needed`).
* `JoinSolver`: the join solver (delete, join with re-reading of the other equations' sides); its fragment,
  flex–flex equations whose two unknowns have one codomain, domains in any order, is kept by the rounds, never stuck
  for a total join function, and **decided** (`joinK_decided`, `principal_of_inJoinFragmentK`).
* `JoinSolverControls`: kernel runs in the tower: the twisted store and a two-equation store outside the fragment of
  meet groups commit; the cross store lies outside and the solver is stuck on it.
* `JoinMeet`: **the join with a meet**, codomains comparable, domains in any order: exact under the crossing, position
  by position the joined domain is the smaller-codomain unknown's own or lies below its codomain (`joinMeetK_exact`);
  domain raising and the true meet are its comparable cases (`joins_of_below`, `joins_of_above`).
* `JoinMeetControls`: twisted domains with two codomains have a principal answer, outside both fragments
  (`meetTwist_principal`); the true meet's store is solved by the same rule; the cross store fails the crossing for
  every least upper bound and has no principal answer (`cross_no_crossing`).
* `JoinMeetSolver`: **the join-meet solver**: groups of pairwise compatible families (one codomain, or comparable
  codomains with the crossing toward the smaller), equivalent codomains equal; the redeclared unknown stays compatible
  with its group (`compatJ_join`); never stuck, kept by the rounds, **decided** (`joinMeetK_decided`,
  `principal_of_inJoinMeetFragmentK`); the fragment of meet groups is contained (`inJoinMeetFragmentK_of_meet`).
* `JoinMeetSolverControls`: kernel runs in the tower: twisted stores of one and of two codomains, a chained store of
  three unknowns outside both earlier fragments, and the true meet's store commit; the cross store lies outside.
* `GlbJoin`: **the glb join**, incomparable codomains together with incomparable domains in one rule: the right unknown
  declared again at least upper bounds of the domains and a greatest lower bound of the codomains. **The joint
  widening** (`typed_widen_both`): a normal type of the join telescope that is a type of `U_a` over one side and of
  `U_b` over the other is a type of `U_a` over the join, when each widened position lies below `a` as soon as its two
  declarations lie below `a` and `b`. Exact (`glbJoinK_exact`, `glbJoinRereadK_exact`) under `CrossAt`: a position
  whose domain lies below its own codomain on both sides has each domain below the other side's codomain.
* `GlbJoinSolver`: the glb-join solver; its fragment, groups of families crossing well with no condition comparing
  codomains, is kept by the rounds (`crossAt_join`: no antisymmetry of codomains is used), never stuck for total join
  and meet functions, and **decided** (`glbJoinK_decided`); it contains the join-meet fragment, whose condition that
  equivalent codomains are equal is dropped (`inGlbJoinFragmentK_of_joinMeet`).
* `GlbJoinControls`: kernel runs in the tower: a store with incomparable codomains and incomparable domains, outside
  the join-meet fragment and stuck there, commits with a principal answer; a store whose position has a domain above
  its codomain fails the join with a meet's crossing and commits; a store with equivalent, different codomains, which
  the join-meet fragment excludes, is inside; the earlier fragments' stores commit; the cross store lies outside.
* `GlbJoinNecessity`: the condition is needed with incomparable codomains: `X : U_a → U_a`, `Y : U0 → U_b` fails it at
  a position usable on both sides, is solvable, and has no principal answer (`ctr_no_principal`, `crossAt_needed`).
* `CrossAtNecessary`: **the condition is necessary wherever it fails** (`no_principal_of_not_crossAt`): a unary
  flex–flex equation failing it, in a store solved by the identity and by a constant family, leaves the store without
  a principal answer, in every setting (`no_common_answer_cross`); the counterexample and the cross store are instances.
* `GlbJoinInitial`: **initial solutions of join answers**: widening-covered answers are epimorphisms (`wide_equal`,
  `epi_of_wideCovered`), the trimming theorem for them (`initial_of_wideTrimmed`), a run invariant kept by the join
  step at any codomain below both (`JoinInv.join`); every solved run of the glb-join solver, trimmed, is initial
  (`glbJoin_solved_initial`, `glbJoin_initial`).
* `GlbJoinInitialControls`: committed runs in the tower have initial solutions; one join step, untrimmed, is principal
  and not initial (`equivJoin_not_initial`); on incomparable codomains and domains the step's answer declares `Y`
  again at `U1 → U1 → U_1` (`twinJoin_answer`, `twinJoin_principal`).
* `UnionSolver`: **one run for the decided fragments**: absorption of the meet groups with several parameters and of
  the glb groups into the glb-join fragment; the pieces (Miller patterns, arrow codes with codomains, flex–rigid with
  codomains, glb groups, the glb join), a run that reads the piece once (`unionRun`), **decided on the union**
  (`unionRun_decided`, `union_decided`); a store read into no piece is pending (`unionRun_of_none`).
* `UnionControls`: the tower's classifier; kernel runs of the one entry point on every piece, unknowns at codomains on
  both sides of a Π type included (`dec_union`); stores just outside each boundary read into no piece and pending: the
  glb join's condition, Miller's exact domains, `X y y`, a dependent Π type (`dep_union`), a store mixing families with
  arrow codes among them.
* `SharedRankSolver`: one solver of the tree's driver for the three pieces whose rank counts equations, reading the
  piece at every round; **decided on their union** (`shared_decided`).
* `CodomainForcing`: **unknowns at codomain positions**: a normal type whose weakening is a type of a universe is one
  already (`strengthen_normal`, the tree's typing reflection for normal terms at the weakening); a type of `U_u` equal to
  `Π (_ : A). C` makes `C` equal to a type of `U_u` (`small_codomain`); what a type of a universe forces at every type
  position of a normal type, codomains included (`HoldsAt.small`).
* `CodomainRule`: arrow codes with unknowns at codomains (`ArrowCod`), normal and typed; **narrowing to greatest lower
  bounds and solving, exact** for them (`codNarrowSolve_exact`).
* `CodomainReading`: arrow codes with codomains read soundly and completely (`arrowCod_of_B`, `arrowCodB_of_arrowCod`,
  `readFlexCod_complete`); the occurs check at codomains through the tree's full occurs check (`cod_occurs_refutes`);
  misfit heads at codomains, with no strengthening (`arrowCod_misfit`, `cod_misfitHead_refutes`); instantiation keeps
  the codes (`arrowCod_subst_solve`).
* `CodomainSolver`: **flex–rigid stores with unknowns at codomains, decided** (`flexCod_decided`): delete, the two
  refutations, narrowing to greatest lower bounds and solving; the fragment without the chain is contained
  (`inFlexCod_of_flexRigidGlb`).
* `CodomainControls`: `X ≐ Π (_ : U0). Y` over `X : U1, Y : U2`, outside the earlier flex–rigid fragments, has a
  principal answer by one exact step (`cod_principal`); so does `X ≐ Π (y : Y). Y`; kernel runs of the solver with
  codomains: commits, a refutation by the occurs check at a codomain, a refutation by a misfit head, a chain of two
  equations; the union run reads the store into the flex–rigid piece and commits.
* `CodomainDecompose`: **decomposition with unknowns at codomains, exact** (`decomposeCod_exact`):
  `Π (_ : A). B ≐ Π (_ : A'). B'` has exactly the solutions of `A ≐ A'` and `B ≐ B'`, by injectivity of Π types and
  strengthening of typed equality past the unused argument (`EqualStrengthening`); the codomains typed without the
  argument (`pi_cod_parts_typed`); clashes of a head with a Π type; rigid shapes read (`rigidCodOf_code`).
* `CodomainArrows`: **equations between arrow codes with unknowns at domains and codomains, decided**
  (`arrowsCod_decided`): delete, the full occurs check, misfit heads, narrowing to greatest lower bounds and solving
  in either orientation, decomposition into domains and codomains, clashes; rank (unknowns occurring, size). It
  contains the first-order fragment without its chain of declarations (`inArrowsCod_of_arrows`) and the flex–rigid
  fragment with codomains (`inArrowsCod_of_flexCod`).
* `CodomainArrowsControls`: kernel runs: unknowns at codomains on both sides commit (`dec_committedA`,
  `dec_principal`); the first-order stores, and the equation between unknowns at incomparable universes outside the
  first-order fragment, commit (`frLevelA_committed`); refutations (occurs check at a codomain, misfit head, clashes,
  domains clashing after decomposition); an equation over a telescope of families is inside and commits; just
  outside, each with a principal answer: a dependent Π type (`dep_principal`), a declaration mentioning the unknown
  met (`dd_principal`, answered over the instantiated telescope).
* The codomain rule and both codomain pieces ask only that **the unknowns met be declared at universes and no
  declaration mention them** (`CodSolvable.occurring`, `CodSolvable.apart`, `AtUniverses`, `SidesApart`), not that
  every declaration be a universe: the rule substitutes into the declarations through `subst_congr_support` and
  `subst_solveSub_fresh`.
* `CodomainInitial`: **answers with codomains, trimmed, are initial** (`flexCod_solved_initial`, `flexCod_initial`, over
  a telescope of universe families): the run invariant `CodInv` (widening covering at arity zero) is kept by narrowing
  and solving (`CodInv.narrowSolve`).
* `CodomainArrowsInitial`: **answers between arrow codes with codomains, trimmed, are initial**
  (`arrowsCod_solved_initial`, `arrowsCod_initial`): decomposition, equal heads and swapping keep `CodInv`
  (`CodInv.decompose`, `CodInv.swap`), and so does narrowing and solving over a store of arrow codes
  (`CodInv.narrowSolveCodes`).
* `UnionInitial`: **every solvable store of the union of the decided fragments, over a telescope of universe families,
  has an initial solution** (`union_initial`), from the initiality theorem of each piece.
* `CodomainInitialControls`: committed runs of both solvers have initial solutions; the union in the tower
  (`towerUnion_initial`, `decUnion_initial`); untrimmed, the cod store's principal answer is not initial
  (`codAnswer_not_initial`: `X` stays declared; the identity and the merge `X, Y := Y` agree on the answer).
* `CommonRank`: **one rank for the rules of the Miller solver and of the solver of arrow codes**, the weight of the
  occurring unknowns then the size (`commonRank`). Every Miller round lowers it on every store
  (`Miller.millerGlbRound_commonRank`: a deletion drops nodes, every other step keeps the number of equations and so
  lowers the weight); every round of the arrow solver lowers it on its fragment, where it is that solver's own rank
  (`weight_eq_count`, `arrowCodRound_commonRank`). Permutations keep it and the solutions (`commonRank_perm`,
  `equivalent_perm`); rounds carried between ranks (`retarget`) and along equivalences (`transport`).
* `MixedStores`: **a Miller round keeps an equation between arrow codes one** (`Miller.arrowEq_reread`: an unknown at
  a universe is answered by an unknown at a universe; `Miller.arrowEq_lowered`), and keeps Miller equations; a mixed
  store (a telescope of universe families, every equation a Miller equation or one between arrow codes) stays mixed
  (`Miller.millerGlbRound_mixed`). The other direction fails: an arrow answer `X := t` turns `λ ȳ. X` into `λ ȳ. t`.
* `MixedSolver`: **one solver, one rank, for stores mixing Miller patterns and arrow codes** (`mixedSolver`): the arrow
  round on stores of arrow codes, otherwise the Miller equations first; kept, never stuck, **decided**
  (`mixed_decided`). Its fragment contains the Miller fragment, the fragment of arrow codes and the flex–rigid fragment
  with codomains.
* `MixedControls`: the blend store, which the earlier union left pending, commits in both orders; a store sharing an
  unknown between a Miller equation under a binder and an equation between arrow codes commits in both orders; what
  an arrow-first order would leave is outside the fragment, pending, and solvable (`shLeft_*`); one round raises the
  Miller rank and lowers the common rank (`dec_round_ranks`).
* `CommonRankJoin`: the glb join lowers the common rank (`support_joinSide`, `occ_joinStore`, `weight_joinStore_lt`,
  `glbJoinRoundK_commonRank`), and so do the flex–rigid rules with codomains on their fragment
  (`flexCodRound_commonRank`).
* `CommonRankGroups`: the rules of the glb groups (delete, raising, the true meet, the greatest-lower-bound rule, both
  orientations) lower the common rank (`weight_contract_lt`, `weight_lowerHom`, `glbGroupRound_commonRank`).
* `OneSolver`: **one solver of the tree's driver, one rank, every piece** (`oneSolver`): the piece read at every round,
  arrow codes, the glb join, glb groups, the Miller equations first, or the families with parameters first; kept, never
  stuck, **decided** (`one_decided`); every piece of the earlier union lies inside (`inOne_of_piece`,
  `one_decided_of_piece`), and so do both kinds of mixed stores (`inOne_of_mixed`, `inOne_of_mixedJoin`).
* `MixedJoin`: **a glb-join step keeps an equation between arrow codes one** (`arrowEq_joinSide`: on unknowns at
  universes the step is a renaming); stores mixing glb-join families with arrow codes (`MixedJoinStore`) are decided by
  one solver with one rank, the families with parameters first (`mixedJoinSolver`, `mixedJoin_decided`).
* `MixedJoinControls`: the spare store's glb-join equation with an equation between arrow codes: in no piece of the
  earlier union, the Miller-and-arrows solver stuck on it, the mixed join solver commits in both orders.
* `MixedObstructionControls`: **where the one-rank solvers stop**: a Miller permutation with a glb-join equation sharing
  an unknown; each alone is decided, together solvable and in neither mixed fragment; either answer, instantiated in the
  other's side, leaves a β-redex that no reader reads (`mj_stuck_store`, `mj_stuck_redex`, `mj_stuck_join`). The tree's
  in-place solver decides it (`ThroughPhasesControls`).
* `ThroughLater`: **declarations that mention an unknown being solved**: an answer lifted past a later declaration
  instantiates it (`settles_later`, `later_target`, through `Update.lift`), an exchange of the two newest declarations
  reorders the telescope; the stores built so from a fragment (`Through`) are settled when the fragment is
  (`through_settles`); for the arrow codes, by a run of their solver (`throughArrows_settles`).
* `ThroughLaterControls`: the dd store is the store over `X : U1` read past `y : X`, settled, and its answer declares
  `y : Π (_ : U0). U0` (`dd_instantiated`); a store needing a reordering (`X ≐ Π (_ : Z). Z` over `X : U1, y : X, Z : U0`)
  is settled through an exchange and has a principal answer (`re_principal`).
* `DependentCodomains`: **solving needs no shape**: `X := t` is exact whenever `t` is a type of `X`'s universe, `X` does
  not occur in it and no declaration mentions `X` (`fitSolveUpdate`, `fitSolve_exact`, `fitSolve_principal`); codomains
  that use their argument included.
* `DependentNarrowing`: **narrowing through a binder whose codomain uses its argument**. Type positions read through
  every binder (`HoldsAtD`, `holdsAtD_of_support`); what a type of a universe forces there (`HoldsAtD.small`: the small
  Π type's codomain converted to the instantiated domain, the forcing under the lifted substitution, the normal form
  back through the weakening, `small_under`); dependent codes (`DepCode`: used bound variables bound by universes below
  `u`; the arrow codes with codomains among them, `depCode_of_arrowCod`) typed (`depCode_typed`); **narrowing and
  solving, exact** (`depNarrowSolveUpdate`, `depNarrowSolve_exact`); the occurs check and misfit heads through every
  binder (`dep_occurs_refutes`, `piCode_misfit`, `dep_misfitHead_refutes`); **one equation with a dependent code is
  decided** (`dep_settles`).
* `DependentCodomainsControls`: the dep store and `X ≐ Π (y : U0). Π (_ : Y). y` (an unknown inside a codomain that
  uses its argument) have principal answers by the rule that solves a right side that fits; with `Y` declared above
  `X`'s universe the store is settled by narrowing through the binder and has a principal answer
  (`depHigh_principal`); the occurs check and a misfit domain refute through the binder (`depOcc_refuted`,
  `depMis_refuted`).
* `ThroughRead`: **the reader of stores through later declarations**: with a budget of steps, the fragment's reader, or
  strip the newest declaration when every equation strengthens past it, or exchange the two newest declarations when
  the newer does not depend on the older; it returns the derivation it finds (`throughRead`, `throughRead_sound`,
  `throughRead_settles`); the one solver's fragment is settled, and so is every store through later declarations over
  it (`one_settles`, `throughOne_settles`).
* `ThroughReadControls`: the reader reads the dd store in one step and the reordering store in two; it does not read a
  store that meets a declaration mentioning an unknown (`met_unread`: `X ≐ Π (_ : U0). U0`, `y ≐ y'` over
  `X : U1, y : X, y' : X`), which is solvable; **the common rank is not lowered by an answer that instantiates a
  declaration into a Π-type** (`met_weight`, `met_after_weight`: 3 before, 4 after).
* `ThroughPhases`: **deciding in phases**: the equations that strengthen past the newest declaration first, their
  finished update lifted past it and the other equations instantiated and put in η-long form, then decided; or the two
  newest declarations exchanged; from any base decision (`Decided`, `Decided.ofRun`, `phaseAt`, `exchangeAt`,
  `phases`); every store so decided is settled (`phases_settles`).
* `ThroughPhasesControls`: the met store decided in two phases from the mixed solver, with a principal answer
  (`met_phases`, `met_principal`); the dd store in one, the reordering store through an exchange; with the mixed solver,
  the mixed join solver and the tree's in-place solver as the base, a store none of them decides alone is decided in
  two phases (`coop_alone`, `coop_phases`, `coop_principal`); the Miller-with-glb-join store and `y ≐ y'` alone are
  decided by the in-place solver (`mj_inPlace`, `metFlex_inPlace`).
* `DependentDecide`: **one equation with a dependent code, decided as data**: the equation read (`readFlexDep`,
  `depCodeB`, `depCode_of_B`), the heads read with a choice of heads (`headsFitB`, `misfitHead`), then deleted, refuted
  by the occurs check or a misfit head, or solved by narrowing (`depDecide`); a base decision for the phases (`depBase`);
  **complete on the class of `dep_settles`** whose heads the choice of heads types (`depCodeB_iff`,
  `readFlexDep_complete`, `depDecide_complete`).
* `DependentDecideControls`: the dependent-code stores decided by computation (`depHigh_decided` by narrowing,
  `depOcc_decided` and `depMis_decided` refuted); a store with a narrowing equation and `w ≐ w'` is decided in two
  phases only with the decision of dependent codes in the base (`dh_without`, `dh_phases`, `dh_principal`).
* `MixedGroupsControls`: the two-level-variable glb group with an equation between arrow codes is a mixed store, the
  level equation read by the Miller reader with its glb round; the mixed solver decides it (`lg_committed`,
  `lg_principal`), the solver of glb groups alone does not.
* `RankRuns`: **runs with no budget of rounds**, for every solver of the driver, since every progress lowers the
  solver's own rank: by well-founded recursion (`driveWF`, `runWF`), never cut off (`driveWF_finished`), equal to every
  run with a budget that finishes (`drive_eq_driveWF`), in particular at a budget of its own number of rounds
  (`drive_eq_driveWF_of_rounds`), and deciding exactly what some budget decides (`driveWF_decided_iff`); the same run
  by structural recursion with its budgets read off the rank, evaluated by the kernel (`runRank`,
  `driveRank_eq_driveWF`); fragments decided with no budget (`fragment_decidedWF`), the one solver's among them
  (`one_decidedWF`, `one_decidedWF_iff`).
* `InPlaceAudit`: in the tower, solutions, principal answers and initial solutions do not depend on the valuation of the
  level variables (`solvable_valuation_free`, `principal_valuation_free`, `initial_valuation_free`); decisions read off
  runs with no budget (`Decided.ofRank`), the same as every budget's that decides (`Decided.ofRank_eq_ofRun`,
  `Decided.ofRank_isSome_iff`).
* `InPlaceAuditControls`: the tree's in-place solver driven by its rank: level variables rigid (`clash_refuted`, though
  the controls' valuation gives both universes one level, `clash_levels_agree`; `max_committed`), cumulativity used
  (`cumul_committed`, `orient_committed` where the tree's step is stuck); stuck on a universe misfit that the mixed
  solver refutes and on codomains at incomparable level variables (`misfit_inPlace_stuck`, `level_inPlace_stuck`); the
  Miller-with-glb-join obstruction decided (`mj_rank_committed`), but with crossed domains every solver of the tree is
  stuck at every budget, though the store is solvable and each equation alone is decided (`cx_stuck_everywhere`,
  `cx_solvable`, `cx_parts_decided`); the met store decided in one run (`met_rank_committed`); the phases from bases
  with no budget of rounds (`coop_phases_rank`); the blend store committed by the common rank with no budget
  (`blend_rank_committed`).
* `WideMiller`: **wide Miller sides**, an unknown applied to distinct binders of universes below its domains, typed
  through a renaming that is a typed substitution (`sideRen_typedW`), read (`readFlexW`, `readWide`); a re-reading of
  every side on its own (`rereadStoreW`, `rereadStoreW_models`, `weight_value_ltW`); **the direction by domain order**,
  a Miller side of `X` against a wide side of `Y` solved by `X := λ x̄. Y x_σ`, exact (the forcing asks only that `X`'s
  domains be the binders') and lowering the common rank (`wideSolveRound`, `wideSolver`).
* `WideMix`: the glb join's answer as answer data for the Miller re-reading (`joinAnswer`, `opened_typedW`); **the join
  with the other equations re-read side by side**, exact, lowering the common rank (`joinMillerUpdate`,
  `occ_joinMiller`, `weight_joinMiller_lt`); **one solver, the common rank, for Miller patterns mixed with glb-join
  families** (`mixWideSolver`): families first, delete, join, Miller round, direction by domain order.
* `WideMixControls`: the residual of a join (`λ x y. F x y ≐ λ x y. Z y x`, read by neither earlier reader) solved;
  the crossed mix of `InPlaceAuditControls` and the obstruction store commit with principal answers (`cx_committed`,
  `mj_committed`); the earlier pieces commit; two wide unknowns crossed under a permutation stay stuck.
* `PermutedJoin`: β along a spine of variables typed by cumulativity (`beta_appsW`, `reread_equalW`); the re-reading of
  exact and wide sides (`rereadStoreP`); **declaring an unknown again with its arguments permuted**, exact for every
  value (`pruned_all`, `permuteUpdate`) and keeping the weight (`weight_permute_le`); **the glb join under a
  permutation as one round**, lowering the common rank (`permutedJoinStep`); the solver with it (`mixPermSolver`).
* `PermutedJoinControls`: the crossed permutation of two wide unknowns commits with a principal answer
  (`crossedWide_committed`); every store the mixed wide solver decides, it decides; the cross store, without a
  principal answer, is not committed, and no run can commit it (`cross_stuck`, `cross_no_commit`).
* `PhasesInitial`: epimorphic answers compose (`comp_epi`, `then_epi`); an answer with a section is one
  (`epi_of_section`), so is the exchange of the two newest declarations (`exchange_epi`); **the phases keep answers
  epimorphic** (`phaseAt_epi`, `exchangeAt_epi`, `phases_epi`), so **a store decided in phases from bases with
  epimorphic answers has an initial solution, whatever its telescope** (`phases_initial`); such a base: a run driven by
  the rank whose answer covers its frame (`Decided.ofRankCover`, `ofRankCover_epi`). Exchanging twice gives the store
  back (`exchange_twice_remaining`), so the phases bound their exchanges by a depth, not by a rank.
* `PhasesInitialControls`: from the in-place solver with covering answers, the reordering store (through an exchange),
  the dd store and the met store have initial solutions (`re_initial`, `dd_initial`, `met_initial`); the cooperation
  store, whose glb join declares an unknown again, is not decided so (`coop_not_covered`).
-/

#audit_standard_axioms [Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.UnificationWithLevels.TreeFibre]
