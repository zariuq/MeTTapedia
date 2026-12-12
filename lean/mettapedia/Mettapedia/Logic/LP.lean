module

public import Mettapedia.Logic.LP.Core
public import Mettapedia.Logic.LP.Substitution
public import Mettapedia.Logic.LP.Matching
public import Mettapedia.Logic.LP.Unification
public import Mettapedia.Logic.LP.UnificationMGU
public import Mettapedia.Logic.LP.MMMeasure
public import Mettapedia.Logic.LP.UnificationComplete
public import Mettapedia.Logic.LP.UnificationCompletenessCanaries
public import Mettapedia.Logic.LP.Semantics
public import Mettapedia.Logic.LP.SLD
public import Mettapedia.Logic.LP.SLDCompute
public import Mettapedia.Logic.LP.SLDAll
public import Mettapedia.Logic.LP.SLDCompletenessKit
public import Mettapedia.Logic.LP.SLDCompletenessCanaries
public import Mettapedia.Logic.LP.PropositionalChainer
public import Mettapedia.Logic.LP.BackwardViaForward
public import Mettapedia.Logic.LP.BackwardViaForwardMP
public import Mettapedia.Logic.LP.PropositionalConnectionChainer
public import Mettapedia.Logic.LP.PropositionalConnectionControls
public import Mettapedia.Logic.LP.FirstOrderConnectionTrace
public import Mettapedia.Logic.LP.FirstOrderConnectionControls
public import Mettapedia.Logic.LP.FunctionFree
public import Mettapedia.Logic.LP.FunctionFreeEvaluation
public import Mettapedia.Logic.LP.CertifyingDatalogBridge
public import Mettapedia.Logic.LP.Provenance
public import Mettapedia.Logic.LP.PathMapBridge
public import Mettapedia.Logic.LP.RangeRestriction
public import Mettapedia.Logic.LP.Narrowing
public import Mettapedia.Logic.LP.NarrowingLift
public import Mettapedia.Logic.LP.LinearUnification
public import Mettapedia.Logic.LP.HypotheticalPropositional
public import Mettapedia.Logic.LP.Runtime

/-!
# Logic Programming Kernel

Barrel import for the LP module stack:

| File | Contents |
|------|----------|
| `Core` | LPSignature, Term, Atom, Clause, GroundTerm, GroundAtom, KnowledgeBase |
| `Substitution` | Subst, apply, compose, identity/composition laws, Grounding |
| `Matching` | collectBindings, matchTerm, matchAtom (one-sided unification) |
| `Unification` | Martelli-Montanari unification, occurs check, soundness proof |
| `UnificationMGU` | Most General Unifier property for Martelli-Montanari |
| `MMMeasure` | Global MM measures (`mmVarCount`,`mmSize`) + rule-wise decrease lemmas |
| `UnificationComplete` | Fuel-completeness bridges (`UnifyDerives`, success existence) |
| `UnificationCompletenessCanaries` | FO regression canaries (occurs-check boundary + semantic endpoint) |
| `Semantics` | T_P_LP, monotonicity, leastHerbrandModel (OrderHom.lfp), iteration |
| `SLD` | SLD resolution trees, grounding-substitution composition, soundness |
| `SLDCompute` | Executable DFS SLD resolution, bridge to SLDTree, soundness |
| `SLDAll` | All-solutions DFS SLD (flatMap), soundness, subsumes sldSearch |
| `SLDCompletenessKit` | Canonical lift-kit API (`hBase/hRule`) + concrete kit instances |
| `SLDCompletenessCanaries` | Concrete positive/negative completeness canaries |
| `FunctionFree` | Function-free fragment: GroundTerm ≃ constants, DecidableEq GroundAtom |
| `BackwardViaForward` | Nil-style demand materialization: backward chaining via propositional forward chaining |
| `PropositionalConnectionChainer` | Branch-local replay/search, operational correspondence and independent Boolean unsatisfiability |
| `PropositionalConnectionControls` | Satisfiable sibling-leak counterexample, genuine sibling and ancestor proofs, all-fuel search rejection |
| `FirstOrderConnectionTrace` | Branch-local FO replay/search and fixed-variable operational correspondence; per-use freshening is separate |
| `FirstOrderConnectionControls` | Generic sibling-restoration rejection and substitution through separate ancestor paths |
| `FunctionFreeEvaluation` | HerbrandBase, finiteness, leastModel = ⋃ T_P_LP_iter |
| `CertifyingDatalogBridge` | CDLGroundAtom ≃ GroundAtom (List↔Fin bridge) |
| `Provenance` | K-relations, T_P_K_LP, semiring homomorphism theorem |
| `PathMapBridge` | Conjunctive queries, evidence counting, monotonicity |
| `RangeRestriction` | `isUnit`, `isRangeRestricted`, unit-KB LHM characterization |
| `Narrowing` | Rules used left to right: narrowing (unification may instantiate the query), rewriting as the narrowing that fixes it, paramodulation into a unit equation, soundness in models; `a ⟶ b`, `a ⟶ c` give `b = c` by paramodulation and no rewriting between `b` and `c`; `f x ⟶ f (g x)` has no reduction order |
| `NarrowingLift` | A rewrite of an instantiated query at a non-variable subterm is an instance of a narrowing by a most general unifier |
| `LinearUnification` | Linear terms (no variable twice): substitution and refilling keep them linear; unifying linear, variable-disjoint equations overlays them, the most general unifier sending left-side variables to linear terms with no shared variable |
| `HypotheticalPropositional` | Propositional hypothetical Datalog: premises under discharged atomic hypotheses; a nested least fixed point decides derivability; weakening, cut, domination and blocking |
-/

@[expose] public section
